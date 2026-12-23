#!/usr/bin/env python3
"""Translate a Larus/geo proof into Rocq proofs over the type classes of
ADGlib and from Tarski's axioms.

Usage: larus2rocq.py <problem.p> <axioms dir> <proof_<name>.v> <out dir>

Larus/geo (`larus -egeo -vcoqplain`, the forward-chaining engine of Larus,
the former GeoClProver) exports its proofs as Rocq files without libraries,
over one untyped sort [MyT], with the axioms of the library as hypotheses and
Leibniz equality: the theorem is the conjecture ([forall .., premises ->
goal]), and every step is [assert (sN : fact) by (first [ exact (axiom terms
premises) | .. ])], followed by [destruct sN as ..] for a conjunctive
conclusion; the equality steps are the lemmas [EqRefl], [EqSym], [EqTrans]
and [<f>EqSub<i>] of the file (read_larus).  This script keeps the steps one by one and writes two files:

* [G_<name>.v]: the theorem over the type classes of ADGlib
  (the classes of ADGlib split by geometry, [ADGlib_neutral] .. [ADGlib_euclidean_2D] and their
  [_in_plane] classes, and the classes of the constants): the same steps, with
  the axioms as the fields of the classes, the sorts of ADGlib (points,
  directions, angles, numbers) and their equalities [=P=], [=D=], [=A=],
  [=N=].  The equality steps of Larus/geo become [symmetry],
  [transitivity] and the morphism fields of [ADGlib_equality] (eq_symm,
  eq_sub1, f_sub<i>);
* [T_<name>.v]: the theorem in every Tarski plane, over its points, with the
  predicates of GeoCoq, proved from [G_<name>] and the instances of the
  classes in the model of ADGlib built from Tarski's axioms
  ([ADGlib_instances.v]); the statement and the transport between the plane
  and the model are those of [tarski_statement.py].

Prints "OK steps=N" or "FAIL <reason>".
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
_argv = sys.argv
sys.argv = ['tptp2rocq']
import tptp2rocq as T          # noqa: E402
import tarski_statement as S  # noqa: E402
sys.argv = _argv


class Fail(Exception):
    pass


# ---------------------------------------------------------------------------
# s-expressions of the proof files

def sexp_tokens(s):
    return re.findall(r'\(|\)|[^\s()]+', s)

def sexp(s):
    toks = sexp_tokens(s)
    pos = 0

    def item():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t != '(':
            return t
        out = []
        while toks[pos] != ')':
            out.append(item())
        pos += 1
        return out
    res = []
    while pos < len(toks):
        res.append(item())
    return res


# ---------------------------------------------------------------------------
# Terms and facts

class Translator:
    def __init__(self, names, witnesses):
        self.names = names            # p_x -> X (the variables of the conjecture)
        self.witnesses = witnesses    # w_* introduced by destruct (points)
        self.unproved = set()         # the hint lemmas without proof in the model
        self.extra = set()            # the lemmas used from the other axiom files (hints)

    def name(self, a):
        return self.names.get(a, a)

    def sort(self, t):
        if isinstance(t, str):
            if t in self.names or t.startswith('w_') or t in self.witnesses:
                return 'P'
            if t in T.FUNCTIONS:
                return T.FUNCTIONS[t][1]
            s = T.constant_sort(t)
            if s:
                return s
            raise Fail('unknown constant ' + t)
        head = t[0]
        if head in T.FUNCTIONS:
            return T.FUNCTIONS[head][1]
        raise Fail('unknown function ' + head)

    def term(self, t, top=True):
        if isinstance(t, str):
            return self.name(t)
        s = t[0] + ' ' + ' '.join(self.term(a, False) for a in t[1:])
        return s if top else '(' + s + ')'

    def fact(self, f):
        """A fact: [p args] or [t1 = t2] (an s-expression list or a name)."""
        if isinstance(f, str):
            return f
        if len(f) == 3 and f[1] == '=':
            s = self.sort(f[0])
            return '%s %s %s' % (self.term(f[0]), T.EQ_NOTATION[s], self.term(f[2]))
        if f[0] not in T.PREDICATES:
            raise Fail('unknown predicate ' + f[0])
        return f[0] + ' ' + ' '.join(self.term(a, False) for a in f[1:])

    def arg(self, a, hyps):
        """An argument of a proof term: a term, or the name of a step/premise."""
        if isinstance(a, str) and (re.fullmatch(r's\d+(_\d+)?', a) or a in hyps):
            return hyps.get(a, a)
        return self.term(a, False)

    def proof_term(self, app, hyps, funsyms):
        """The Rocq term for (head args...) of a step of Larus/geo."""
        if isinstance(app, str):
            app = [app]
        head, args = app[0], app[1:]
        if re.fullmatch(r'h_\d+', head) or (not args and head in hyps):
            return hyps[head]
        a = [self.arg(x, hyps) for x in args]
        if head == 'eq_symm':
            return '(symmetry %s)' % a[2]
        if head == 'eq_sub1':
            return '(transitivity %s %s)' % (a[3], a[4])
        if head == 'eq_reflx':
            return '(reflexivity %s)' % a[0]
        m = re.fullmatch(r'(\w+?)_sub(\d+)x*', head)
        if m and head not in AXIOM_NAMES:
            f, i = m.group(1), int(m.group(2))
            if f in T.FUNCTIONS:
                n = len(T.FUNCTIONS[f][0])
                eqs = ['(reflexivity _)'] * n
                eqs[i] = a[n + 1]
                return '(%s_morphism %s %s)' % (f, ' '.join(['_'] * (2 * n)), ' '.join(eqs))
            if f in T.PREDICATES:
                n = len(T.PREDICATES[f])
                eqs = ['(reflexivity _)'] * n
                eqs[i] = a[n + 1]
                return '(%s_morphism %s %s %s)' % (f, ' '.join(['_'] * (2 * n)), ' '.join(eqs), a[n + 2])
            raise Fail('substitution in unknown symbol ' + f)
        name = head[3:] if head.startswith('ax_') and head not in AXIOM_NAMES else head
        if name not in AXIOM_NAMES and name in EXTRA:
            self.extra.add(name)
            if not EXTRA[name][2]:
                self.unproved.add(name)
            return '(%s %s)' % (name, ' '.join(a)) if a else name
        if name not in AXIOM_NAMES:
            raise Fail('unknown axiom ' + name)
        return '(%s %s)' % (name, ' '.join(a)) if a else name


def class_fields():
    """axiom name -> class, from the generated class files."""
    res = {}
    d = os.path.dirname(HERE)
    for cls, fn in CORE_CLASSES:
        text = open(os.path.join(d, fn + '.v')).read()
        text = text[text.index('Class ' + cls + ' '):]
        text = text[:text.index('\n}.')]
        for m in re.finditer(r'^  (\w+) :', text, re.M):
            res[m.group(1)] = cls
    return res

# The classes included by every conjecture (class, file): the axioms of ADGlib_neutral.ax,
# ADGlib_neutral_2D.ax, ADGlib_euclidean.ax and ADGlib_euclidean_2D.ax, and their constant facts.
CORE_CLASSES = [('ADGlib_neutral', 'ADGlib_neutral'), ('ADGlib_neutral_in_plane', 'ADGlib_neutral'),
                ('ADGlib_neutral_2D', 'ADGlib_neutral_2D'), ('ADGlib_neutral_2D_in_plane', 'ADGlib_neutral_2D'),
                ('ADGlib_euclidean', 'ADGlib_euclidean'), ('ADGlib_euclidean_in_plane', 'ADGlib_euclidean'),
                ('ADGlib_euclidean_2D', 'ADGlib_euclidean_2D'),
                ('ADGlib_euclidean_constants', 'ADGlib_euclidean_constants'),
                ('ADGlib_euclidean_2D_constants', 'ADGlib_euclidean_2D_constants')]

AXIOM_NAMES = class_fields()

# Lemmas of the other axiom files (not included by the conjectures) that a proof may use when they
# are given to the prover as hints (run.py, HINTS): the G_ theorem takes them as hypotheses, and
# the T_ file gives their proofs in the model (ADGlib_<file>_GeoCoq.v).
EXTRA_CLASSES = [(c + s, c) for c in ('ADGlib_unused_neutral', 'ADGlib_unused_neutral_2D',
                                      'ADGlib_unused_euclidean', 'ADGlib_unused_euclidean_2D')
                 for s in ('', '_in_plane') if not (c.endswith('2D') and 'euclidean' in c and s)]
# the proofs of the lemmas in the model of the Euclidean plane
PLANE_FILES = ('ADGlib_plane_core_GeoCoq', 'ADGlib_plane_definitions_GeoCoq', 'ADGlib_plane_unused_GeoCoq')


def extra_fields():
    """axiom name -> (file of its proof in the model of the plane, Rocq statement, proved in the model)."""
    res = {}
    d = os.path.dirname(HERE)
    where = {}
    for pf in PLANE_FILES:
        for m in re.finditer(r'^Lemma (\w+)\s*:', open(os.path.join(d, pf + '.v')).read(), re.M):
            where.setdefault(m.group(1), pf)
    for cls, fn in EXTRA_CLASSES:
        text = open(os.path.join(d, fn + '.v')).read()
        text = text[text.index('Class ' + cls + ' '):]
        text = text[:text.index('\n}.') + 3]
        for m in re.finditer(r'^  (\w+) :\s*\n(.*?)(?=;\s*$|\n\})', text, re.M | re.S):
            res[m.group(1)] = (where.get(m.group(1), fn), m.group(2).strip(), m.group(1) in where)
    return res

EXTRA = extra_fields()


# ---------------------------------------------------------------------------
# Reading the Larus/geo file (larus -egeo -vcoqplain: PROOF<name>pGEOplain.v)

LARUS_EQ = {'EqRefl': 'eq_reflx', 'EqSym': 'eq_symm', 'EqTrans': 'eq_sub1'}


def balanced(s, i):
    """The end of the term starting at s[i] (a bracketed term or a name)."""
    if s[i] != '(':
        m = re.match(r'[\w\']+', s[i:])
        return i + m.end()
    d = 0
    for j in range(i, len(s)):
        d += {'(': 1, ')': -1}.get(s[j], 0)
        if d == 0:
            return j + 1
    raise Fail('unbalanced term')


def larus_names(t, ren):
    """The names of the Larus file in a term (s-expression): hypotheses h<k> -> h_<k>, equality lemmas."""
    if isinstance(t, str):
        if t in ren:
            return ren[t]
        if t in LARUS_EQ:
            return LARUS_EQ[t]
        m = re.fullmatch(r'(\w+?)EqSub(\d+)', t)
        return '%s_sub%s' % (m.group(1), m.group(2)) if m else t
    return [larus_names(x, ren) for x in t]


def read_larus(path):
    """The premises (h_<k>: the k-th premise of the theorem), the steps, and the points (constant -> variable)."""
    text = open(path).read()
    m = re.search(r'^Theorem (\w+) : (.*)\.\nProof\.\n(.*?)^Qed\.', text, re.M | re.S)
    if not m:
        raise Fail('no theorem')
    stmt, body = m.group(2), m.group(3).split('\n')
    vs = []
    q = re.match(r'forall ([\w\' ]+) : MyT, ', stmt)
    if q:
        vs = q.group(1).split()
        stmt = stmt[q.end():]
    prems = stmt.split(' -> ')[:-1]
    names, ren, hyps = {}, {}, {}
    steps = []
    for line in body:
        line = line.strip()
        if not line:
            continue
        i = re.fullmatch(r'intros ([\w\' ]+)\.', line)
        if i and not names and len(i.group(1).split()) == len(vs) and vs:
            names = dict(zip(i.group(1).split(), vs))
            continue
        if i and len(i.group(1).split()) == len(prems):
            for k, (h, lit) in enumerate(zip(i.group(1).split(), prems)):
                ren[h] = 'h_%d' % k
                hyps['h_%d' % k] = '(' + lit + ')'
            continue
        a = re.match(r'assert \((s\d+) : (.*?)\) by \((?:first \[ )?exact ', line)
        if a:
            j = a.end()
            k = balanced(line, j)
            term = larus_names(sexp(line[j:k]), ren)
            rest = line[k:]
            if not re.match(r'\s*(\|.*?\])?\s*\)\.', rest):
                raise Fail('cannot read step: ' + line[:80])
            d = re.search(r'destruct (s\d+) as (.*)\.$', rest)
            lit = a.group(2)
            if lit.startswith('exists'):
                raise Fail('an existential step: ' + line[:80])
            if d:
                steps.append(('destruct', d.group(2), term))
            else:
                steps.append(('assert', a.group(1), sexp('(' + lit + ')')[0], term))
            continue
        e = re.fullmatch(r'exact (s\d+)\.', line)
        if e:
            steps.append(('exact', e.group(1)))
            continue
        # a conjunctive conclusion: exact (conj s1 s2), exact (conj s1 (conj s2 s3)), ...
        e = re.fullmatch(r'exact (\((?:conj|s\d+|[() ])+\))\.', line)
        if e:
            steps.append(('exact', e.group(1)))
            continue
        raise Fail('not a proof term: ' + line[:80])
    return hyps, steps, names


# ---------------------------------------------------------------------------

HEADER_G = """(** * {thm}: a Larus/geo proof over the type classes of ADGlib

    Generated by [larus2rocq.py] from the Larus/geo proof of [{problem}]
    (TPTP-ADGlib).  Each step is a step of Larus/geo: an axiom of ADGlib
    (a field of the classes of ADGlib split by geometry) applied to terms and to earlier facts, or an
    equality step (symmetry, transitivity, substitution: the morphisms of
    [ADGlib_equality]).  {nsteps} steps. *)

From ADGlib Require Import ADGlib_signature.
From ADGlib Require Import ADGlib_neutral ADGlib_neutral_2D ADGlib_euclidean ADGlib_euclidean_2D.
From ADGlib Require Import ADGlib_constant_symbols ADGlib_euclidean_constants ADGlib_euclidean_2D_constants.
From Stdlib Require Import Morphisms Setoid RelationClasses.

Local Open Scope ADGlib_scope.

Section {thm}.

Context {{Sig : ADGlib_signature}} {{ADGE : ADGlib_equality}}.
Context {{ADGN : ADGlib_neutral}} {{ADGNp : ADGlib_neutral_in_plane}}
        {{ADGN2 : ADGlib_neutral_2D}} {{ADGN2p : ADGlib_neutral_2D_in_plane}}
        {{ADGU : ADGlib_euclidean}} {{ADGUp : ADGlib_euclidean_in_plane}}
        {{ADGU2 : ADGlib_euclidean_2D}}.
Context {{ADGS : ADGlib_constant_symbols}} {{ADGC : ADGlib_euclidean_constants}}
        {{ADGC2 : ADGlib_euclidean_2D_constants}}.
"""

HEADER_T = """(** * {thm}: a Larus/geo proof, from Tarski's axioms

    Generated by [larus2rocq.py] from the Larus/geo proof of [{problem}]
    (TPTP-ADGlib).  The theorem [{thm}] is stated in every Tarski plane
    (with the parallel postulate), over its points, with the predicates of
    GeoCoq; the equality of the directed angles of lines is
    [equalLineAngles], the equality of ratios of lengths [equalRatios].{extra}

    The proof takes an orthonormal grid ([exists_grid_spec]) and the model
    of ADGlib built from its coordinates ([ADGlib_model.v]), in which the
    type classes of ADGlib (split by geometry) hold ([ADGlib_instances.v]:
    every axiom of ADGlib is a theorem of GeoCoq).
    The theorem over the classes, [G_{name}.{thm}] (the proof found by
    Larus/geo), gives the theorem in the model; the hypotheses and the
    conclusion are transported between the points and their coordinates
    ([ADGlib_model.v], [ADGlib_bridges.v]). *)
"""

HEADER_M = """(** * {thm}: a Larus/geo proof, from Tarski's axioms

    Generated by [larus2rocq.py] from the Larus/geo proof of [{problem}]
    (TPTP-ADGlib).  The theorem holds in every Tarski plane (with the
    parallel postulate), in the model of ADGlib built from an orthonormal
    grid [og] ([ADGlib_model.v]), with the angle of k degrees interpreted as
    k times 45 degrees; its statement is not translated into the predicates
    of GeoCoq.  The type classes of ADGlib hold in the model
    ([ADGlib_instances.v]), and [G_{name}.{thm}] (the proof found by
    Larus/geo) gives the theorem. *)
"""

STEP1_OLD = 'destruct (ADGlib_all_from_GeoCoq s0 u1 u2 og) as [adg_a [adg_d [adg_g [adg_am _]]]].'
STEP1_NEW = ('destruct (ADGlib_core_from_GeoCoq s0 u1 u2 og) as '
             '[adg_n [adg_np [adg_n2 [adg_n2p [adg_u [adg_up adg_u2]]]]]].')


def fix_requires(r):
    return r


def translate(problem, axdir, proof_file, outdir, modpath='ADGlib.theorems_larus_geo'):
    axioms_text, conj, _ = S.read_problem(problem, None)
    cname, cbody = conj
    # hypotheses whose predicate is not ADGlib's (obtuse; Larus/geo only warns: no axiom
    # mentions them, so the proof does not use them): left out of the G_ statement (a stronger theorem),
    # kept in the T_ statement with the predicate of GeoCoq (S.TARSKI_PRED)
    full = S.parse_formula(cbody)
    while full[0] == 'forall':
        full = full[2]
    fchyps = []
    if full[0] == 'imp':
        fchyps = full[1][1] if full[1][0] == 'and' else [full[1]]
    outside = [i for i, h in enumerate(fchyps)
               if h[0] == 'atom' and h[1][0] == 'P' and h[1][1] not in T.PREDICATES and h[1][1] != 'not_equal']
    for name in sorted({fchyps[i][1][1] for i in outside}):
        cbody = re.sub(r'\s*&\s*%s\([^()]*\)' % name, '', cbody)
        cbody = re.sub(r'%s\([^()]*\)\s*&\s*' % name, '', cbody)
        if re.search(r'\b%s\(' % name, cbody):
            raise Fail('predicate %s (not in ADGlib) outside the hypotheses' % name)
    tf = T.Parser(T.tokenize(cbody)).formula()
    cenv = {}
    T.infer(tf, cenv)
    T.infer(tf, cenv)
    cf = S.parse_formula(cbody)
    cvars = []
    g = cf
    while g[0] == 'forall':
        cvars += g[1]
        g = g[2]
    if g[0] == 'imp':
        chyps = g[1][1] if g[1][0] == 'and' else [g[1]]
        cconc = g[2]
    else:
        chyps, cconc = [], g
    cgoals = cconc[1] if cconc[0] == 'and' else [cconc]
    if any(h[0] != 'atom' for h in chyps + cgoals):
        raise Fail('the conjecture is not a Horn clause')
    for v in cvars:
        cenv.setdefault(v, 'P')       # a variable that occurs nowhere: a point
    env = {v: cenv[v] for v in cvars}

    ghyps, steps, names = read_larus(proof_file)
    tr = Translator(names, set())

    # the premises: h_NN is the NN-th hypothesis of the conjecture
    thyps = T.hyps(tf_body(tf)[0]) if tf_body(tf)[0] is not None else []
    hypname = {}
    for h, lit in ghyps.items():
        k = int(h[2:])
        f = sexp(lit)[0]
        if outside and isinstance(f, list) and not (len(f) == 3 and f[1] == '=') and f[0] not in T.PREDICATES:
            continue          # a hypothesis outside ADGlib: not in the G_ statement (and not used)
        mine = tr.fact(sexp(lit)[0])
        theirs = T.patom(thyps[k], cenv) if k < len(thyps) else None
        if theirs is not None and norm(mine) == norm(theirs):
            hypname[h] = 'Hyp%d' % k
        else:
            j = next((j for j, x in enumerate(thyps) if norm(T.patom(x, cenv)) == norm(mine)), None)
            if j is None:
                raise Fail('premise %s is not a hypothesis of the conjecture' % h)
            hypname[h] = 'Hyp%d' % j

    out_steps = []
    hyps = dict(hypname)
    nsteps = 0
    for st in steps:
        if st[0] == 'assert':
            _, s, lit, app = st
            term = tr.proof_term(app[0] if len(app) == 1 else app, hyps, None)
            out_steps.append('assert (%s : %s)\n  by exact %s.' % (s, tr.fact(lit), term))
            hyps[s] = s
            nsteps += 1
        elif st[0] == 'destruct':
            _, pat, app = st
            term = tr.proof_term(app[0] if len(app) == 1 else app, hyps, None)
            for w in re.findall(r'\b(w_\w+)', pat):
                tr.witnesses.add(w)
            for s in re.findall(r'\b(s\d+(?:_\d+)?)\b', pat):
                hyps[s] = s
            out_steps.append('destruct %s as %s.' % (term, pat))
            nsteps += 1
        elif st[0] == 'exact':
            out_steps.append('exact %s.' % re.sub(r's\d+', lambda m: hyps.get(m.group(0), m.group(0)), st[1]))
        elif st[0] == 'split':
            out_steps.append('repeat split.')

    base = S.ident(os.path.splitext(os.path.basename(problem))[0])
    thm = S.ident(cname[2:] if cname.startswith('c_') else cname)
    statement = T.pform(tf, cenv, indent='  ')
    intro = cvars + ['Hyp%d' % i for i in range(len(chyps))]
    src = os.path.basename(problem)

    gfile = ['' + HEADER_G.format(thm=thm, problem=src, nsteps=nsteps)]
    extras = sorted(tr.extra)
    for e in extras:
        gfile.append('(* A lemma of the files ADGlib_unused_*.ax (proof in the model: %s) given to Larus/geo as a hint%s. *)\nHypothesis %s :\n    %s.\n' % (
            EXTRA[e][0], '' if EXTRA[e][2] else ' (not proved in the model)', e, EXTRA[e][1]))
    gfile.append('Theorem %s :\n  %s.\nProof using All.' % (thm, statement))
    gfile.append('intros %s.' % ' '.join(intro) if intro else '')
    gfile += out_steps
    gfile.append('Qed.\n\nEnd %s.' % thm)
    open(os.path.join(outdir, 'G_%s.v' % base), 'w').write('\n'.join(gfile) + '\n')
    tpath = os.path.join(outdir, 'T_%s.v' % base)
    if tr.unproved:
        if os.path.exists(tpath):
            os.remove(tpath)
        return {'steps': nsteps, 'tarski': 0, 'unproved': len(tr.unproved)}

    gref = '%s.G_%s.%s' % (modpath, base, thm)
    apply = ('exact (@%s adg_m adg_e adg_n adg_np adg_n2 adg_n2p adg_u adg_up adg_u2 adg_s adg_c adg_c2%s).'
             % (gref, ''.join(' (ADGlib.%s.%s s0 u1 u2 og)' % (EXTRA[e][0], e) for e in extras)))
    gmod = 'Require %s.G_%s.\n' % (modpath, base)
    req = gmod + ''.join('Require ADGlib.%s.\n' % c for c in sorted({EXTRA[e][0] for e in extras}))
    if outside:
        tt = S.tarski_theorem(thm, cvars, fchyps, cgoals, env, skip=set(outside))
    else:
        tt = S.tarski_theorem(thm, cvars, chyps, cgoals, env)
    out = []
    if tt is None:
        out.append(HEADER_M.format(thm=thm, problem=src, name=base))
        out.append(fix_requires(S.MODEL_REQUIRES))
        out.append(req)
        out.append('Section %s.\n' % thm)
        out.append(S.TARSKI_CONTEXT + '\n')
        out.append('Theorem %s :\n%s  %s.' % (thm, S.TARSKI_PREFIX, statement))
        out.append('Proof.')
        out.append(S.TARSKI_STEP1.replace(
            'destruct (ADGlib_all_from_GeoCoq s0 u1 u2 og) as [adg_a [adg_d [adg_g [adg_am _]]]].',
            STEP1_NEW))
        out.append(apply)
    else:
        deg, rul = tt[2]
        extra = ''
        if deg:
            extra += S.DEG_EXTRA
        if rul:
            extra += ('\n    The ratios and lengths p/q are given by a ruler [rl] ([ruler],\n'
                      '    [ADGlib_rulers.v]).')
        out.append(HEADER_T.format(thm=thm, problem=src, name=base, extra=extra))
        out.append(fix_requires(S.tarski_requires(deg, rul)))
        out.append(req)
        out.append('Section %s.\n' % thm)
        out.append(S.TARSKI_CONTEXT + '\n')
        out.append('Theorem %s :\n%s.' % (thm, tt[0]))
        out.append('Proof.')
        model = S.adg_names(statement.strip())
        lines = [l.replace('@MODEL@', model) for l in tt[1]]
        if STEP1_OLD not in lines and STEP1_NEW not in lines:
            raise Fail('unexpected proof of the transport')
        lines = [STEP1_NEW if l == STEP1_OLD else l for l in lines]
        out += lines
        out.append('(* The theorem over the type classes of ADGlib, proved by Larus/geo. *)')
        out.append(apply)
    out.append('Qed.\n\nEnd %s.' % thm)
    open(tpath, 'w').write('\n'.join(out) + '\n')
    return {'steps': nsteps, 'tarski': int(tt is not None), 'unproved': 0, 'hints': len(extras)}


def tf_body(tf):
    while tf[0] == 'forall':
        tf = tf[2]
    if tf[0] == 'imp':
        return tf[1], tf[2]
    return None, tf


def norm(s):
    return re.sub(r'[\s()]', '', s)


def main():
    problem, axdir, proof_file, outdir = sys.argv[1:5]
    try:
        stats = translate(problem, axdir, proof_file, outdir)
        print('OK', ' '.join('%s=%d' % kv for kv in sorted(stats.items())))
    except (Fail, S.Fail, T.SortError) as e:
        print('FAIL', e)
        sys.exit(1)


if __name__ == '__main__':
    main()
