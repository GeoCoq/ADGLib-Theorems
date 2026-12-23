#!/usr/bin/env python3
"""Translate the TPTP axiom files of TPTP-ADGlib into Rocq type classes.

Usage: python3 tptp2rocq.py <directory of the .ax files> <output directory>

The TPTP files are untyped (fof).  The Rocq classes are many-sorted: the sort
of every symbol is given in SIGNATURE below, and the sorts of the variables of
an axiom are inferred from their occurrences (the script stops if an axiom is
not well sorted).  Equality of TPTP becomes the equivalence relation of the
sort ([=P=] for points, [=L=] for lines, ...), declared in
[ADGlib_signature.v] with the axioms of equality (every symbol respects the
equivalences).

A hypothesis [A & B => C] becomes [A -> B -> C].  The comment lines before an
axiom are kept as a Rocq comment.
"""

import os
import re
import sys

# Sorts: P point, D direction, A angle (modulo 180 degrees),
# N number (lengths, ratios, signed ratios, signed areas), V vector.
SORTS = 'PDANV'
SORT_NAME = {'P': 'Point', 'D': 'Dir', 'A': 'Angle', 'N': 'Num', 'V': 'Vec'}
EQ_NAME = {'P': 'eqP', 'D': 'eqD', 'A': 'eqA', 'N': 'eqN', 'V': 'eqV'}
EQ_NOTATION = {'P': '=P=', 'D': '=D=', 'A': '=A=', 'N': '=N=', 'V': '=V='}

# symbol: (argument sorts, result sort or None for a predicate)
FUNCTIONS = {
    'direction': ('PP', 'D'),
    'fullAngleLines': ('DD', 'A'),
    'fullAngle': ('PPPP', 'A'),
    'plus': ('AA', 'A'),
    'inverse': ('A', 'A'),
    'deg_0': ('', 'A'),
    'deg_90': ('', 'A'),
    'length': ('PP', 'N'),
    'ratio': ('NN', 'N'),
    'times': ('NN', 'N'),
    'reciprocal': ('N', 'N'),
    'negate': ('N', 'N'),
    'one': ('', 'N'),
    'r_1_1': ('', 'N'),
    'r_1_2': ('', 'N'),
    'r_2_1': ('', 'N'),
    'r_1_4': ('', 'N'),
    'r_4_1': ('', 'N'),
    'signedRatio': ('PPPP', 'N'),
    'signedAreaTriangle': ('PPP', 'N'),
    'vec': ('PP', 'V'),
    'vplus': ('VV', 'V'),
    'vzero': ('', 'V'),
}

PREDICATES = {
    'not_equal': 'PP',
    'nonzero': 'N',
}
for p in ['collinear', 'not_collinear', 'between', 'not_between', 'betweenNonStrict',
          'triangleNdg', 'isoscelesStrict', 'rightAngle', 'midpoint']:
    PREDICATES[p] = 'PPP'
for p in ['not_collinear4', 'congruent', 'parallel', 'perpendicular', 'not_parallel',
          'not_perpendicular', 'foot', 'concyclic', 'circumcenter', 'between_4', 'harmonic',
          'quadrilateral', 'parallelogram', 'rectangle', 'square', 'oppositeSides',
          'sameSide', 'not_opposite_sides']:
    PREDICATES[p] = 'PPPP'
for p in ['similarTrianglesDirectly', 'similarTrianglesOppositely',
          'congruentTrianglesDirectly', 'congruentTrianglesOppositely',
          'similarTriangles', 'sameOrientation',
          'sameBetweenness', 'sameAngleType', 'congruentTriangles']:
    PREDICATES[p] = 'PPPPPP'
for p in ['congruent_directed_angles', 'same_ratio']:
    PREDICATES[p] = 'PPPPPPPP'

# The other numeric constants (deg_k, r_p_q, l_p_q) are declared in the class
# [ADGlib_constant_symbols]; their sort is given by their prefix.
def constant_sort(name):
    if re.fullmatch(r'deg_\d+', name):
        return 'A'
    if re.fullmatch(r'[rl]_\d+_\d+', name):
        return 'N'
    return None

# ---------------------------------------------------------------------------
# Parsing

TOKEN = re.compile(r'\s*(=>|!|\[|\]|\(|\)|,|:|&|=|[A-Za-z_][A-Za-z0-9_]*)')

def tokenize(s):
    pos, out = 0, []
    s = s.rstrip()
    while pos < len(s):
        m = TOKEN.match(s, pos)
        if not m:
            raise ValueError('cannot tokenize: ' + s[pos:pos + 40])
        out.append(m.group(1))
        pos = m.end()
        while pos < len(s) and s[pos].isspace():
            pos += 1
    return out

class Parser:
    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.peek()
        if x is not None and tok != x:
            raise ValueError('expected %s, got %s at %s' % (x, tok, ' '.join(self.t[self.i:self.i + 8])))
        self.i += 1
        return tok

    # formula := '!' '[' vars ']' ':' formula | conj ('=>' formula)?
    def formula(self):
        if self.peek() == '!':
            self.eat('!'); self.eat('[')
            vs = [self.eat()]
            while self.peek() == ',':
                self.eat(','); vs.append(self.eat())
            self.eat(']'); self.eat(':')
            return ('forall', vs, self.formula())
        left = self.conj()
        if self.peek() == '=>':
            self.eat('=>')
            return ('imp', left, self.formula())
        return left

    def conj(self):
        parts = [self.unit()]
        while self.peek() == '&':
            self.eat('&'); parts.append(self.unit())
        return parts[0] if len(parts) == 1 else ('and', parts)

    def unit(self):
        if self.peek() == '(':
            self.eat('(')
            f = self.formula()
            self.eat(')')
            return f
        if self.peek() == '!':
            return self.formula()
        t1 = self.term()
        if self.peek() == '=':
            self.eat('=')
            return ('eq', t1, self.term())
        if t1[0] != 'app':
            raise ValueError('atom expected')
        return ('pred', t1[1], t1[2])

    def term(self):
        name = self.eat()
        if self.peek() == '(':
            self.eat('(')
            args = [self.term()]
            while self.peek() == ',':
                self.eat(','); args.append(self.term())
            self.eat(')')
            return ('app', name, args)
        if name[0].isupper():
            return ('var', name)
        return ('app', name, [])

# ---------------------------------------------------------------------------
# Sort inference

class SortError(Exception):
    pass

def fun_sig(name, nargs):
    if name in FUNCTIONS:
        args, res = FUNCTIONS[name]
        if len(args) != nargs:
            raise SortError('arity of ' + name)
        return args, res
    s = constant_sort(name)
    if s and nargs == 0:
        return '', s
    raise SortError('unknown function symbol ' + name)

def infer(f, env):
    """Fill env (variable -> sort) from the formula f."""
    def term_sort(t, expected=None):
        if t[0] == 'var':
            v = t[1]
            if expected is not None:
                if env.get(v, expected) != expected:
                    raise SortError('variable %s has sorts %s and %s' % (v, env[v], expected))
                env[v] = expected
            return env.get(v)
        args, res = fun_sig(t[1], len(t[2]))
        for a, s in zip(t[2], args):
            term_sort(a, s)
        if expected is not None and res != expected:
            raise SortError('%s has sort %s, expected %s' % (t[1], res, expected))
        return res
    k = f[0]
    if k == 'forall':
        infer(f[2], env)
    elif k == 'imp':
        infer(f[1], env); infer(f[2], env)
    elif k == 'and':
        for g in f[1]:
            infer(g, env)
    elif k == 'pred':
        if f[1] not in PREDICATES:
            raise SortError('unknown predicate ' + f[1])
        sorts = PREDICATES[f[1]]
        if len(sorts) != len(f[2]):
            raise SortError('arity of ' + f[1])
        for a, s in zip(f[2], sorts):
            term_sort(a, s)
    elif k == 'eq':
        s1 = term_sort(f[1])
        s2 = term_sort(f[2])
        s = s1 or s2
        if s is None:
            return
        term_sort(f[1], s); term_sort(f[2], s)

def eq_sort(f, env):
    def ts(t):
        if t[0] == 'var':
            return env.get(t[1])
        return fun_sig(t[1], len(t[2]))[1]
    return ts(f[1]) or ts(f[2])

# ---------------------------------------------------------------------------
# Printing

def pterm(t, top=True):
    if t[0] == 'var':
        return t[1]
    if not t[2]:
        return t[1]
    s = t[1] + ' ' + ' '.join(pterm(a, False) for a in t[2])
    return s if top else '(' + s + ')'

def patom(f, env):
    if f[0] == 'pred':
        return f[1] + ' ' + ' '.join(pterm(a, False) for a in f[2])
    if f[0] == 'eq':
        s = eq_sort(f, env)
        return '%s %s %s' % (pterm(f[1]), EQ_NOTATION[s], pterm(f[2]))
    if f[0] == 'and':
        return ' /\\ '.join(pwrap(g, env) for g in f[1])
    return pform(f, env)

def pwrap(f, env):
    s = patom(f, env)
    return '(' + s + ')' if f[0] in ('imp', 'forall', 'and') else s

def hyps(f):
    """The hypotheses of an implication, conjunctions split."""
    return f[1] if f[0] == 'and' else [f]

def pform(f, env, indent='    '):
    if f[0] == 'forall':
        vs = f[1]
        groups = []
        for v in vs:
            s = env.get(v)
            if s is None:
                raise SortError('cannot infer the sort of ' + v)
            if groups and groups[-1][0] == s:
                groups[-1][1].append(v)
            else:
                groups.append((s, [v]))
        binders = ' '.join('(%s : %s)' % (' '.join(g[1]), SORT_NAME[g[0]]) for g in groups)
        return 'forall %s,\n%s%s' % (binders, indent, pform(f[2], env, indent))
    if f[0] == 'imp':
        hs = [patom(h, env) for h in hyps(f[1])]
        concl = pform(f[2], env, indent)
        line = ' -> '.join(hs + [concl])
        if len(line) <= 90:
            return line
        return (' ->\n' + indent).join(hs + [concl])
    return patom(f, env)

# Comment lines of the .ax files about the origin of an axiom in Newclid's rules (its former name
# rNN_..., the rule, its Newclid and relaxed forms): left out of the Rocq files.
NEWCLID_LINE = re.compile(r'formerly r\d+[a-z]?(_\w*)?\b|r\d+[a-z]?\w*:|Newclid:|Relaxed:|'
                          r'\(side conditions relaxed|from: Newclid')

def clean_comment(lines):
    out = []
    for l in lines:
        l = l.strip()
        l = re.sub(r'^%+\s?', '', l)
        if re.fullmatch(r'[-=]*', l) or NEWCLID_LINE.match(l):
            continue
        l = l.replace('Not Newclid rules: exact', 'Exact')
        out.append(l.replace('(*', '( *').replace('*)', '* )'))
    while out and not out[-1]:
        out.pop()
    while out and not out[0]:
        out.pop(0)
    return out

def translate_file(path):
    # the first line of a fof can hold the whole axiom
    text = open(path).read()
    items = []
    comment = []
    lines = text.split('\n')
    i = 0
    while i < len(lines):
        st = lines[i].strip()
        if st.startswith('fof('):
            buf = st
            while not re.search(r'\)\s*\.\s*$', buf):
                i += 1
                nxt = lines[i].strip()
                if nxt.startswith('%'):
                    continue
                buf += ' ' + nxt
            m = re.match(r'fof\(\s*([A-Za-z0-9_]+)\s*,\s*axiom\s*,(.*)\)\s*\.\s*$', buf, re.S)
            if not m:
                raise ValueError('cannot read ' + buf[:80])
            items.append((comment, m.group(1), m.group(2)))
            comment = []
        else:
            comment.append(lines[i])
        i += 1
    return items, comment

def rocq_axiom(name, body):
    f = Parser(tokenize(body)).formula()
    env = {}
    infer(f, env)
    infer(f, env)
    return f, env

# ---------------------------------------------------------------------------

HEADER = """(** * {title}

    This file is generated by [tptp2rocq.py] from [{src}] of TPTP-ADGlib.
    Do not edit it: edit the TPTP file and run the script again.

    The TPTP equality is the equivalence relation of the sort of its
    arguments: [=P=] for points, [=D=] for directions,
    [=A=] for angles, [=N=] for numbers and [=V=] for vectors
    (see [ADGlib_signature.v]). *)

From ADGlib Require Import ADGlib_signature.

Local Open Scope ADGlib_scope.
"""

def comment_block(lines, indent='  '):
    c = clean_comment(lines)
    if not c:
        return ''
    body = ('\n' + indent + '   ').join(c)
    return indent + '(* ' + body + ' *)\n'

SIGNATURE_HEADER = """(** * The signature of TPTP-ADGlib

    This file is generated by [tptp2rocq.py].  Do not edit it: edit the
    script and run it again.

    The axiom files of TPTP-ADGlib ([Axioms/*.ax]) are untyped first-order
    formulas.  Here the symbols are typed with five sorts:
    - [Point]: points;
    - [Dir]: directions of lines, [direction A B] is the direction of the
      line AB;
    - [Angle]: directed angles of lines modulo 180 degrees,
      [fullAngleLines d e] is the angle from d to e;
    - [Num]: lengths, ratios, signed ratios and signed areas
      ([length A B], [ratio x y], [signedRatio A B C D], [signedAreaTriangle A B C]);
    - [Vec]: vectors ([vec A B]).

    Each sort comes with an equivalence relation, the equality of TPTP:
    [=P=], [=D=], [=A=], [=N=] and [=V=].  The class
    [ADGlib_equality] states that they are equivalence relations and that
    every symbol respects them, which are the axioms of equality of
    first-order logic.  A model may therefore interpret the equality of a
    sort by an equivalence relation rather than by the equality of Rocq. *)

From Stdlib Require Import Morphisms Setoid.

Declare Scope ADGlib_scope.
Delimit Scope ADGlib_scope with adglib.
"""

def emit_signature(dst):
    out = [SIGNATURE_HEADER]
    out.append('\nClass ADGlib_signature := {\n')
    fields = ['  %s : Type' % SORT_NAME[s] for s in SORTS]
    fields += ['  %s : %s -> %s -> Prop' % (EQ_NAME[s], SORT_NAME[s], SORT_NAME[s]) for s in SORTS]
    for f, (args, res) in FUNCTIONS.items():
        fields.append('  %s : %s' % (f, ' -> '.join([SORT_NAME[a] for a in args] + [SORT_NAME[res]])))
    for p, args in PREDICATES.items():
        fields.append('  %s : %s' % (p, ' -> '.join([SORT_NAME[a] for a in args] + ['Prop'])))
    out.append(';\n'.join(fields))
    out.append('\n}.\n\n')
    for s in SORTS:
        out.append('Infix "%s" := %s (at level 70) : ADGlib_scope.\n' % (EQ_NOTATION[s], EQ_NAME[s]))
    out.append('\nLocal Open Scope ADGlib_scope.\n')
    out.append('\nClass ADGlib_equality `{ADGlib_signature} := {\n')
    fields = ['  %s_equivalence : Equivalence %s' % (EQ_NAME[s], EQ_NAME[s]) for s in SORTS]
    def binders(args):
        xs = ['x%d' % i for i in range(len(args))]
        ys = ['y%d' % i for i in range(len(args))]
        bs = ' '.join('(%s %s : %s)' % (x, y, SORT_NAME[a]) for x, y, a in zip(xs, ys, args))
        hs = ' -> '.join('%s %s %s' % (x, EQ_NOTATION[a], y) for x, y, a in zip(xs, ys, args))
        return xs, ys, bs, hs
    for f, (args, res) in FUNCTIONS.items():
        if not args:
            continue
        xs, ys, bs, hs = binders(args)
        fields.append('  %s_morphism :\n    forall %s,\n    %s ->\n    %s %s %s %s' %
                      (f, bs, hs, f + ' ' + ' '.join(xs), EQ_NOTATION[res], f + ' ' + ' '.join(ys), ''))
    for p, args in PREDICATES.items():
        xs, ys, bs, hs = binders(args)
        fields.append('  %s_morphism :\n    forall %s,\n    %s ->\n    %s -> %s' %
                      (p, bs, hs, p + ' ' + ' '.join(xs), p + ' ' + ' '.join(ys)))
    out.append(';\n'.join(x.rstrip() for x in fields))
    out.append('\n}.\n')
    out.append(SIGNATURE_FOOTER)
    open(os.path.join(dst, 'ADGlib_signature.v'), 'w').write(''.join(out))

SIGNATURE_FOOTER = """
#[export] Existing Instance eqP_equivalence.
#[export] Existing Instance eqD_equivalence.
#[export] Existing Instance eqA_equivalence.
#[export] Existing Instance eqN_equivalence.
#[export] Existing Instance eqV_equivalence.
"""


# ---------------------------------------------------------------------------
# The axiom files and the classes
#
# TPTP-ADGlib (Tarski2IMO adglib-categories, 2026-12-17) splits its axioms by the geometry in
# which they hold (Axioms/axiom_categories.tsv): neutral geometry in any
# dimension, neutral plane geometry, Euclidean geometry in any dimension and
# Euclidean plane geometry; the axioms on numbers, directions, directed
# angles and vectors count as Euclidean.  The first four files are included
# by every conjecture, the four ADGlib_unused_* files by none.

STEMS = ['ADGlib_neutral', 'ADGlib_neutral_2D', 'ADGlib_euclidean', 'ADGlib_euclidean_2D',
         'ADGlib_unused_neutral', 'ADGlib_unused_neutral_2D', 'ADGlib_unused_euclidean',
         'ADGlib_unused_euclidean_2D']
AX_FILES = [s + '.ax' for s in STEMS]

def category(stem):
    return stem.replace('ADGlib_unused_', '').replace('ADGlib_', '')

CATEGORY_TEXT = {
    'neutral': 'neutral geometry, in any dimension',
    'neutral_2D': 'neutral plane geometry',
    'euclidean': 'Euclidean geometry, in any dimension',
    'euclidean_2D': 'Euclidean plane geometry',
}

# The Tarski axioms of each category (GeoCoq classes).
CONTEXT = {
    'neutral': 'Context {Tn   : Tarski_neutral}\n        {TnEQD: Tarski_neutral_dec Tn}\n'
               '        {TL2D : Tarski_lower_2D Tn}.\n',
    'neutral_2D': 'Context {Tn   : Tarski_neutral}\n        {TnEQD: Tarski_neutral_dec Tn}\n'
                  '        {TL2D : Tarski_lower_2D Tn}\n        {T2D  : Tarski_2D TnEQD TL2D}.\n',
    'euclidean': 'Context {Tn   : Tarski_neutral}\n        {TnEQD: Tarski_neutral_dec Tn}\n'
                 '        {TL2D : Tarski_lower_2D Tn}.\nContext {TE   : Tarski_euclidean TnEQD TL2D}.\n',
    'euclidean_2D': 'Context {Tn   : Tarski_neutral}\n        {TnEQD: Tarski_neutral_dec Tn}\n'
                    '        {TL2D : Tarski_lower_2D Tn}\n        {T2D  : Tarski_2D TnEQD TL2D}.\n'
                    'Context {TE   : Tarski_euclidean TnEQD TL2D}.\n',
}

# The symbols that the model of points (ADGlib_point_model.v) does not
# interpret: an axiom which uses one of them is proved in the model of the
# Euclidean plane (ADGlib_model.v) only.
NON_POINT = set(FUNCTIONS) | {'nonzero', 'harmonic', 'congruent_directed_angles', 'same_ratio'}

# The axioms on points of the neutral classes and of the Euclidean classes in
# any dimension that are not (yet) proved in the model of points of their
# geometry (in_plane.txt, one name per line): they are proved in the
# model of the Euclidean plane, in the class <stem>_in_plane.
def read_in_plane():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'in_plane.txt')
    if not os.path.exists(path):
        return set()
    return {l.split()[0] for l in open(path) if l.strip() and not l.startswith('#')}

IN_PLANE = read_in_plane()

# An axiom is a fact about the numeric constants (deg_k, r_p_q, l_p_q, other
# than those of the signature: deg_0, deg_90, r_1_1, r_1_2, ...) if it
# mentions one of them; these facts are gathered in the classes of
# constants, whose model takes an angle u of one degree.
CONST_RE = re.compile(r'\b(?:deg_\d+|[rl]_\d+_\d+)\b')

def is_constant_fact(body):
    cs = CONST_RE.findall(body)
    # a constant of the classes of constants, or a ground fact about numbers
    return any(c not in FUNCTIONS for c in cs) or (bool(cs) and '!' not in body)

def needs_plane(stem, name, body):
    """the axiom is proved in the model of the Euclidean plane only"""
    if category(stem) == 'euclidean_2D':
        return False
    return name in IN_PLANE or bool(set(re.findall(r'[A-Za-z_0-9]+', body)) & NON_POINT)

# The classes: (class, axiom file, kind): 'geo' the axioms proved in the
# geometry of the file, 'in_plane' those of the file proved in the Euclidean
# plane only, 'const' the facts about the constants.
CLASSES = []
CONSTANT_CLASSES = []
for _s in STEMS:
    CLASSES.append((_s, [_s + '.ax'], 'geo'))
    if category(_s) != 'euclidean_2D':
        CLASSES.append((_s + '_in_plane', [_s + '.ax'], 'in_plane'))
    if category(_s).startswith('euclidean'):
        CONSTANT_CLASSES.append((_s + '_constants', [_s + '.ax'], 'const'))
CONSTANT_FILES = AX_FILES

def module_items(src, module):
    """The axioms (comment, name, body) of a class, and the header and the
    tail comments of its file."""
    for cls, files, kind in CLASSES + CONSTANT_CLASSES:
        if cls == module:
            break
    else:
        raise KeyError('unknown class ' + module)
    out, head, tail = [], [], []
    for k, fn in enumerate(files):
        items, t = translate_file(os.path.join(src, fn))
        stem = fn[:-3]
        if k == 0:
            head = items[0][0] if items else []
            tail = t
        for j, (comment, name, body) in enumerate(items):
            if j == 0:
                comment = []
            const = is_constant_fact(body)
            if kind == 'const':
                ok = const
            elif kind == 'in_plane':
                ok = not const and needs_plane(stem, name, body)
            else:
                ok = not const and not needs_plane(stem, name, body)
            if ok:
                out.append((comment, name, body))
    return out, head, tail, files

def class_text(src, classname, params, first):
    items, head, tail, files = module_items(src, classname)
    kind = [k for c, f, k in CLASSES + CONSTANT_CLASSES if c == classname][0]
    out = []
    if first:
        head = clean_comment(head)
        if head:
            out.append('\n(* ' + '\n   '.join(head) + ' *)\n')
    if kind == 'in_plane':
        out.append('\n(** The axioms of [%s] proved, for now, only in the model of the Euclidean\n'
                   '    plane: they use directions, angles, numbers or vectors, which the model\n'
                   '    of points does not interpret, or their proof needs more than the axioms of\n'
                   '    %s (in_plane.txt). *)\n' % (files[0], CATEGORY_TEXT[category(files[0][:-3])]))
    out.append('\nClass %s %s := {\n' % (classname, params))
    fields = []
    for k, (comment, name, body) in enumerate(items):
        f, env = rocq_axiom(name, body)
        block = comment_block(comment) if k > 0 else ''
        block += '  %s :\n    %s' % (name, pform(f, env))
        fields.append(block)
    out.append(';\n'.join(fields))
    out.append('\n}.\n')
    if first and kind == 'geo':
        c = clean_comment(tail)
        if c:
            out.append('\n(* ' + '\n   '.join(c) + ' *)\n')
    return ''.join(out), len(items), files

def emit_class_file(src, stem, dst):
    """<stem>.v: the class <stem> and, unless the file is Euclidean plane
    geometry, the class <stem>_in_plane."""
    text, n, files = class_text(src, stem, '`{ADGlib_equality}', True)
    out = [HEADER.format(title='The axioms of ' + files[0] + ': ' + CATEGORY_TEXT[category(stem)],
                         src=files[0]), text]
    counts = [n]
    if category(stem) != 'euclidean_2D':
        t2, n2, _ = class_text(src, stem + '_in_plane', '`{ADGlib_equality}', False)
        out.append(t2)
        counts.append(n2)
    open(os.path.join(dst, stem + '.v'), 'w').write(''.join(out))
    return counts

def main():
    src, dst = sys.argv[1], sys.argv[2]
    emit_signature(dst)
    for stem in STEMS:
        print(stem + '.v', emit_class_file(src, stem, dst))
    emit_constant_symbols(src, dst)
    for cls, files, kind in CONSTANT_CLASSES:
        items, _, _, _ = module_items(src, cls)
        out = [HEADER.format(title='The facts about the numeric constants of ' + files[0], src=files[0]),
               'From ADGlib Require Import ADGlib_constant_symbols.\n']
        out.append('\nClass %s `{ADGlib_constant_symbols} := {\n' % cls)
        fields = []
        for comment, name, body in items:
            f, env = rocq_axiom(name, body)
            c = clean_comment(comment)
            block = ''
            if c:
                block += '\n'.join(['  (* ' + l + ' *)' if l else '' for l in c]) + '\n'
            block += '  %s : %s' % (name, pform(f, env))
            fields.append(block)
        out.append(';\n'.join(fields) + '\n}.\n')
        open(os.path.join(dst, cls + '.v'), 'w').write(''.join(out))
        print(cls + '.v', len(items))

def constant_symbols(src):
    consts = set()
    for fn in CONSTANT_FILES:
        for _, name, body in translate_file(os.path.join(src, fn))[0]:
            consts |= set(re.findall(r'\b(?:deg|r|l)_\d+(?:_\d+)?\b', body))
    consts -= set(FUNCTIONS)
    def key(c):
        parts = c.split('_')
        return (parts[0], [int(x) for x in parts[1:]])
    return sorted(consts, key=key)

def emit_constant_symbols(src, dst):
    consts = constant_symbols(src)
    out = [HEADER.format(title='The numeric constants of TPTP-ADGlib', src=' and '.join(AX_FILES))]
    out.append("""
(** The numeric constants which are not in [ADGlib_signature]: [deg_k] is
    the angle of k degrees, [r_p_q] the ratio p/q and [l_p_q] the length
    p/q (in some unit). *)

Class ADGlib_constant_symbols `{ADGlib_signature} := {
""")
    out.append(';\n'.join('  %s : %s' % (c, SORT_NAME[constant_sort(c)]) for c in consts))
    out.append('\n}.\n')
    open(os.path.join(dst, 'ADGlib_constant_symbols.v'), 'w').write(''.join(out))
    print('ADGlib_constant_symbols.v', len(consts))


# ---------------------------------------------------------------------------
# Skeleton of the proofs in the model (run once, then edited by hand; the files
# ADGlib_GeoCoq.v, ADGlib_definitions_GeoCoq.v and ADGlib_unused_GeoCoq.v are
# the source of these proofs, edited by hand since 2026-12-17; their final
# instance {| <Class>.<axiom> := <axiom>; .. |} is checked by Rocq against the
# classes generated from the .ax files, so a statement that differs from its
# axiom does not compile):
#   python3 tptp2rocq.py --skeleton <TPTP-ADGlib>/Axioms <Class> <out.v>

# The predicates of GeoCoq with the name of a predicate of ADGlib (gc_<name> in the proofs).
GC_CLASH = [('congruent', 'GeoCoq.Axioms.tarski_axioms.congruent'),
            ('congruentTriangles', 'GeoCoq.Axioms.Definitions.congruentTriangles'),
            ('oppositeSides', 'GeoCoq.Axioms.Definitions.oppositeSides'),
            ('sameSide', 'GeoCoq.Axioms.Definitions.sameSide'),
            ('rightAngle', 'GeoCoq.Axioms.Definitions.rightAngle'),
            ('similarTriangles', 'GeoCoq.Axioms.Definitions.similarTriangles'),
            ('sameOrientation', 'GeoCoq.Main.Annexes.line_angles_ratios.sameOrientation')]
GC_NOTATIONS = ''.join('Local Notation gc_%s := %s (only parsing).\n' % c for c in GC_CLASH)

SKELETON_HEADER = """(** * The axioms of {src} hold in the model of GeoCoq *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_GM_lemmas.
Require Import ADGlib.ADGlib_area_lemmas.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.{module}.

(** The predicates of GeoCoq whose names are also those of predicates of
    ADGlib (the names of the ADG signature): in this file the names are those
    of ADGlib, and the proofs write the predicates of GeoCoq gc_<name>. *)
{gc_notations}
Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Section {module}_GeoCoq.

{context}
Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Add Ring ADGlibRingP : ringF.
Add Field ADGlibFieldP : fieldF.

Ltac prep := prepare ADGM SS U1 U2 og.
"""

def emit_skeleton(src, module, outpath):
    """src: the directory of the .ax files; module: a class of CLASSES (its axioms, in the order of the class)."""
    items, _, _, files = module_items(src, module)
    out = [SKELETON_HEADER.format(src=' and '.join(files), module=module, gc_notations=GC_NOTATIONS,
                                  context=CONTEXT['euclidean_2D'])]
    names = []
    for _, name, body in items:
        f, env = rocq_axiom(name, body)
        names.append(name)
        out.append('\nLemma %s :\n  %s.\nProof.\nprep.\nAdmitted.\n' % (name, pform(f, env, '  ')))
    out.append('\nLemma %s_from_GeoCoq : @%s.%s _ ADGME.\nProof.\n' % (module, module, module))
    out.append('exact {|\n' + ';\n'.join('  %s.%s := %s' % (module, n, n) for n in names) + '\n|}.\nQed.\n')
    out.append('\nEnd %s_GeoCoq.\n' % module)
    open(outpath, 'w').write(''.join(out))

def check_proofs(src, module, vpath):
    """The lemmas of a hand-written file of proofs in the model (e.g. ADGlib_unused_GeoCoq.v, which has
    no final instance for Rocq to check) against the axioms of the class: each axiom with a lemma must
    have its statement; prints the axioms without a lemma and the lemmas with another statement."""
    items, _, _, _ = module_items(src, module)
    text = open(vpath).read()
    norm = lambda x: re.sub(r'\s+', ' ', x).strip()
    missing, wrong = [], []
    for _, name, body in items:
        f, env = rocq_axiom(name, body)
        m = re.search(r'^Lemma %s\s*:\s*(.*?)\.\s*\nProof\.' % re.escape(name), text, re.M | re.S)
        if not m:
            missing.append(name)
        elif norm(m.group(1)) != norm(pform(f, env, '  ')):
            wrong.append(name)
    print('%s: %d axioms, %d without a lemma, %d with another statement' % (
        module, len(items), len(missing), len(wrong)))
    if missing:
        print('  without a lemma: ' + ', '.join(missing))
    if wrong:
        print('  another statement: ' + ', '.join(wrong))
    return not wrong

if len(sys.argv) > 1 and sys.argv[1] == '--check':
    #   python3 tptp2rocq.py --check <TPTP-ADGlib>/Axioms <Class> <file.v>
    sys.exit(0 if check_proofs(sys.argv[2], sys.argv[3], sys.argv[4]) else 1)

if len(sys.argv) > 1 and sys.argv[1] == '--skeleton':
    emit_skeleton(sys.argv[2], sys.argv[3], sys.argv[4])
    sys.exit(0)

CONSTANT_TACTICS = [('nonzero_', 'cbn; try unfold nonzeroM; cbn; reflexivity'),
                    ('nz_', 'cbn; try unfold nonzeroM; cbn; reflexivity'),
                    ('ratio_self_', 'apply ratio_self_M'),
                    ('ratio_inv_', 'apply ratio_inv_M'),
                    ('ratio_mul_', 'apply ratio_mul_M'),
                    ('ratio_one_', 'apply ratio_one_M; assumption')]

def emit_constants_proofs(axdir, module, outpath):
    """The facts of a constants class hold in the model: the ground facts by
    computation ([const_tac]), the lemmas on ratios with the length
    constants as instances of the lemmas of the model."""
    items, _, _, files = module_items(axdir, module)
    fn = ' and '.join(files)
    consts = constant_symbols(axdir)
    def value(c):
        parts = c.split('_')
        if parts[0] == 'deg':
            return 'powA u %s' % parts[1]
        return '(num %s / num %s, 0)' % (parts[1], parts[2])
    out = ["""(** * The facts about the constants of {fn} hold in the model of GeoCoq

    This file is generated by [tptp2rocq.py] from [{fn}].  The numbers and
    the angles need the parallel postulate and the plane: the facts are
    proved in the model of a Euclidean Tarski plane with an orthonormal grid.

    The angle of k degrees is k u, for any angle u such that 90 u is the
    right angle (u is the angle of 1 degree in the intended model, which
    exists when the field of coordinates is the field of real numbers; the
    angle of 45 degrees is such an angle in any model, see
    [deg45_right]).  The ratio and the length p/q are the number p/q. *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_area_lemmas.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_signature.
Require Import ADGlib.ADGlib_constant_symbols.
Require ADGlib.{module}.

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Section {module}_GeoCoq.

{context}
Add Ring ADGlibRingK : ringF.
Add Field ADGlibFieldK : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Variable u : F2.
Hypothesis Hu : eqProj (powA u 90) deg90M.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.

#[local] Instance ADGC : ADGlib_constant_symbols := {{|
""".format(fn=fn, module=module, context=CONTEXT['euclidean_2D'])]
    out.append(';\n'.join('  ADGlib_constant_symbols.%s := %s' % (c, value(c)) for c in consts))
    out.append('\n|}.\n')
    names = []
    former = {}
    tsv = os.path.join(axdir, 'axiom_names.tsv')
    if os.path.exists(tsv):
        for line in open(tsv).read().splitlines()[1:]:
            cols = line.split('\t')
            if len(cols) >= 2:
                former[cols[1]] = cols[0]
    for comment, name, body in items:
        f, env = rocq_axiom(name, body)
        names.append(name)
        # the tactic is chosen by the name of the fact, or by its former name
        # (Axioms/axiom_names.tsv, the renaming of 2026-12-10)
        old = former.get(name, name)
        tac = next((t for pre, t in CONSTANT_TACTICS if name.startswith(pre) or old.startswith(pre)), 'cbn; first [const_tac u Hu | apply inverse_deg90_M | (split; cbn; first [reflexivity | ring | field; numnz])]')
        out.append('\nLemma %s :\n  %s.\nProof. intros; cbn in *; %s. Qed.\n' % (name, pform(f, env, '  '), tac))
    out.append('\nLemma %s_from_GeoCoq : %s.%s.\nProof.\n' % (module, module, module))
    out.append('exact {|\n' + ';\n'.join('  %s.%s := %s' % (module, n, n) for n in names) + '\n|}.\nQed.\n')
    out.append('\nEnd %s_GeoCoq.\n' % module)
    open(outpath, 'w').write(''.join(out))
    print('%d facts, %d constants' % (len(names), len(consts)))

if len(sys.argv) > 1 and sys.argv[1] == '--constants-proofs':
    # --constants-proofs <Axioms dir> <Module> <out.v>
    emit_constants_proofs(sys.argv[2], sys.argv[3], sys.argv[4])
    sys.exit(0)

if __name__ == '__main__':
    main()
