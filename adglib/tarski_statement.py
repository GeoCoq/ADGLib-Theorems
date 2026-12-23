#!/usr/bin/env python3
"""The statement of a theorem of ADGlib in Tarski's language, and its proof
from the theorem in the model of ADGlib built from Tarski's axioms.

Used by the translation of the proofs of Larus/geo into Rocq
(larus_geo/larus2rocq.py):

* reading a TPTP problem (read_problem) and its formulas (parse_formula);
* the Rocq names (ident) and the predicates of ADGlib whose names are also
  those of GeoCoq, written adg_<name> in the files stated in Tarski's
  language (CLASH, adg_names);
* the Require lines, the context and the first step of these files
  (TARSKI_REQUIRES, tarski_requires, MODEL_REQUIRES, TARSKI_CONTEXT,
  TARSKI_PREFIX, TARSKI_STEP1);
* the statement in Tarski's language and the transport of the hypotheses
  and of the conclusion between the points and their coordinates
  (TARSKI_PRED, tarski_theorem).
"""
import math, os, re, sys, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tptp2rocq as T   # noqa: E402

class Fail(Exception):
    pass

# ---------------------------------------------------------------------------
# Parsing TPTP formulas (the subset used by TPTP-ADGlib)

TOK = re.compile(r"\s*(\$false|\$true|<=>|=>|!=|[!?\[\]():,&|~=]|'[^']*'|[A-Za-z_$][A-Za-z0-9_$]*)")

def tokenize(s):
    out, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m:
            raise Fail('cannot tokenize ' + s[pos:pos + 30])
        out.append(m.group(1))
        pos = m.end()
        while pos < len(s) and s[pos].isspace():
            pos += 1
    return out

class FParser:
    """Formulas: ('forall'|'exists', vars, f), ('not', f), ('and'|'or', [fs]),
    ('imp', a, b), ('iff', a, b), ('atom', atom), ('false',), ('true',)."""

    def __init__(self, toks):
        self.t, self.i = toks, 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.peek()
        if x is not None and tok != x:
            raise Fail('expected %s got %s' % (x, tok))
        self.i += 1
        return tok

    def formula(self):
        left = self.unitary()
        op = self.peek()
        if op in ('&', '|'):
            parts = [left]
            while self.peek() == op:
                self.eat()
                parts.append(self.unitary())
            return ('and' if op == '&' else 'or', parts)
        if op == '=>':
            self.eat()
            return ('imp', left, self.unitary())
        if op == '<=>':
            self.eat()
            return ('iff', left, self.unitary())
        return left

    def unitary(self):
        tok = self.peek()
        if tok in ('!', '?'):
            self.eat()
            self.eat('[')
            vs = [self.eat()]
            if self.peek() == ':':          # typed variable (TFF)
                self.eat(':')
                self.eat()
            while self.peek() == ',':
                self.eat(',')
                vs.append(self.eat())
                if self.peek() == ':':
                    self.eat(':')
                    self.eat()
            self.eat(']')
            self.eat(':')
            return ('forall' if tok == '!' else 'exists', vs, self.unitary())
        if tok == '~':
            self.eat()
            return ('not', self.unitary())
        if tok == '(':
            self.eat()
            f = self.formula()
            self.eat(')')
            return f
        if tok == '$false':
            self.eat()
            return ('false',)
        if tok == '$true':
            self.eat()
            return ('true',)
        t = self.term()
        if self.peek() == '=':
            self.eat()
            return ('atom', ('=', t, self.term()))
        if self.peek() == '!=':
            self.eat()
            return ('not', ('atom', ('=', t, self.term())))
        return ('atom', ('P', t[1], t[2]))

    def term(self):
        name = self.eat()
        if self.peek() == '(':
            self.eat('(')
            args = [self.term()]
            while self.peek() == ',':
                self.eat(',')
                args.append(self.term())
            self.eat(')')
            return ('F', name, tuple(args))
        if name[0].isupper():
            return ('V', name)
        return ('F', name, ())

def parse_formula(s):
    p = FParser(tokenize(s))
    f = p.formula()
    if p.peek() is not None:
        raise Fail('trailing tokens in formula: ' + ' '.join(p.t[p.i:p.i + 5]))
    return f

def read_fofs(path):
    """(name, role, body) of the fof formulas of a TPTP file."""
    text = open(path).read()
    text = '\n'.join(l for l in text.split('\n') if not l.lstrip().startswith('%'))
    out = []
    for m in re.finditer(r'fof\(\s*(\w+)\s*,\s*(\w+)\s*,', text):
        start = m.end()
        depth, j = 1, start
        while depth:
            if text[j] == '(':
                depth += 1
            elif text[j] == ')':
                depth -= 1
            j += 1
        out.append((m.group(1), m.group(2), text[start:j - 1]))
    return out

def read_problem(path, axioms_dir=None):
    """The axioms and the conjecture of a problem.  With axioms_dir, the
    axioms are read from the files the problem includes (TPTP-ADGlib/Axioms)."""
    incs = re.findall(r"^include\('([^']*)'", open(path).read(), re.M)
    axioms, conj = {}, None
    if axioms_dir:
        for inc in incs:
            for name, role, body in read_fofs(os.path.join(axioms_dir, os.path.basename(inc))):
                axioms[name] = body
    text = open(path).read()
    text = '\n'.join(l for l in text.split('\n') if not l.lstrip().startswith('%'))
    for m in re.finditer(r'fof\(\s*(\w+)\s*,\s*(\w+)\s*,', text):
        start = m.end()
        depth, j = 1, start
        while depth:
            if text[j] == '(':
                depth += 1
            elif text[j] == ')':
                depth -= 1
            j += 1
        body = text[start:j - 1]
        if m.group(2) == 'conjecture':
            conj = (m.group(1), body)
        else:
            axioms[m.group(1)] = body
    return axioms, conj, incs

def ident(name):
    n = re.sub(r'[^A-Za-z0-9_]', '_', name)
    if not n[0].isalpha():
        n = 'thm_' + n
    return n

# The predicates of ADGlib whose names are also predicates of GeoCoq: in the
# files with a statement in Tarski's language, the names are those of GeoCoq,
# and the proof refers to the predicates of ADGlib as adg_<name>.
CLASH = ('between', 'circumcenter', 'collinear', 'concyclic', 'congruent', 'congruentTriangles',
         'midpoint', 'oppositeSides', 'parallel', 'parallelogram', 'perpendicular', 'rectangle',
         'rightAngle', 'sameSide', 'similarTriangles', 'square')

def adg_names(text):
    return re.sub(r'(?<![A-Za-z0-9_.\'])(%s)(?![A-Za-z0-9_\'])' % '|'.join(CLASH), r'adg_\1', text)

TARSKI_REQUIRES = """Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require ADGlib.ADGlib_bridges ADGlib.ADGlib_euclidean_constants_GeoCoq ADGlib.ADGlib_signed_model.
Require ADGlib.ADGlib_concl_anglesum ADGlib.ADGlib_concl_ratio2 ADGlib.ADGlib_concl_sr3.
Require Import ADGlib.ADGlib_model ADGlib.ADGlib_equality_GeoCoq ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_instances.
From ADGlib Require Import ADGlib_signature.
From ADGlib Require Import ADGlib_neutral ADGlib_neutral_2D ADGlib_euclidean ADGlib_euclidean_2D.
From ADGlib Require Import ADGlib_constant_symbols ADGlib_euclidean_constants ADGlib_euclidean_2D_constants.
From Stdlib Require Import Morphisms Setoid RelationClasses.

(** The statement uses the predicates of GeoCoq; in the proof, the predicates
    of ADGlib with the same names are written adg_<name>. *)
Import GeoCoq.Axioms.tarski_axioms GeoCoq.Axioms.Definitions GeoCoq.Main.Highschool.circumcenter.
""" + ''.join('Notation adg_%s := ADGlib.ADGlib_signature.%s (only parsing).\n' % (n, n)
               for n in CLASH) + """
Local Open Scope ADGlib_scope.
"""

TARSKI_REQUIRES_DEG = TARSKI_REQUIRES.replace(
    'Require Import GeoCoq.Main.Annexes.line_angles_ratios.\n',
    'Require Import GeoCoq.Main.Annexes.line_angles_ratios.\n'
    'Require Import ADGlib.ADGlib_line_angle_degrees.\n'
    'Require ADGlib.ADGlib_degree_unit_model.\n')

DEG_EXTRA = '''
    [lineAngleDegrees k A B C D]: the directed angle of the lines AB and CD
    is k degrees ([ADGlib_line_angle_degrees.v]).  No continuity axiom is
    needed: a hypothesis provides the unit of the angles of the statement
    ([ADGlib_degree_unit_model.v]).'''

UM = 'ADGlib.ADGlib_degree_unit_model.'

# the units for which the axioms on the constants are checked (unit_relations_check)
UNITS = (1, 6, 9, 10, 15, 18, 30, 45, 90)

def degree_unit(hyps, concls):
    """The unit G (degrees) of the angles of k degrees of a statement, and the
    index of a hypothesis that provides it (gcd(k, 90) = G); hyps, concls:
    lists of (index, k)."""
    for _i, k in hyps + concls:
        if not 1 <= k < 180:
            raise Fail('lineAngleDegrees: %d degrees' % k)
    g = 90
    for _i, k in hyps + concls:
        g = math.gcd(g, k)
    if g not in UNITS:
        raise Fail('no model of the constants with a unit of %d degrees' % g)
    for i, k in hyps:
        if math.gcd(k, 90) == g:
            return g, i
    raise Fail('no hypothesis provides the unit of %d degrees' % g)

def degree_steps(g, src, degs):
    """The steps that take the unit u of g degrees from the hypothesis number
    src, and read the hypotheses degs (index, k, points) in the model."""
    k, pts = next((k, x) for i, k, x in degs if i == src)
    return (['(* The unit u of %d degrees, given by the angle of %d degrees of Hyp%d. *)' % (g, k, src),
             'destruct (%slineAngleDegrees_unit %s %d %s Hyp%d %d %d eq_refl eq_refl)\n  as [u [Hu hk]].' % (
                 UM, GRID, k, ' '.join(pts), src, g, 90 // g)] +
            ['apply (hk %d%%nat eq_refl) in Hyp%d.' % (k // g, i) for i, k, _x in degs])

def tarski_requires(deg, rul):
    r = TARSKI_REQUIRES_DEG if deg else TARSKI_REQUIRES
    if rul:
        r = r.replace('Require Import GeoCoq.Main.Annexes.line_angles_ratios.\n',
                      'Require Import GeoCoq.Main.Annexes.line_angles_ratios.\nRequire Import ADGlib.ADGlib_rulers.\n'
                      'Require ADGlib.ADGlib_rulers_model.\n')
    return r

MODEL_REQUIRES = """Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_model ADGlib.ADGlib_equality_GeoCoq ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_instances.
Require ADGlib.ADGlib_euclidean_constants_GeoCoq.
From ADGlib Require Import ADGlib_signature.
From ADGlib Require Import ADGlib_neutral ADGlib_neutral_2D ADGlib_euclidean ADGlib_euclidean_2D.
From ADGlib Require Import ADGlib_constant_symbols ADGlib_euclidean_constants ADGlib_euclidean_2D_constants.
From Stdlib Require Import Morphisms Setoid RelationClasses.

Local Open Scope ADGlib_scope.
"""

TARSKI_CONTEXT = """Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}."""

TARSKI_PREFIX = """  forall (s0 u1 u2 : Tpoint) (og : Cs O coordinates_with_functions.E s0 u1 u2),
  let adg_m := ADGlib_model s0 u1 u2 og in
  let adg_e := ADGlib_equality_GeoCoq s0 u1 u2 og in
  let adg_s := ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGC s0 u1 u2 og (OneF, OneF) in
"""

TARSKI_STEP1 = """intros s0 u1 u2 og adg_m adg_e adg_s.
(* Step 1: the type classes of ADGlib hold in the model of Tarski's axioms. *)
destruct (ADGlib_core_from_GeoCoq s0 u1 u2 og) as [adg_n [adg_np [adg_n2 [adg_n2p [adg_u [adg_up adg_u2]]]]]].
destruct (ADGlib_constants_from_GeoCoq s0 u1 u2 og (OneF, OneF) deg45_right) as [adg_c adg_c2]."""

# ---------------------------------------------------------------------------
# The statement in Tarski's language
#
# The predicates of ADGlib on points are interpreted in the model by the
# predicates of GeoCoq on the points with these coordinates (lift3, lift4,
# lift6 in ADGlib_model.v); the equations between angles, ratios and lengths
# by equalLineAngles, equalRatios and congruent (ADGlib_bridges.v).  For each
# predicate: the arity, the predicate R of GeoCoq given to liftN, and how the
# atom is written in the statement.

TARSKI_PRED = {
    'collinear': (3, 'collinear', 'collinear {0} {1} {2}'),
    'not_collinear': (3, '(fun A B C => ~ collinear A B C)', '~ collinear {0} {1} {2}'),
    'triangleNdg': (3, '(fun A B C => ~ collinear A B C)', '~ collinear {0} {1} {2}'),
    'between': (3, 'between', 'between {0} {1} {2}'),
    'not_between': (3, '(fun A B C => ~ between A B C)', '~ between {0} {1} {2}'),
    'betweenNonStrict': (3, 'betweenNonStrict', 'betweenNonStrict {0} {1} {2}'),
    'isoscelesStrict': (3, '(fun X Y Z => congruent X Y Y Z)', 'congruent {0} {1} {1} {2}'),
    'rightAngle': (3, '(fun X Y Z => perpendicular X Y Y Z)', 'perpendicular {0} {1} {1} {2}'),
    'midpoint': (3, 'midpoint', 'midpoint {0} {1} {2}'),
    # not in ADGlib (no axiom, Larus/geo warns): GeoCoq's obtuse, the angle at the middle point
    'obtuse': (3, 'obtuse', 'obtuse {0} {1} {2}'),
    'not_collinear4': (4, 'ADGlib.ADGlib_model.notAllCollinear4',
                       '(~ collinear {0} {1} {2} \\/ ~ collinear {0} {1} {3} \\/ '
                       '~ collinear {0} {2} {3} \\/ ~ collinear {1} {2} {3})'),
    'congruent': (4, 'congruent', 'congruent {0} {1} {2} {3}'),
    'parallel': (4, 'parallel', 'parallel {0} {1} {2} {3}'),
    'perpendicular': (4, 'perpendicular', 'perpendicular {0} {1} {2} {3}'),
    'not_parallel': (4, '(fun A B C D => ~ parallel A B C D)', '~ parallel {0} {1} {2} {3}'),
    'not_perpendicular': (4, '(fun A B C D => ~ perpendicular A B C D)',
                          '~ perpendicular {0} {1} {2} {3}'),
    'foot': (4, 'ADGlib.ADGlib_model.footT',
             '({2} <> {3} /\\ collinear {0} {2} {3} /\\ ({0} = {1} \\/ perpendicular {0} {1} {2} {3}))'),
    'concyclic': (4, 'Definitions.concyclic', 'concyclic {0} {1} {2} {3}'),
    'circumcenter': (4, 'circumcenter', 'circumcenter {0} {1} {2} {3}'),
    'between_4': (4, '(fun X Y Z U => between X Y Z /\\ between Y Z U)',
                  '(between {0} {1} {2} /\\ between {1} {2} {3})'),
    'quadrilateral': (4, 'ADGlib.ADGlib_model.quadrilateralT',
                      '(~ collinear {0} {1} {2} /\\ ~ collinear {1} {2} {3} /\\ '
                      '~ collinear {2} {3} {0} /\\ ~ collinear {3} {0} {1})'),
    'parallelogram': (4, 'ADGlib.ADGlib_model.parallelogramT',
                      '(parallel {0} {1} {2} {3} /\\ parallel {0} {3} {1} {2} /\\ ~ collinear {0} {1} {2})'),
    'rectangle': (4, 'ADGlib.ADGlib_model.rectangleT',
                  '((parallel {0} {1} {2} {3} /\\ parallel {0} {3} {1} {2} /\\ ~ collinear {0} {1} {2}) /\\ '
                  'perpendicular {0} {1} {1} {2})'),
    'square': (4, 'ADGlib.ADGlib_model.squareT',
               '(((parallel {0} {1} {2} {3} /\\ parallel {0} {3} {1} {2} /\\ ~ collinear {0} {1} {2}) /\\ '
               'perpendicular {0} {1} {1} {2}) /\\ congruent {0} {1} {1} {2})'),
    'oppositeSides': (4, 'oppositeSides', 'oppositeSides {0} {1} {2} {3}'),
    'sameSide': (4, 'sameSide', 'sameSide {0} {1} {2} {3}'),
    'not_opposite_sides': (4, '(fun A B C D => ~ oppositeSides A B C D)',
                           '~ oppositeSides {0} {1} {2} {3}'),
    'similarTrianglesDirectly': (6, 'similarTrianglesDirect',
        '(similarTriangles {0} {1} {2} {3} {4} {5} /\\ eqo {0} {1} {2} {3} {4} {5})'),
    'similarTrianglesOppositely': (6, 'similarTrianglesReverse',
        '(similarTriangles {0} {1} {2} {3} {4} {5} /\\ eqo {0} {1} {2} {3} {5} {4})'),
    'congruentTrianglesDirectly': (6, 'congruentTrianglesDirect',
        '(congruentTriangles {0} {1} {2} {3} {4} {5} /\\ eqo {0} {1} {2} {3} {4} {5})'),
    'congruentTrianglesOppositely': (6, 'congruentTrianglesReverse',
        '(congruentTriangles {0} {1} {2} {3} {4} {5} /\\ eqo {0} {1} {2} {3} {5} {4})'),
    'similarTriangles': (6, '(fun A B C P Q R => similarTriangles A B C P Q R /\\ ~ collinear A B C)',
        '(similarTriangles {0} {1} {2} {3} {4} {5} /\\ ~ collinear {0} {1} {2})'),
    'sameOrientation': (6, 'GeoCoq.Main.Annexes.line_angles_ratios.sameOrientation', 'eqo {0} {1} {2} {3} {4} {5}'),
    'sameBetweenness': (6, '(fun A B C D E F => between A B C <-> between D E F)',
                         '(between {0} {1} {2} <-> between {3} {4} {5})'),
    'sameAngleType': (6, 'sameRelativePosition',
        '((acute {1} {0} {2} <-> acute {4} {3} {5}) /\\ (obtuse {1} {0} {2} <-> obtuse {4} {3} {5}))'),
    'congruentTriangles': (6, 'congruentTriangles', 'congruentTriangles {0} {1} {2} {3} {4} {5}'),
}

def _fun(t, name, n):
    if t[0] == 'F' and t[1] == name and len(t[2]) == n and all(a[0] == 'V' for a in t[2]):
        return [a[1] for a in t[2]]
    return None

def _ratio(t):
    if t[0] == 'F' and t[1] == 'ratio' and len(t[2]) == 2:
        a, b = _fun(t[2][0], 'length', 2), _fun(t[2][1], 'length', 2)
        if a and b:
            return a + b
    return None

def _deg(t):
    m = re.fullmatch(r'deg_(\d+)', t[1]) if t[0] == 'F' and not t[2] else None
    return int(m.group(1)) if m and int(m.group(1)) <= 361 else None

def _rconst(t, letter='r'):
    m = re.fullmatch(letter + r'_(\d+)_(\d+)', t[1]) if t[0] == 'F' and not t[2] else None
    if m and 1 <= int(m.group(1)) <= 101 and 1 <= int(m.group(2)) <= 101:
        return int(m.group(1)), int(m.group(2))
    return None

SIG_RATIOS = ('r_1_1', 'r_1_2', 'r_2_1', 'r_1_4', 'r_4_1')

def _rval(p):
    """The proof that the constant p[6] is (num p / num q, 0) in the model."""
    if p[6] in SIG_RATIOS:
        return '%s%s' % (RM, p[6].replace('r_', 'rval_'))
    return '(%srval_refl %s %s)' % (RM, p[4], p[5])

def nd_pairs(kind, p):
    """The segments that the transport of an atom needs non-degenerate."""
    if kind in ('angle', 'ratio'):
        return [(p[2 * k], p[2 * k + 1]) for k in range(4)]
    if kind in ('deg', 'rconst'):
        return [(p[0], p[1]), (p[2], p[3])]
    if kind in ('srone', 'srtwo'):
        return [(p[2], p[3])]
    if kind == 'sreq':
        return [(p[0], p[1]), (p[2], p[3]), (p[4], p[5]), (p[6], p[7])]
    if kind == 'harm':
        return [(p[0], p[2]), (p[2], p[1]), (p[0], p[3]), (p[3], p[1])]
    if kind in ('sr3', 'sr3neg', 'sr4', 'sr4neg'):
        n = len(p) // 3
        return [x for k in range(n) for x in ((p[3 * k], p[3 * k + 1]), (p[3 * k + 1], p[3 * k + 2]))]
    if kind == 'ratio2':
        return [(p[0], p[2])]
    if kind == 'angsum':
        return [(p[2 * k], p[2 * k + 1]) for k in range(6)]
    return []

def tarski_atom(a):
    """(kind, points, display) for an atom of the conjecture, or None."""
    if a[0] == 'P' and a[1] == 'harmonic' and len(a[2]) == 4 and all(x[0] == 'V' for x in a[2]):
        # only as a conclusion: what its elimination axioms give, A, B, C, D collinear and AC/CB = AD/DB
        p = [x[1] for x in a[2]]
        return ('harm', p, '(collinear {0} {1} {2} /\\ collinear {0} {1} {3} /\\ '
                'equalRatios {0} {2} {2} {1} {0} {3} {3} {1})'.format(*p))
    if a[0] == 'P':
        if a[1] == 'not_equal' and len(a[2]) == 2 and all(x[0] == 'V' for x in a[2]):
            p = [x[1] for x in a[2]]
            return ('neq', p, '%s <> %s' % tuple(p))
        if a[1] in TARSKI_PRED and all(x[0] == 'V' for x in a[2]):
            n, _r, disp = TARSKI_PRED[a[1]]
            if len(a[2]) != n:
                return None
            p = [x[1] for x in a[2]]
            return ('pred', p, disp.format(*p))
        return None
    l, r = a[1], a[2]
    if l[0] == 'V' and r[0] == 'V':
        return ('eqP', [l[1], r[1]], '%s = %s' % (l[1], r[1]))
    x, y = _fun(l, 'fullAngle', 4), _fun(r, 'fullAngle', 4)
    if x and y:
        return ('angle', x + y, 'equalLineAngles ' + ' '.join(x + y))
    for u, v in ((l, r), (r, l)):
        x = _fun(u, 'fullAngle', 4)
        if x and v[0] == 'F' and v[1] == 'plus' and len(v[2]) == 2:
            y, z = _fun(v[2][0], 'fullAngle', 4), _fun(v[2][1], 'fullAngle', 4)
            if y and z:
                # only as a conclusion: d(y12, y34) + d(z12, z34) = d(y12, m) for m with d(y34, m) = d(z12, z34)
                return ('angsum', x + y + z,
                        '(forall @X@ @Y@, @X@ <> @Y@ -> equalLineAngles %s %s @X@ @Y@ %s %s %s %s -> '
                        'equalLineAngles %s %s %s %s %s %s @X@ @Y@)' % (
                            tuple(y[2:4]) + tuple(z) + tuple(x) + tuple(y[0:2])))
    for u, v in ((l, r), (r, l)):
        x, k = _fun(u, 'fullAngle', 4), _deg(v)
        if x and k is not None:
            return ('deg', x + [str(k)],
                    'lineAngleDegrees %d %s' % (k, ' '.join(x)))
    x, y = _ratio(l), _ratio(r)
    if x and y:
        return ('ratio', x + y, 'equalRatios ' + ' '.join(x + y))
    x, y = _fun(l, 'signedRatio', 4), _fun(r, 'signedRatio', 4)
    if x and y and x[0] == x[2] and y[0] == y[2]:
        return ('sreq', x + y,
                'equalRatios %s %s %s %s %s %s %s %s /\\ '
                '(betweenNonStrict %s %s %s <-> betweenNonStrict %s %s %s)' % (
                    tuple(x + y) + (x[1], x[0], x[3], y[1], y[0], y[3])))
    for u, v in ((l, r), (r, l)):
        x = _fun(u, 'signedRatio', 4)
        if x and v[0] == 'F' and not v[2] and v[1] in ('one', 'r_2_1'):
            if v[1] == 'one':
                return ('srone', x, 'EqV %s' % ' '.join(x))
            return ('srtwo', x, '(exists @Q@, EqV %s @Q@ %s %s /\\ midpoint @Q@ %s %s)' % (
                x[0], x[2], x[3], x[0], x[1]))
    for u, v in ((l, r), (r, l)):
        x, pq = _fun(u, 'length', 2), _rconst(v, 'l')
        if x and pq and pq[1] == 1:
            return ('lconst', x + [str(pq[0])],
                    'congruent %s (rl 0) (rl %d)' % (' '.join(x), pq[0]))
    for u, v in ((l, r), (r, l)):
        # only as a conclusion: a product of 3 or 4 signed ratios equal to 1 or -1 (Ceva, Menelaus)
        fs, t = [], u
        while t[0] == 'F' and t[1] == 'times' and len(t[2]) == 2:
            fs.insert(0, t[2][1])
            t = t[2][0]
        fs = [_fun(x, 'signedRatio', 4) for x in [t] + fs]
        neg = v == ('F', 'negate', (('F', 'one', ()),))
        if len(fs) in (3, 4) and all(f and f[1] == f[2] for f in fs) and (neg or v == ('F', 'one', ())):
            pts = [x for f in fs for x in (f[0], f[1], f[3])]
            a = pts[0::3]; b = pts[1::3]; c = pts[2::3]
            sign = 'between %s %s %s' % (a[0], b[0], c[0])
            for k in range(1, len(fs)):
                sign = '(%s <-> between %s %s %s)' % (sign, a[k], b[k], c[k])
            if len(fs) == 3:
                ex = ('exists @X@ @Y@, equalRatios @X@ @Y@ %s %s %s %s %s %s /\\ '
                      'equalRatios %s %s %s %s @X@ @Y@ %s %s' % (
                          b[2], c[2], b[1], c[1], a[1], b[1], a[0], b[0], b[0], c[0], a[2], b[2]))
            else:
                ex = ('exists @X@ @Y@ @Z@ @W@, equalRatios @X@ @Y@ %s %s %s %s %s %s /\\ '
                      'equalRatios @Z@ @W@ %s %s @X@ @Y@ %s %s /\\ equalRatios %s %s %s %s @Z@ @W@ %s %s' % (
                          b[2], c[2], b[1], c[1], a[1], b[1], b[3], c[3], a[2], b[2],
                          a[0], b[0], b[0], c[0], a[3], b[3]))
            return ('sr%d%s' % (len(fs), 'neg' if neg else ''), pts,
                    '((%s) /\\ %s%s)' % (ex, '~ ' if neg else '', sign))
    for u, v in ((l, r), (r, l)):
        if (u[0] == 'F' and u[1] == 'times' and len(u[2]) == 2 and u[2][0] == u[2][1]
                and v[0] == 'F' and v[1] == 'r_2_1' and not v[2]):
            x = _ratio(u[2][0])
            if x and x[0] == x[2]:
                # only as a conclusion: (AB/AO)^2 = 2, AB is the diagonal of the square of side AO
                return ('ratio2', [x[0], x[1], x[3]],
                        '(forall @X@, rightAngle @X@ %s %s -> congruent %s @X@ %s %s -> congruent %s %s %s @X@)' % (
                            x[0], x[3], x[0], x[0], x[3], x[0], x[1], x[3]))
    for u, v in ((l, r), (r, l)):
        x, pq = _ratio(u), _rconst(v)
        if x and pq:
            return ('rconst', x + [str(pq[0]), str(pq[1]), v[1]],
                    'equalRatios %s (rl 0) (rl %d) (rl 0) (rl %d)' % (' '.join(x), pq[0], pq[1]))
    x, y = _fun(l, 'length', 2), _fun(r, 'length', 2)
    if x and y:
        return ('length', x + y, 'congruent ' + ' '.join(x + y))
    return None

BR = 'ADGlib.ADGlib_bridges.'
RM = 'ADGlib.ADGlib_rulers_model.'
SM = 'ADGlib.ADGlib_signed_model.'
CM = 'ADGlib.ADGlib_concl_anglesum.'
MD = 'ADGlib.ADGlib_model.'
GRID = 's0 u1 u2 og'

def tarski_iff(kind, a, p, nd):
    """The equivalence between the atom of the model on the points pt X and
    the atom of GeoCoq on X; nd: the proofs of the distinctness hypotheses."""
    ps = ' '.join(p)
    if kind == 'neq':
        return '%spt_neq_iff %s %s' % (BR, GRID, ps)
    if kind == 'eqP':
        return '%spt_eq_iff %s %s' % (BR, GRID, ps)
    if kind == 'pred':
        n, r, _d = TARSKI_PRED[a[1]]
        return '%slift%d_pt %s %s %s' % (MD, n, GRID, r, ps)
    if kind == 'length':
        return '%slength_congruent %s %s' % (BR, GRID, ps)
    lemma = 'fal_equalLineAngles' if kind == 'angle' else 'ratio_equalRatios'
    return '%s%s %s %s %s' % (BR, lemma, GRID, ps, ' '.join(nd))

def tarski_theorem(thm, cvars, chyps, cgoals, env, skip=()):
    """The theorem stated over the points of a Tarski plane with the
    predicates of GeoCoq, and its proof from the lemma [Model.<thm>_model];
    None if the conjecture has an atom without such a statement.
    skip: the indices of the hypotheses that are not in the theorem over the
    classes (a predicate outside ADGlib): stated, not given to the lemma."""
    if any(env.get(v) != 'P' for v in cvars):
        return None
    hs = [tarski_atom(h[1]) for h in chyps]
    gs = [tarski_atom(g[1]) for g in cgoals]
    if any(x is None for x in hs + gs) or any(x[0] in ('harm', 'angsum', 'ratio2', 'sr3', 'sr3neg', 'sr4', 'sr4neg') for x in hs):
        return None
    dist = {}            # (X, Y) -> a proof of X <> Y

    def add(x, y, prf):
        if x != y:
            dist.setdefault((x, y), prf)
            dist.setdefault((y, x), '(not_eq_sym %s)' % prf)

    for i, (kind, p, _d) in enumerate(hs):
        h = 'Hyp%d' % i
        a = chyps[i][1]
        if kind == 'neq':
            add(p[0], p[1], h)
        elif kind == 'pred' and a[1] in ('not_collinear', 'triangleNdg'):
            d = '(not_col_distincts %s %s %s %s)' % (p[0], p[1], p[2], h)
            add(p[0], p[1], '(proj1 (proj2 %s))' % d)
            add(p[1], p[2], '(proj1 (proj2 (proj2 %s)))' % d)
            add(p[0], p[2], '(proj2 (proj2 (proj2 %s)))' % d)
        elif kind == 'rconst':
            add(p[2], p[3], '(proj1 %s)' % h)
        elif kind == 'deg':
            add(p[0], p[1], '(proj1 %s)' % h)
            add(p[2], p[3], '(proj1 (proj2 %s))' % h)
        elif kind == 'angle':
            for k in range(4):
                add(p[2 * k], p[2 * k + 1], '(proj1 %s)' % ('(proj2 ' * k + h + ')' * k))
        elif kind == 'ratio':
            add(p[2], p[3], '(proj1 %s)' % h)
            add(p[6], p[7], '(proj1 (proj2 %s))' % h)
    lines, intros, args, extra = [], [], [], 0
    for i, (kind, p, disp) in enumerate(hs):
        h = 'Hyp%d' % i
        nd = []
        if nd_pairs(kind, p):
            for x, y in nd_pairs(kind, p):
                if (x, y) not in dist:
                    nm = 'nd%d' % extra
                    extra += 1
                    lines.append('%s <> %s' % (x, y))
                    intros.append(nm)
                    add(x, y, nm)
                nd.append(dist[(x, y)])
        lines.append(disp)
        intros.append(h)
        if i in skip:
            continue
        if kind == 'sreq':
            args.append('(proj2 (%ssreq_iff %s %s %s %s %s %s ltac:(Col) ltac:(Col) %s) %s)' % (
                SM, GRID, p[0], p[1], p[3], p[5], p[7], ' '.join(nd), h))
        elif kind in ('srone', 'srtwo'):
            args.append('(proj2 (%s%s_iff %s %s %s) %s)' % (SM, kind, GRID, ' '.join(p), nd[0], h))
        elif kind == 'lconst':
            args.append('(%slconst_hyp %s rl %s _ %s hrl hunit eq_refl (%srval_refl %s 1) %s)' % (
                RM, GRID, p[2], ' '.join(p[:2]), RM, p[2], h))
        elif kind == 'rconst':
            args.append('(%srconst_hyp %s rl %s %s _ %s hrl eq_refl %s %s %s)' % (
                RM, GRID, p[4], p[5], ' '.join(p[:4]), _rval(p), ' '.join(nd), h))
        elif kind == 'deg':
            args.append('(proj2 (proj2 %s))' % h)
        else:
            args.append('(proj2 (%s) %s)' % (tarski_iff(kind, chyps[i][1], p, nd), h))
    deg_hyps = [(i, int(p[4]), p[:4]) for i, (kind, p, _d) in enumerate(hs) if kind == 'deg']
    deg_concls = [(j, int(p[4])) for j, (kind, p, _d) in enumerate(gs) if kind == 'deg']
    deg = bool(deg_hyps or deg_concls)
    if deg:
        unit_deg, unit_src = degree_unit([x[:2] for x in deg_hyps], deg_concls)
    concl, conv = [], []
    for j, (kind, p, disp) in enumerate(gs):
        m = 'hm' if len(gs) == 1 else 'hm%d' % j
        nd, guards = [], []
        if nd_pairs(kind, p):
            for k, (x, y) in enumerate(nd_pairs(kind, p)):
                if (x, y) in dist:
                    nd.append(dist[(x, y)])
                else:
                    g = 'g%d_%d' % (j, k)
                    guards.append((g, '%s <> %s' % (x, y)))
                    nd.append(g)
        if kind == 'sreq':
            c = '(proj1 (%ssreq_iff %s %s %s %s %s %s ltac:(Col) ltac:(Col) %s) %s)' % (
                SM, GRID, p[0], p[1], p[3], p[5], p[7], ' '.join(nd), m)
        elif kind in ('srone', 'srtwo'):
            c = '(proj1 (%s%s_iff %s %s %s) %s)' % (SM, kind, GRID, ' '.join(p), nd[0], m)
        elif kind == 'lconst':
            c = '(%slconst_concl %s rl %s _ %s hrl hunit eq_refl (%srval_refl %s 1) %s)' % (
                RM, GRID, p[2], ' '.join(p[:2]), RM, p[2], m)
        elif kind == 'rconst':
            c = '(%srconst_concl %s rl %s %s _ %s hrl eq_refl %s %s %s)' % (
                RM, GRID, p[4], p[5], ' '.join(p[:4]), _rval(p), ' '.join(nd), m)
        elif kind == 'deg':
            c = '(proj2 (hk %d%%nat eq_refl %s) (conj %s (conj %s %s)))' % (
                int(p[4]) // unit_deg, ' '.join(p[:4]), nd[0], nd[1], m)
        elif kind in ('sr3', 'sr3neg', 'sr4', 'sr4neg'):
            c = '(ADGlib.ADGlib_concl_sr3.%s_%s_concl %s %s %s %s %s)' % (
                kind[:3], 'neg' if kind.endswith('neg') else 'one', GRID, ' '.join(p),
                ' '.join('ltac:(Col)' for _ in range(len(p) // 3)), ' '.join(nd), m)
        elif kind == 'ratio2':
            c = '(ADGlib.ADGlib_concl_ratio2.ratio_sq2_concl %s %s %s %s)' % (GRID, ' '.join(p), ' '.join(nd), m)
        elif kind == 'angsum':
            c = '(%sfal_plus_concl %s %s %s %s)' % (CM, GRID, ' '.join(p), ' '.join(nd), m)
        elif kind == 'harm':
            c = ('(conj (proj1 (%slift3_pt %s collinear %s %s %s) (harm_elim_2 _ _ _ _ %s)) '
                 '(conj (proj1 (%slift3_pt %s collinear %s %s %s) (harm_elim_3 _ _ _ _ %s)) '
                 '(proj1 (%sratio_equalRatios %s %s %s %s %s %s %s %s %s %s) (harm_elim_1 _ _ _ _ %s))))' % (
                     MD, GRID, p[0], p[1], p[2], m, MD, GRID, p[0], p[1], p[3], m,
                     BR, GRID, p[0], p[2], p[2], p[1], p[0], p[3], p[3], p[1], ' '.join(nd), m))
        else:
            c = '(proj1 (%s) %s)' % (tarski_iff(kind, cgoals[j][1], p, nd), m)
        if guards:
            c = '(fun %s => %s)' % (' '.join(g for g, _ in guards), c)
            disp = '(' + ' -> '.join([s for _, s in guards] + [disp]) + ')'
        concl.append(disp)
        conv.append(c)
    fresh = next(n for n in ['P', 'Q', 'X', 'Y', 'Z', 'V', 'W'] + ['P%d' % i for i in range(99)]
                 if n not in cvars)
    lines = [l.replace('@Q@', fresh) for l in lines]
    concl = [c.replace('@Q@', fresh) for c in concl]
    fx, fy = [n for n in ['X', 'Y', 'Z', 'V', 'W'] + ['X%d' % i for i in range(99)] if n not in cvars][:2]
    fz, fw = [n for n in ['Z', 'W', 'V', 'U'] + ['Z%d' % i for i in range(99)] if n not in cvars + [fx, fy]][:2]
    concl = [c.replace('@X@', fx).replace('@Y@', fy).replace('@Z@', fz).replace('@W@', fw) for c in concl]
    unit = any(k == 'lconst' for k, _p, _d in hs + gs)
    rul = unit or any(k == 'rconst' for k, _p, _d in hs + gs)
    stmt = ''
    if rul:
        stmt += '  forall (rl : nat -> Tpoint),\n  ruler rl ->\n'
    if unit:
        stmt += '  congruent (rl 0) (rl 1) PA PB ->\n'
    stmt += '  forall (%s : Tpoint),\n' % ' '.join(cvars)
    stmt += ''.join('  %s ->\n' % l for l in lines)
    stmt += '  ' + (concl[0] if len(concl) == 1 else ' /\\ '.join(
        '(%s)' % c if ' ' in c else c for c in concl))
    # hm0, hm1, ... are also the parts of a conjunctive conclusion
    hmodel = 'hm0' if len(gs) == 1 else 'hmodel'
    proof = ['intros %s.' % ' '.join((['rl', 'hrl'] if rul else []) +
                                     (['hunit'] if unit else []) + cvars + intros),
             '(* A grid, and the model of ADGlib built from its coordinates. *)',
             'destruct exists_grid_spec as [s0 [u1 [u2 og]]].',
             'pose (pt := %spt %s).' % (MD, GRID),
             ] + (degree_steps(unit_deg, unit_src, deg_hyps) if deg else [
             'pose (u := (OneF, OneF)).',
             'pose proof (deg45_right) as Hu.']) + [
             'pose (adg_m := ADGlib_model %s).' % GRID,
             'pose (adg_e := ADGlib_equality_GeoCoq %s).' % GRID,
             ('pose (adg_s := %sADGU %s (%sunit_index %d) u).' % (UM, GRID, UM, unit_deg)) if deg else
             'pose (adg_s := ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGC %s u).' % GRID,
             'destruct (ADGlib_core_from_GeoCoq %s) as [adg_n [adg_np [adg_n2 [adg_n2p [adg_u [adg_up adg_u2]]]]]].' % GRID,
             ('destruct (%sADGlib_constants_unit %s (%sunit_index %d) u %d eq_refl Hu) as [adg_c adg_c2].' % (
                 UM, GRID, UM, unit_deg, 90 // unit_deg)) if deg else
             'destruct (ADGlib_constants_from_GeoCoq %s u Hu) as [adg_c adg_c2].' % GRID,
             '(* The theorem in the model (proved below) gives the theorem\n'
             '   in the plane: the hypotheses and the conclusion are transported\n'
             '   between the points and their coordinates. *)',
             'cut (@MODEL@).',
             '{ intro %s.' % hmodel,
             '  pose proof (%s %s\n    %s) as hm.' % (hmodel,
                 ' '.join('(pt %s)' % v for v in cvars), '\n    '.join(args))]
    if len(gs) == 1:
        proof.append('  exact %s. }' % conv[0])
    else:
        pat = 'hm%d' % (len(gs) - 1)
        for j in range(len(gs) - 2, -1, -1):
            pat = '[hm%d %s]' % (j, pat)
        proof.append('  destruct hm as %s.' % pat)
        term = conv[-1]
        for c in reversed(conv[:-1]):
            term = '(conj %s %s)' % (c, term)
        proof.append('  exact %s. }' % term)
    proof.append('clear %s.' % ' '.join(intros + cvars))
    return stmt, proof, (deg, rul)
