#!/usr/bin/env python3
"""Larus/geo proofs of TPTP-ADGlib, translated into Rocq from Tarski's axioms.

Usage (from any directory):
  python3 adglib/larus_geo/run.py [all|build|prove|translate|check|report]
          [--jobs N] [--time T] [--only NAME,...]

Paths (environment variables, with defaults for this machine):
  TARSKI2IMO   the Tarski2IMO repository (default ~/Repository/Tarski2IMO):
               $TARSKI2IMO/TPTP-ADGlib/{Axioms,Theorems}
  LARUS        a Larus executable for this machine (default ~/Repository/Larus/larus;
               the step build runs make in its folder)
  ROCQ         the Rocq compiler command (default: rocq compile)
  GEOCOQ       the folder of the compiled theories of GeoCoq (default: the
               installed package coq-geocoq-main)

The prover is Larus/geo (`larus -egeo -vcoqplain`, Larus master since
2026-12-17), the forward-chaining engine of Larus (the former GeoClProver).
It writes the proof as a Rocq file without libraries, every step a proof
term (PROOF<name>pGEOplain.v, copied to work/proofs/proof_<name>.v), the
format that larus2rocq.py reads.

Steps:
  build      compile Larus (make in the folder of $LARUS)
  prove      run Larus/geo on every conjecture of Theorems (and its
             subfolders), in work/larus/<name>: work/proofs/proof_<name>.v
  translate  larus2rocq.py: theorems_larus_geo/G_<name>.v (over the type
             classes of ADGlib) and T_<name>.v (from Tarski's axioms)
  check      compile the G_ and T_ files with Rocq (the classes of ADGlib and
             their instances, adglib/build.sh, must be compiled first)
  report     results.tsv and REPORT.md
"""

import argparse, shutil
import concurrent.futures as cf
import glob
import os
import re
import statistics
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ADGLIB = os.path.dirname(HERE)
ROOT = os.path.dirname(ADGLIB)
T2 = os.environ.get('TARSKI2IMO', os.path.expanduser('~/Repository/Tarski2IMO'))
AXDIR = os.path.join(T2, 'TPTP-ADGlib', 'Axioms')
THDIR = os.path.join(T2, 'TPTP-ADGlib', 'Theorems')
WORK = os.path.join(HERE, 'work')
LARUS = os.environ.get('LARUS', os.path.expanduser('~/Repository/Larus/larus'))
OUT = os.path.join(ADGLIB, 'theorems_larus_geo')
ROCQ = os.environ.get('ROCQ', 'rocq compile').split()
GEOCOQ = os.environ.get('GEOCOQ')
FLAGS = (['-Q', GEOCOQ, 'GeoCoq'] if GEOCOQ else []) + ['-R', 'adglib', 'ADGlib']


def problems(only=None):
    ps = sorted(glob.glob(os.path.join(THDIR, '*.p')) + glob.glob(os.path.join(THDIR, '*', '*.p')))
    names = [(os.path.splitext(os.path.basename(p))[0], p) for p in ps]
    if only:
        names = [x for x in names if x[0] in only]
    return names


def ident(name):
    n = re.sub(r'[^A-Za-z0-9_]', '_', name)
    return n if n[0].isalpha() else 'thm_' + n


def read_tsv(path):
    if not os.path.exists(path):
        return {}
    rows = {}
    lines = open(path).read().split('\n')
    head = lines[0].split('\t')
    for l in lines[1:]:
        if l:
            f = l.split('\t')
            rows[f[0]] = dict(zip(head, f))
    return rows


def write_tsv(path, rows, cols):
    with open(path, 'w') as f:
        f.write('\t'.join(cols) + '\n')
        for k in sorted(rows):
            f.write('\t'.join(str(rows[k].get(c, '')) for c in cols) + '\n')


# ---------------------------------------------------------------------------

def build(args):
    """Compile Larus (make) in its checkout (the folder of $LARUS)."""
    src = os.path.dirname(LARUS)
    subprocess.run(['make', '-j%d' % (os.cpu_count() or 2)], cwd=src, check=True, stdout=subprocess.DEVNULL)
    rev = subprocess.run(['git', '-C', src, 'rev-parse', '--short', 'HEAD'],
                         capture_output=True, text=True).stdout.strip()
    print('Larus (%s) -> %s' % (rev, LARUS))


# Larus/geo: the engine geo of Larus, with its own fallback (SInE axiom selection after ResourceOut or
# GaveUp with all the axioms); the proof is written by Larus's Rocq export without libraries
# (-vcoqplain), every step a proof term (the equality steps by the lemmas EqSym, EqTrans, <f>EqSub<i>).
PORTFOLIO = [['-egeo', '-vcoqplain']]

# Hints: lemmas of the axiom file that the conjectures do not include (ADGlib_unused.ax),
# added to the problem when the portfolio fails.
# They are proved in the model, so the T_ file is still a proof from Tarski's axioms.
# None at present: sr_complement, which gclc_thm_0303_Example103 needed, was moved into ADGlib.ax
# on 2026-12-14.
HINTS = {}
HINT_FILES = ['ADGlib_unused.ax']


def hinted_problem(name, path):
    """The problem with the hint lemmas of HINTS[name] added as axioms."""
    text = ''.join(open(os.path.join(AXDIR, f)).read() for f in HINT_FILES)
    hints = []
    for h in HINTS[name]:
        m = re.search(r'^fof\(%s,axiom,.*?\)\s*\)\.\s*$' % h, text, re.M | re.S)
        if not m:
            raise SystemExit('hint not found: ' + h)
        hints.append(m.group(0))
    d = os.path.join(WORK, 'hinted')
    os.makedirs(d, exist_ok=True)
    out = os.path.join(d, os.path.basename(path))
    open(out, 'w').write('%% %s with the hints %s (run.py, HINTS)\n\n%s\n\n%s' % (
        name, ', '.join(HINTS[name]), '\n\n'.join(hints), open(path).read()))
    return out


def prove_one(name, path, tlimit):
    """Larus/geo on one conjecture, in work/larus/<name>; its Rocq file (proofs/PROOF<name>pGEOplain.v)
    is copied to work/proofs/proof_<name>.v (and its LaTeX proof to work/proofs/<name>.tex)."""
    pdir = os.path.join(WORK, 'proofs')
    base = re.sub(r'[^A-Za-z0-9_]', '_', name)
    logs = []
    total = 0.0
    runs = [(path, opts, '') for opts in PORTFOLIO]
    if name in HINTS:
        runs += [(hinted_problem(name, path), opts, 'hints: %s' % ' '.join(HINTS[name])) for opts in PORTFOLIO]
    status, dt, steps, opts, hint = 'Error', 0.0, '', [], ''
    for prob, opts, hint in runs:
        g = proof_file(name)
        if os.path.exists(g):
            os.remove(g)
        w = os.path.join(WORK, 'larus', base)
        shutil.rmtree(w, ignore_errors=True)
        os.makedirs(w)
        t0 = time.time()
        try:
            r = subprocess.run([LARUS, '-l%d' % tlimit] + opts + [os.path.abspath(prob)], cwd=w,
                               env=dict(os.environ, TPTP=T2), capture_output=True, text=True,
                               errors='replace', timeout=tlimit + 300)
            out = r.stdout + r.stderr
        except subprocess.TimeoutExpired:
            out = 'Timeout (killed)'
        dt = time.time() - t0
        for f in glob.glob(os.path.join(w, 'proofs', 'PROOF*GEOplain.v'))[:1]:
            shutil.copy(f, g)
        for f in glob.glob(os.path.join(w, 'proofs', 'PROOF*GEO0.tex'))[:1]:
            shutil.copy(f, os.path.join(pdir, base + '.tex'))
        total += dt
        m = re.findall(r'SZS status (\w+)', out)
        status = m[-1] if m else ('Timeout' if 'Timeout' in out else 'Error')
        steps = ''
        if status == 'Theorem':
            if os.path.exists(g):
                steps = str(len(re.findall(r'^(?:assert|destruct) ', open(g).read(), re.M)))
            else:
                status = 'NoProofFile'
        logs.append('%% options: %s %s\n%s' % (' '.join(opts) or '(default)', hint, out))
        if status == 'Theorem':
            break
    open(os.path.join(WORK, 'logs', name + '.log'), 'w').write('\n'.join(logs))
    return name, {'prover_status': status, 'prover_time': '%.1f' % dt,
                  'prover_steps': steps, 'prover_total_time': '%.1f' % total,
                  'prover_opts': ' '.join(opts + ([hint] if hint else []))}


def prove(args):
    os.makedirs(os.path.join(WORK, 'proofs'), exist_ok=True)
    os.makedirs(os.path.join(WORK, 'logs'), exist_ok=True)
    path = os.path.join(HERE, 'results.tsv')
    rows = read_tsv(path)
    todo = problems(args.only)
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(prove_one, n, p, args.time) for n, p in todo]
        for k, f in enumerate(cf.as_completed(futs)):
            n, res = f.result()
            rows.setdefault(n, {'name': n}).update(res)
            print('[%d/%d] %s %s %ss' % (k + 1, len(todo), n, res['prover_status'], res['prover_time']),
                  flush=True)
    write_tsv(path, rows, COLS)


def proof_file(name):
    return os.path.join(WORK, 'proofs', 'proof_%s.v' % re.sub(r'[^A-Za-z0-9_]', '_', name))


def translate(args):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(HERE, 'results.tsv')
    rows = read_tsv(path)
    for n, p in problems(args.only):
        row = rows.setdefault(n, {'name': n})
        g = proof_file(n)
        if not os.path.exists(g) or row.get('prover_status') != 'Theorem':
            row['translate'] = ''
            continue
        r = subprocess.run([sys.executable, os.path.join(HERE, 'larus2rocq.py'), p, AXDIR, g, OUT],
                           capture_output=True, text=True)
        line = (r.stdout.strip().split('\n') or [''])[-1]
        row['translate'] = 'OK' if line.startswith('OK') else 'FAIL: ' + (line + r.stderr)[:120].replace('\t', ' ').replace('\n', ' ')
        m = re.search(r'tarski=(\d)', line)
        row['tarski_statement'] = m.group(1) if m else ''
        u = re.search(r'unproved=(\d+)', line)
        row['uses_unproved'] = u.group(1) if u else ''
        print(n, row['translate'])
    write_tsv(path, rows, COLS)


def compile_one(vfile):
    t0 = time.time()
    r = subprocess.run(ROCQ + FLAGS + [os.path.relpath(vfile, ROOT)], cwd=ROOT,
                       capture_output=True, text=True)
    dt = time.time() - t0
    err = '\n'.join(l for l in (r.stdout + r.stderr).split('\n') if l and not l.startswith('Warning')
                    and not l.startswith('['))
    return r.returncode == 0, dt, err


def check(args):
    path = os.path.join(HERE, 'results.tsv')
    rows = read_tsv(path)
    todo = [n for n, _ in problems(args.only) if rows.get(n, {}).get('translate') == 'OK']
    os.makedirs(os.path.join(WORK, 'rocq_logs'), exist_ok=True)

    def both(n):
        b = ident(n)
        res = {}
        for kind in ('G', 'T'):
            vf = os.path.join(OUT, '%s_%s.v' % (kind, b))
            if not os.path.exists(vf):
                res['rocq_' + kind] = 'NONE'
                res['rocq_%s_time' % kind] = ''
                continue
            log = os.path.join(WORK, 'rocq_logs', '%s_%s.log' % (kind, b))
            if os.path.exists(log):
                os.remove(log)
            ok, dt, err = compile_one(vf)
            res['rocq_' + kind] = 'OK' if ok else 'FAIL'
            res['rocq_%s_time' % kind] = '%.1f' % dt
            if not ok:
                open(os.path.join(WORK, 'rocq_logs', '%s_%s.log' % (kind, b)), 'w').write(err)
                if kind == 'G':
                    res['rocq_T'] = 'SKIP'
                    break
        return n, res
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        futs = [ex.submit(both, n) for n in todo]
        for k, f in enumerate(cf.as_completed(futs)):
            n, res = f.result()
            rows[n].update(res)
            print('[%d/%d] %s G=%s T=%s' % (k + 1, len(todo), n, res.get('rocq_G'), res.get('rocq_T')),
                  flush=True)
    write_tsv(path, rows, COLS)


COLS = ['name', 'prover_status', 'prover_time', 'prover_total_time', 'prover_steps', 'prover_opts',
        'translate', 'tarski_statement',
        'uses_unproved', 'rocq_G', 'rocq_G_time', 'rocq_T', 'rocq_T_time']


def report(args):
    rows = read_tsv(os.path.join(HERE, 'results.tsv'))
    allp = problems()
    n = len(allp)
    bylarus = [r for r in rows.values() if r.get('prover_status') == 'Theorem']
    tr = [r for r in bylarus if r.get('translate') == 'OK']
    g = [r for r in tr if r.get('rocq_G') == 'OK']
    t = [r for r in tr if r.get('rocq_T') == 'OK']
    ts = [r for r in t if r.get('tarski_statement') == '1']
    steps = [int(r['prover_steps']) for r in bylarus if r.get('prover_steps')]

    def st(xs):
        if not xs:
            return '-'
        return 'median %g, mean %.1f, min %g, max %g' % (statistics.median(xs), statistics.mean(xs),
                                                         min(xs), max(xs))
    other = {}
    for r in rows.values():
        s = r.get('prover_status')
        if s and s != 'Theorem':
            other[s] = other.get(s, 0) + 1
    out = ['# Larus/geo proofs of TPTP-ADGlib in Rocq, from Tarski\'s axioms', '',
           'Generated by `run.py report` on %s; do not edit (rerun the script).' % time.strftime('%Y-%m-%d %H:%M'),
           '',
           '| | count |', '|---|---|',
           '| conjectures (Theorems/*.p, Theorems/*/*.p) | %d |' % n,
           '| proved, and checked by Rocq from Tarski\'s axioms (T_ compiles) | %d |' % len(t),
           '| of which stated with the predicates of GeoCoq (any Tarski plane) | %d |' % len(ts),
           '| | |',
           '| proved by Larus/geo (larus -egeo) | %d |' % len(bylarus),
           '| of which with hints (lemmas of the other axiom files, proved in the model) | %d |' % len(
               [r for r in bylarus if 'hints' in r.get('prover_opts', '')]),
           '| translated (G_ and T_ files) | %d |' % len(tr),
           '| G_: compiles over the type classes of ADGlib | %d |' % len(g),
           '| use a hint lemma not proved in the model: no T_ | %d |' % len(
               [r for r in tr if r.get('uses_unproved') not in ('', '0', None)]),
           '| T_: compiles from Tarski\'s axioms | %d |' % len(t),
           '| T_ stated with the predicates of GeoCoq (any Tarski plane) | %d |' % len(ts),
           '', 'Not proved by Larus/geo: %s.' % (', '.join('%s %d' % kv for kv in sorted(other.items())) or 'none'),
           '', 'Steps of the Larus/geo proofs (= steps of the Rocq proofs G_): %s.' % st(steps),
           '', 'Rocq time (s): G_ %s; T_ %s.' % (
               st([float(r['rocq_G_time']) for r in g]), st([float(r['rocq_T_time']) for r in t])),
           '']
    bad = [r for r in bylarus if r.get('translate') != 'OK' or r.get('rocq_G') != 'OK' or r.get('rocq_T') != 'OK']
    nots = [r for r in rows.values() if r.get('tarski_statement') == '0' and r.get('rocq_T') == 'OK']
    if nots:
        out += ['## Stated only in the model of a grid', '',
                'The conclusion has no translation into the predicates of GeoCoq yet:', '']
        out += ['- %s' % r['name'] for r in sorted(nots, key=lambda r: r['name'])]
        out += ['']
    if bad:
        out += ['## Proved but not checked from Tarski\'s axioms', '', '| problem | translate | G | T |',
                '|---|---|---|---|']
        out += ['| %s | %s | %s | %s |' % (r['name'], r.get('translate', ''), r.get('rocq_G', ''),
                                          r.get('rocq_T', '')) for r in sorted(bad, key=lambda r: r['name'])]
    open(os.path.join(HERE, 'REPORT.md'), 'w').write('\n'.join(out) + '\n')
    print('\n'.join(out[:24]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('step', nargs='?', default='all')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--time', type=int, default=100)
    ap.add_argument('--only', type=lambda s: set(s.split(',')), default=None)
    args = ap.parse_args()
    steps = {'build': build, 'prove': prove, 'translate': translate, 'check': check,
             'report': report}
    if args.step == 'all':
        if not os.path.exists(LARUS):
            build(args)
        for s in ('prove', 'translate', 'check', 'report'):
            steps[s](args)
    else:
        steps[args.step](args)


if __name__ == '__main__':
    main()
