# Exact randomization budgets for imperfect search on a cycle

Ronak Patel, Avon Labs · Version 1.0.0

Read [the manuscript](main.pdf) for the model and proofs. A searcher draws
uniformly from a multiset of M clockwise sweeps. The least eventual period
of M times the shortfall from unrestricted play is the common denominator
of required coverage on the union of optimal hiding supports. The triangle
construction realizes all two-generator numerical semigroups after removing
zero. For detection rates (5/9, 1, 1/3), the exceptional budgets are 1, 2,
4 and 7.

## Offline reproduction

Run from this directory with Lean 4.33.1 and a populated Mathlib v4.33.1
Lake package cache. The local .lake/packages symlink points to the shared
cache. For a relocated copy, provide an equivalent populated cache there.
The manifest pins the dependency revisions. Generated Lake outputs and the
cache are outside the release manifest.

```bash
source env.sh
nice -n 15 lake build --offline
nice -n 15 python3 verify.py
sha256sum -c SHA256SUMS.txt
```

GraphSearch.lean prints nine axiom checks. The recorded output is in
lean_check.log. Section 5 gives the precise scope of the formalization.
The graph reduction, optimal-hider decomposition and least-period argument
are proved in the manuscript. The Lean proofs cover integer potentials,
rounding and periodicity of the indexed constraints, and the triangle
count equivalence.

The standard-library verifier uses exact Fraction arithmetic, a simplex
tableau with Bland pivoting, and enumeration of all ticket multisets for
small budgets. It checks primal and dual guarantees, critical-cycle hiders,
the loss bound, homogeneous equality, and the triangle gaps. For two
unequal-rate games with onset bounds 13 and 20, it enumerates through
budgets 38 and 29, respectively, comparing two full periods directly.
It compares
the independent optima to cycle predictions and checks selected larger
period shifts using those predictions. See verify.log for the run totals.
Run with assertions enabled.

To regenerate the PDF with a populated Tectonic cache, run
`nice -n 15 tectonic --only-cached main.tex`. Check the distributed hashes
before regenerating outputs, since typesetting metadata and build timings
can vary.

The code is MIT licensed. The manuscript is CC BY 4.0. See LICENSE.
Independent referee review was completed with approval and zero blockers.
