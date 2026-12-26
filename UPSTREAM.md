# Sources and changes

© 2026 Jianuo Xu. Original material and adaptations are distributed under
[CC BY 4.0](LICENSE). External dependencies retain their licences.

## Fixed sources

* Jianuo Xu, [Gevrey data and finite-time blow-up for the unforced classical
  Kirchhoff string](https://hexagonmath.org/pdf/2612.08078v1), version 1.
  The direct source of the retained Lean development is
  [x-jn/kirchhoff-gevrey at ce2beb3e420baa4b9fc26f1520cacfe27ef0c743](https://github.com/x-jn/kirchhoff-gevrey/tree/ce2beb3e420baa4b9fc26f1520cacfe27ef0c743).
  Sections 3–8 supply the framework for finite matching with long waits.
  The earlier pure Gevrey lower bound is Theorem 9 there. That paper
  also gives the family with weight n/logᵖ(e+n), p > 1, and a separate
  example attaining the rate at Gevrey order three.
* Jianuo Xu, [Finite-time blow-up for the unforced classical Kirchhoff
  string](https://hexagonmath.org/pdf/2612.07938v1), version 1.
  The original transverse connections come from
  [x-jn/kirchhoff-blowup at 4b330a2d82b80b1d2d35148af923ff28271aed96](https://github.com/x-jn/kirchhoff-blowup/tree/4b330a2d82b80b1d2d35148af923ff28271aed96).
  Only the string on the fixed interval with integer spectrum enters,
  through the first source above.

Both papers and their formalizations are by Jianuo Xu under CC BY 4.0.
The [bibliography](paper/sections/references.tex) gives the other
mathematical sources. The Lean build is independent of both earlier
repositories.

## Reused arguments

The interval certificates and the verified connecting orbits keep the
original normalized parameters. The retained modules under
`Kirchhoff/Certificate`, `Dynamics`, `Slow`, `Cascade`, `Analysis` and
`PDE` provide the finite dynamics, real sine expansion, boundary and
energy identities, compactness, uniqueness and passage to the string.

The `Gevrey` directory retains the fixed-width active control, the local
inverse, comparison of passive returns, causal selection, finite matching,
removal of the caps, trace selection and the reverse estimates for the two
spectral packets. The earlier universal pure-power necessary estimates
appear explicitly among the compared statements.

## Changes made here

* We separate the scale of the waits from their shape. The modified
  `Gevrey` modules carry a normalized summable sequence through matching
  and passage to the limit. The proofs track partial arcs, the final
  truncated orbit and both transfer directions.
* The estimate for distant transfer uses measured returns across
  generations. It permits a quadratic summation condition and covers
  all finite depths of iterated logarithms. We also prove precise
  limitations of a stronger linear condition.
* The `Sharp` modules relate physical weights to waiting times and prove
  simultaneous rates on one orbit. They give necessary bounds for
  arbitrary smooth solutions, including versions involving the terminal
  energy loss, and distinguish initial, intermediate and terminal regularity.
* [Challenge.lean](Challenge.lean) adapts the physical definitions and
  states the selected results without importing the proofs.
  [THEOREMS.md](THEOREMS.md) identifies the declarations.

For a source-level comparison, compare matching paths with the first
pinned repository above. Modules used only in earlier applications are
omitted where possible. The Lake package identifier and dependency pins
are retained to preserve the build environment.

## File-level comparison

Counting Lean files below `Kirchhoff/` only and comparing the same paths
with the pinned Gevrey revision gives the following breakdown.

| Relation to the earlier source | Files | Scope |
| --- | ---: | --- |
| Byte-identical | 678 | Includes all 134 certificate files |
| Modified | 51 | 50 files in `Gevrey/` and the phase-energy definition in `PDE/Defect.lean` |
| Added | 314 | 312 files in `Sharp/`, `Gevrey/PatternCertified.lean` and `Numerals.lean` |
| Omitted | 25 | Earlier files outside the proof dependency graph used here |

The adjustment in `PDE/Defect.lean` gives the implicit evidence for the
real numeral two a stable name in the independent exports. The phase
energy formula is unchanged. `PatternCertified.lean` connects the fixed
certificates to the schedule argument. The counts exclude the root
imports, the specification and the proof entry point.
