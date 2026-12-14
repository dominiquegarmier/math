# Math

Lean 4 proofs with [Mathlib](https://github.com/leanprover-community/mathlib4)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## Getting started

Install [elan](https://github.com/leanprover/elan) and [just](https://just.systems/).
Then run these commands from the repository root.

```sh
just setup
just check
```

Lake uses the Mathlib revision from the pinned Tau Ceti release.
It downloads compiled Tau Ceti modules as needed.

Put proofs in [Math/](Math/). Run `just fmt` to update [Math.lean](Math.lean)
and apply Mathlib’s automatic style fixes. Run `just check` to build the proofs,
run the linters, and check the axioms.

## Unipotent flows

The goal is to prove the [three Ratner theorems in Tau Ceti’s roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abc5578b5a5fa422afb54201754d0e85d95a3e0d/TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/Suggested.lean#L178-L237).
All three remain open here in full generality.

For the upper horocycle flow on $\mathrm{SL}_2(\mathbb R)/\Gamma$ of finite volume,
Lean proves [measure classification](Math/Dynamics/Ergodic/Horocycle/MeasureClassification.lean).
Each ergodic probability is the ambient probability or normalized time on a periodic orbit.
The [quotient theorems](Math/Dynamics/Ergodic/Horocycle/Quotient.lean) give orbit
closure and equidistribution for every starting point. Each nonperiodic orbit is dense
and equidistributes for the ambient probability.

The proof uses [shearing](Math/Dynamics/Ergodic/Horocycle/Shearing.lean) as in
[Margulis and Tomanov (1994)](https://doi.org/10.1007/BF01231565).
In this case, [contraction](Math/Dynamics/Ergodic/Action/Contraction.lean) suffices
to identify the ambient probability after the diagonal symmetry is known.
For a concrete example, see [the standard lattice](Math/Horocycle.lean).
