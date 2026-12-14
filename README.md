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

[The standard horocycle](Math/Horocycle.lean) in $\mathrm{SL}_2(\mathbb R)/\mathrm{SL}_2(\mathbb Z)$
has period one and equidistributes on its own compact orbit.

[Tau Ceti’s roadmap, §4.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/README.md#42-mixing-ergodicity-and-unipotent-flows)
describes the general problem. The [target for measure classification](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abc5578b5a5fa422afb54201754d0e85d95a3e0d/TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/Suggested.lean#L178-L217)
is §4.2.5.

The proof follows [Margulis and Tomanov (1994)](https://doi.org/10.1007/BF01231565).
The three general theorems remain open here. Lean checks the following results.

- [Ergodic decomposition](Math/Dynamics/Ergodic/Action/Decomposition.lean)
  and [Mautner invariance of components](Math/Dynamics/Ergodic/Action/Mautner.lean)
- [Fixed lines for unipotent actions](Math/Dynamics/Ergodic/ProjectiveUnipotent.lean)
- [A criterion for homogeneity and the atomic case](Math/Dynamics/Ergodic/HomogeneousMeasure.lean)
- [Time averages for continuous flows](Math/Dynamics/Ergodic/FlowAverage.lean)
  and [generic points for each component](Math/Dynamics/Ergodic/Action/ComponentOrbit.lean)
- [Orbit closure and equidistribution almost everywhere under measure classification](Math/Dynamics/Ergodic/Action/ComponentOrbit.lean)
- [Orbit closure, measure classification and equidistribution for periodic orbits](Math/Dynamics/Ergodic/PeriodicOrbit.lean)
- [Shearing of nearby horocycles](Math/Dynamics/Ergodic/Horocycle/Shearing.lean)
  and [diagonal invariance when periodic points have measure zero](Math/Dynamics/Ergodic/Horocycle/TransverseReturns.lean)
