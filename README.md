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

For a small change, use `just module Math.Horocycle` or `just file Math/Horocycle.lean`.
Use `just check` for the full library. It loads the library once per linter run.
The recipes use a shared lock when `flock` is available. On Linux with a systemd
user session, each command has a 7 GiB memory limit and a 512 MiB swap limit.
If the user service is unavailable, the recipes use one worker without a hard limit.

## Unipotent flows

The goal is to prove the [three Ratner theorems in Tau Ceti’s roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abc5578b5a5fa422afb54201754d0e85d95a3e0d/TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/Suggested.lean#L178-L237).
All three remain open here in full generality.

Lean proves [all three theorems for real SL₂](Math/Dynamics/Ergodic/Horocycle/Ratner.lean)
for any faithful closed matrix representation and any discrete subgroup of
finite covolume. Each nonperiodic horocycle is dense and equidistributes
for the ambient probability.

The proof uses [shearing](Math/Dynamics/Ergodic/Horocycle/Shearing.lean) as in
[Margulis and Tomanov (1994)](https://doi.org/10.1007/BF01231565).
In this case, [contraction](Math/Dynamics/Ergodic/Action/Contraction.lean) suffices
to identify the ambient probability after the diagonal symmetry is known.
For a concrete example, see [the standard lattice](Math/Horocycle.lean).

The general proof now includes [minimal algebraic support](Math/Dynamics/Ergodic/AlgebraicSupport/Reduction.lean),
the [leaf entropy bound and its equality case](Math/Dynamics/Ergodic/LeafEntropy/Equality.lean),
and [uniform nondivergence for discrete stabilizers](Math/Dynamics/Ergodic/Nondivergence/Uniform.lean).
