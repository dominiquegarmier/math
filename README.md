# Math

Lean 4 proofs with [Mathlib](https://github.com/leanprover-community/mathlib4)
and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

## Ratner’s theorems

[**Math.Ratner**](Math/Ratner.lean) proves all three results in the
[Tau Ceti roadmap, §§4.2.4–4.2.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/abc5578b5a5fa422afb54201754d0e85d95a3e0d/TauCetiRoadmap/GeometryOfNumbersAndQuadraticArithmetic/Suggested.lean#L178-L237).

| Theorem | Proof |
| --- | --- |
| `Ratner.ratner_measure_classification` | [Shearing and entropy](Math/Dynamics/Ergodic/Shearing/Classification.lean) |
| `Ratner.ratner_orbit_closure` | [Polynomial paths and homogeneous closures](Math/Dynamics/Ergodic/Linearization/OrbitClosure.lean) |
| `Ratner.ratner_equidistribution` | [Nondivergence and linearization](Math/Dynamics/Ergodic/Linearization/Equidistribution.lean) |

The classification proof follows [Margulis and Tomanov (1994)](https://doi.org/10.1007/BF01231565)
for real groups. The library results do not require semisimplicity.
See [horocycle flows on the standard lattice](Math/Horocycle.lean) for an example.
The [Tau Ceti contribution plan](docs/RatnerTargets.md) lists the proofs in dependency order.

## Getting started

Install [elan](https://github.com/leanprover/elan) and [just](https://just.systems/).
Run `just setup`, then `just check`. Lake uses the Mathlib revision from
the pinned Tau Ceti release. Put new proofs in [Math/](Math/).

- `just fmt` updates [Math.lean](Math.lean) and applies the automatic style fixes.
- `just module Math.Ratner` builds one module and its imports.
- `just file Math/Horocycle.lean` builds any missing imports and checks one file.
- `just ratner` checks the [original roadmap statements](scripts/Ratner.lean).
- `just check` builds the library, runs the linters, audits the axioms, and runs `just ratner`.
- `just replay` exports the three proofs and checks them again with the Lean kernel.
  This optional check needs `bwrap` and about 800 MiB of temporary disk space.

Use `just lint` to check all modules in one pass through [Math.lean](Math.lean).
If you give `lake lint` a list of modules, it loads their shared imports repeatedly.

The recipes share a lock when `flock` is available. On Linux with a systemd user session,
the [wrapper](scripts/lean-run) limits each command to 7 GiB of memory and 512 MiB of swap.
Without that service the recipes use one worker with no hard memory limit.
Direct `lake` commands bypass the wrapper.
