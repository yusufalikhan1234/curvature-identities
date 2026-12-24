# Curvature identities in Lean 4

Three identities for the curvature of a metric, each written twice: as a short LaTeX proof and as a Lean 4 proof checked by the computer. The Lean proofs are built on [PhysLib](https://github.com/leanprover-community/physlib).

| Result | Written proof | Lean proof | Lean theorem |
| --- | --- | --- | --- |
| Second Bianchi identity | [PDF](pdf/second-bianchi.pdf) | [SecondBianchi.lean](CurvatureIdentities/SecondBianchi.lean) | `second_bianchi` |
| Contracted Bianchi identity | [PDF](pdf/contracted-bianchi.pdf) | [ContractedBianchi.lean](CurvatureIdentities/ContractedBianchi.lean) | `contracted_bianchi` |
| The Einstein tensor is divergence-free | [PDF](pdf/einstein-divergence.pdf) | [EinsteinDivergence.lean](CurvatureIdentities/EinsteinDivergence.lean) | `covariantDivergence_einsteinComp` |

In symbols:

$$\nabla_e R^a{}_{bcd} + \nabla_c R^a{}_{bde} + \nabla_d R^a{}_{bec} = 0, \qquad \nabla^a R_{ab} = \tfrac12 \nabla_b R, \qquad \nabla^a G_{ab} = 0.$$

Each result uses the one before it. The last section of each PDF says where the Lean proof takes a different route from the written one. The LaTeX sources are in [`tex`](tex).

## The supporting file

[CovariantDerivative.lean](CurvatureIdentities/CovariantDerivative.lean) defines the covariant derivative in components and proves the Ricci identity. The three files above need it. It has been submitted to PhysLib separately, in [pull request 2506](https://github.com/leanprover-community/physlib/pull/2506), and a copy is included here so that this project builds without waiting for that pull request.

## Building

The project uses Lean 4.37.1 and a fixed version of PhysLib (commit `133f317`). With [Lean installed](https://lean-lang.org/install/), run this in the project folder:

```
lake exe cache get
lake build
```

The first command downloads a prebuilt Mathlib. The second also compiles the parts of PhysLib that are used, so the first build takes a while.

## Credits

- Author: Yusuf Ali-Khan.
- Claude, an AI model made by Anthropic, helped write the Lean code and the LaTeX notes.
- The definitions of the metric, Christoffel symbols and curvature tensors, and many of the lemmas used, come from PhysLib, by the PhysLib community. PhysLib is released under the Apache 2.0 licence. It is downloaded when you build, and is not copied into this repository.
- The proofs also use [Mathlib](https://github.com/leanprover-community/mathlib4).

## Licence

Apache 2.0, the same licence as PhysLib. See [LICENSE](LICENSE).
