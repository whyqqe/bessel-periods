# Two six-Bessel moments over fields of periods with solvable monodromy

Hanyong Wang · English preprint · Version 1 · 13 December 2026

The paper proves a conditional algebraic independence result for two six-Bessel moments. It assumes OpenAI’s period orbit bound. Its joint algebraic independence result with π, Catalan’s constant, and ζ(3) additionally assumes OpenAI’s étale comparison input for mixed Tate extensions.

The preprint has not been independently audited. OpenAI Codex assisted with research, derivations, writing, and the Lean implementation.

- [Preprint PDF](BesselPeriods.pdf)
- [LaTeX source](BesselPeriods.tex)
- [Lean 4 source](BesselPeriods.lean)

## Partial Lean 4 formalization

The Lean development defines the two moments using the real integral representations of the order-zero modified Bessel functions. It verifies the algebraic argument under explicit period and monodromy inputs.

| Lean declaration | Verified step |
| --- | --- |
| `lift_on_solvable_kernel` | A surjection onto a perfect group remains surjective on the kernel of a map to a solvable group. |
| `column_orbit`, `independent_column` | The $SL_2(\mathbb C)$ action is transitive on nonzero columns. Polynomial vanishing on that orbit forces the relation to be zero. The finite auxiliary system may depend on the relation. |
| `relative_independence` | The modular column gives algebraic independence of the two moments over a coefficient field containing $\pi$, given the relative orbit input. |
| `full_translation_space` | Two distinct diagonal weights and nonzero coordinate projections force the translation subspace to be the full two-dimensional space. |
| `independent_three_of_orbit`, `independent_five_of_orbits` | The relative and auxiliary independence statements combine to give the three- and five-number conclusions over the algebraic numbers. |

The inputs include the specialization of the period orbit theorem after clearing denominators, the identification of the Bessel moments with the modular period column, and the mixed-Tate realization and affine orbit for the two auxiliary extensions. The relative result assumes a nonzero column and an orbit condition over the chosen coefficient field. The three-number result takes the transcendence of $\pi$ as a classical input. The five-number result takes the auxiliary field memberships and the affine orbit for the periods corresponding to $2\pi i$, $\operatorname{Li}_2(i)$, and $\operatorname{Li}_3(i)$ as inputs.

The analytic convergence proofs, the geometric and dyadic comparison constructions, and the special-value identifications remain outside the Lean development. The paper's infinite-family corollary and CM example are also open formalization steps.

## Reproduce

Use Lean 4.33.1 and the Mathlib revision in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean BesselPeriods.lean
```

The last command prints the axiom dependencies for the six audited declarations. They should list only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical inputs are theorem hypotheses.
