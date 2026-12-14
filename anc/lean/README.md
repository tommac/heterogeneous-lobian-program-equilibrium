# HeteroLobEquilibrium: Zero-Dependency Lean 4.35.0 Formalization

Machine-checked formalization (Lean 4.35.0 core `Init` only, zero external dependencies,
24 audited theorems) for *Heterogeneous Provability Reflexivity: Wedge-Gluing Impossibility,
the 1-Consistency Band, and Threshold Program Equilibrium*.

## Modules

- `HeteroLobEquilibrium/KripkeFoundations.lean`: Polymodal `GL_N^{Sigma_1}` Kripke frames,
  automatic transitivity (`polyFrame_trans`), single-step path collapse and joint acyclicity
  (`jointPath_collapses_to_single_step`, `jointPath_acyclic`), soundness of K, 4,
  Cross-`Sigma_1`, and Lob (`ranked_box_lob`), and polymodal Sambin--De Jongh simultaneous
  fixed-point uniqueness (`modalized_system_unique_fixpoint`).
- `HeteroLobEquilibrium/ThresholdEquilibrium.lean`: Heterogeneous `k`-of-`N`
  `ThresholdFairBot` universal cooperation for `s >= k`
  (`threshold_fairbot_superthreshold_cooperation`), one-step sub-threshold defection for
  `s < k` (`threshold_fairbot_subthreshold_defection`), and strict Nash program equilibrium
  in the `k`-threshold public-goods dilemma (`critical_coalition_strict_equilibrium`).
- `HeteroLobEquilibrium/WedgeImpossibilityAndBand.lean`: Arbitrary-depth positive
  (`Sigma_1`-halting) modal strategy AST (`PosSigma1Expr`), dead-end collapse dichotomy
  (`posSigma1_dead_when_not_alive`, `posSigma1_true_at_dead_end`), Disjoint-Cone Wedge
  Gluing (`mkWedgePolyFrame`), the Wedge-Gluing Impossibility Theorem
  (`wedge_gluing_impossibility`, constructive without `Classical.choice`), the 1-Consistency
  Band characterization (`hetero_prudent_band_necessary`, `hetero_prudent_band_sufficient`),
  and Rosser--Kreisel duality (`rosser_consistency_tautology`, `kreisel_lob_obstruction`).
- `HeteroLobEquilibrium/ConjecturesAndChecks.lean`: Kernel-decided 2-world failure of
  fixed-point uniqueness without Cross-`Sigma_1`-Completeness
  (`two_world_no_cross_sigma1_multiple_fixpoints`), 4-world wedge separation between
  heterogeneous `FairBot` and `PrudentBot` (`kernel_verified_fair_vs_prudent_wedge_dichotomy`),
  and formal `Prop` benchmarks (`ParametricBoundedHeteroPrudenceConjecture`,
  `PolymodalStabilizationDepthConjecture`).

## Build and Audit

```sh
lake build
lake env lean AxiomAudit.lean
```
