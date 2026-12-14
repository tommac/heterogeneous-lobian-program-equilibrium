import HeteroLobEquilibrium

/-!
  Run `lake env lean AxiomAudit.lean`.
  Every theorem below must report either `does not depend on any axioms` or a subset of
  Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

open HeteroLobEquilibrium

-- Polymodal GL_N^{Sigma_1} Kripke foundations, joint acyclicity, Lob, and fixed-point uniqueness
#print axioms polyFrame_trans
#print axioms jointPath_collapses_to_single_step
#print axioms jointPath_acyclic
#print axioms consistent_iff_not_box_false
#print axioms box_imp
#print axioms box_four
#print axioms box_cross_sigma1
#print axioms ranked_box_lob
#print axioms modalized_system_unique_fixpoint

-- Heterogeneous k-of-N Threshold Program Equilibrium
#print axioms countFin_split_at
#print axioms threshold_fairbot_superthreshold_cooperation
#print axioms threshold_fairbot_subthreshold_defection
#print axioms critical_coalition_strict_equilibrium

-- Wedge-Gluing Impossibility, 1-Consistency Band, and Rosser-Kreisel Duality
#print axioms posSigma1_dead_when_not_alive
#print axioms posSigma1_true_at_dead_end
#print axioms evalPos_cone_pullback
#print axioms mkWedgePolyFrame
#print axioms wedge_gluing_impossibility
#print axioms hetero_prudent_band_necessary
#print axioms hetero_prudent_band_sufficient
#print axioms rosser_consistency_tautology
#print axioms kreisel_lob_obstruction

-- Kernel-decided Kripke counterexamples and separations
#print axioms two_world_no_cross_sigma1_multiple_fixpoints
#print axioms kernel_verified_fair_vs_prudent_wedge_dichotomy
