import CompactOrbitPacking
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

#check ResearchProofs.finite_of_separated_norm_preserving_orbit
#print axioms ResearchProofs.finite_of_separated_norm_preserving_orbit
#check FiniteDimensional.proper
#check FiniteDimensional.proper_real
#check isCompact_closedBall
#check IsCompact.finite_cover_balls
#check Finite.of_injective
#check Set.Finite.to_subtype

-- An explicit dimension-zero specialization, with the same supplied hypotheses.
example : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := by simp

example {G : Type*} [Group G]
    (A : G →* ((EuclideanSpace ℝ (Fin 0)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 0))))
    (x : EuclideanSpace ℝ (Fin 0))
    (hnorm : ∀ (g : G) (v : EuclideanSpace ℝ (Fin 0)), ‖A g v‖ = ‖v‖)
    (hsep : ∀ (g h : G), g ≠ h → 1 ≤ dist (A g x) (A h x)) : Finite G :=
  ResearchProofs.finite_of_separated_norm_preserving_orbit A x hnorm hsep
