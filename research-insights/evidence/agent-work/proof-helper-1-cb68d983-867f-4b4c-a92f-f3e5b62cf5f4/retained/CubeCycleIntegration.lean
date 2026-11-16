import CubeCycle
import CupEvaluation

/- Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Compatibility for the directly proved singular meridian cycles. -/
noncomputable section

namespace MeridianChains

lemma boundary_eq_chainBoundary (X : Type) [TopologicalSpace X] (k : ℕ) :
    boundary X k = ArrangementCupEvaluation.chainBoundary (X := X) k := by
  unfold boundary ArrangementCupEvaluation.chainBoundary
  congr 1
  funext σ
  apply Finset.sum_congr rfl
  intro r _
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

theorem torusChain_isCycle {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (hT : ∀ j t, T (Function.update t j 0) = T (Function.update t j 1)) :
    ArrangementCupEvaluation.IsCycle (k+1) (torusChain (k+1) T) := by
  change ArrangementCupEvaluation.chainBoundary k (torusChain (k+1) T) = 0
  rw [← boundary_eq_chainBoundary]
  exact cube_cycle X k T hT

theorem pointChain_isCycle {X : Type} [TopologicalSpace X] (x : X) :
    ArrangementCupEvaluation.IsCycle 0 (pointChain x) := True.intro

end MeridianChains

#print axioms MeridianChains.boundary_eq_chainBoundary
#print axioms MeridianChains.torusChain_isCycle
