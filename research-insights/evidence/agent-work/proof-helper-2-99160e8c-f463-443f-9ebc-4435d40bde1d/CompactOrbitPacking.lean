import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ResearchProofs

/-- A uniformly separated norm-preserving orbit in finite dimension has finite index type.

Inspired by Alphabeta Math, `thm-cg-finite-type-positive-definite-criterion`,
Proof 4.1 (finite cover with at most one orbit point per member).
We replace the orthogonal-group compactness of Proof 2.1--3.1 by compactness
of `closedBall 0 ‖x‖` in V, using `FiniteDimensional.proper_real` and
`isCompact_closedBall`. `IsCompact.finite_cover_balls` supplies radius-1/3
balls; separation supplies injectivity directly. The norm-preservation and
separation hypotheses are supplied inputs; no chamber or faithfulness result
is proved here. No positive-dimension assumption is used, so dimension zero
is included without a separate branch.

Compactness sources: mathlib4, Apache-2.0, revision
65d730f7150f21fdfa32f3e73a3f549c1f96a0e9:
* Mathlib/Analysis/Normed/Module/FiniteDimension.lean, lines 549--560;
* Mathlib/Topology/MetricSpace/ProperSpace.lean, lines 38--41;
* Mathlib/Topology/MetricSpace/Pseudo/Basic.lean, lines 247--252.
-/
theorem finite_of_separated_norm_preserving_orbit
    {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Group G]
    (A : G →* (V ≃ₗ[ℝ] V)) (x : V)
    (hnorm : ∀ (g : G) (v : V), ‖A g v‖ = ‖v‖)
    (hsep : ∀ (g h : G), g ≠ h → 1 ≤ dist (A g x) (A h x)) :
    Finite G := by
  classical
  have hcompact : IsCompact (Metric.closedBall (0 : V) ‖x‖) :=
    isCompact_closedBall 0 ‖x‖
  obtain ⟨t, _, ht, hcover⟩ :=
    hcompact.finite_cover_balls (show (0 : ℝ) < 1 / 3 by norm_num)
  have horbit (g : G) : A g x ∈ Metric.closedBall (0 : V) ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hnorm] using (le_refl ‖x‖)
  have hex : ∀ g : G, ∃ c : t, dist (A g x) (c : V) < 1 / 3 := by
    intro g
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover (horbit g))
    obtain ⟨hct, hball⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨c, hct⟩, Metric.mem_ball.mp hball⟩
  choose center hcenter using hex
  have : Finite t := ht.to_subtype
  apply Finite.of_injective center
  intro g h heq
  by_contra hne
  have hg := hcenter g
  have hh : dist (center g : V) (A h x) < 1 / 3 := by
    simpa only [heq, dist_comm] using hcenter h
  have htriangle := dist_triangle (A g x) (center g : V) (A h x)
  have hseparate := hsep g h hne
  linarith

end ResearchProofs
