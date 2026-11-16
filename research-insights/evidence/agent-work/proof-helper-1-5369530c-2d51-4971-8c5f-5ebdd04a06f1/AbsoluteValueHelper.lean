import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
open scoped BigOperators

namespace AffinePositiveRadicalInternal

-- Alphabeta Math, lem-cg-positive-radical-and-affine-gram-exclusions,
-- Proof 1.1--1.2. Internal proof helper, not a new endpoint.
theorem absoluteValueHelper
    (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hoff : ∀ s t : S, s ≠ t →
      M.geometricForm (Finsupp.single s 1) (Finsupp.single t 1) ≤ 0)
    (hpsd : ∀ v : S →₀ ℝ, 0 ≤ M.geometricForm v v) :
    let : Fintype S := Fintype.ofFinite S;
    ∃ av : (S →₀ ℝ) → (S →₀ ℝ),
      (∀ (v : S →₀ ℝ) (s : S), av v s = |v s|) ∧
      (∀ u v : S →₀ ℝ, M.geometricForm u v =
        ∑ s : S, ∑ t : S, u s * v t *
          M.geometricForm (Finsupp.single s 1) (Finsupp.single t 1)) ∧
      (∀ v : S →₀ ℝ, M.geometricForm (av v) (av v) ≤ M.geometricForm v v) ∧
      (∀ v : S →₀ ℝ, v ∈ LinearMap.ker M.geometricForm →
        av v ∈ LinearMap.ker M.geometricForm) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let V := S →₀ ℝ
  let B := M.geometricForm
  let R : Submodule ℝ V := LinearMap.ker B
  have hsymm : LinearMap.IsSymm B := by
    constructor
    intro u v
    exact M.geometricForm_comm u v
  have hdecomp (v : V) : v = ∑ s : S, v s • Finsupp.single s (1 : ℝ) := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      (Finsupp.univ_sum_single v).symm
  have hexpand (u v : V) : B u v =
      ∑ s : S, ∑ t : S, u s * v t *
        B (Finsupp.single s 1) (Finsupp.single t 1) := by
    conv_lhs => rw [hdecomp u, hdecomp v]
    rw [B.sum_left]
    simp only [B.sum_right, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro t ht
    ring
  let av : V → V := fun v => Finsupp.equivFunOnFinite.symm (fun s => |v s|)
  have habsv (v : V) (s : S) : av v s = |v s| := by
    exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
  have habs_le (v : V) : B (av v) (av v) ≤ B v v := by
    rw [hexpand, hexpand]
    apply Finset.sum_le_sum
    intro s hs
    apply Finset.sum_le_sum
    intro t ht
    rw [habsv, habsv]
    by_cases hst : s = t
    · subst t
      rw [abs_mul_abs_self]
    · have hp : v s * v t ≤ |v s| * |v t| := by
        simpa only [abs_mul] using le_abs_self (v s * v t)
      exact mul_le_mul_of_nonpos_right hp (hoff s t hst)
  have habs_rad (v : V) (hv : v ∈ R) : av v ∈ R := by
    have hvzero : B v v = 0 :=
      (B.apply_apply_same_eq_zero_iff hpsd hsymm).mpr hv
    have havzero : B (av v) (av v) = 0 :=
      le_antisymm (by simpa only [hvzero] using habs_le v) (hpsd (av v))
    exact (B.apply_apply_same_eq_zero_iff hpsd hsymm).mp havzero
  exact ⟨av, habsv, hexpand, habs_le, habs_rad⟩

#print axioms absoluteValueHelper
end AffinePositiveRadicalInternal
