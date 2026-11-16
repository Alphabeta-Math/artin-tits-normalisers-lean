import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000

/- Internal helpers for the accepted endpoint.
   Mathematical inspiration: Alphabeta Math,
   https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions
   Proof 1.3 and 2.1. Absolute-value radical membership is supplied by helper 1.
   Fresh helper extraction/adaptation, 2026-11-15; library provenance in proposal.json. -/
theorem positiveRadicalSupportHelpers
    (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hconn : Nonempty S ∧ ∀ s t : S,
      Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t)
    (hoff : ∀ s t : S, s ≠ t →
      M.geometricForm (Finsupp.single s 1) (Finsupp.single t 1) ≤ 0)
    (absv : (S →₀ ℝ) → (S →₀ ℝ))
    (habsv : ∀ v s, absv v s = |v s|)
    (habs_rad : ∀ v, v ∈ LinearMap.ker M.geometricForm →
      absv v ∈ LinearMap.ker M.geometricForm) :
    (∀ i j : S, i ≠ j ∧ M i j ≠ 2 →
      M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) < 0) ∧
    (∀ y : S →₀ ℝ, y ∈ LinearMap.ker M.geometricForm →
      (∀ s, 0 ≤ y s) → ∀ i, y i = 0 → y = 0) ∧
    (∀ x : S →₀ ℝ, x ∈ LinearMap.ker M.geometricForm →
      x ≠ 0 → ∀ s, x s ≠ 0) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let B := M.geometricForm
  let R := LinearMap.ker B
  have hdecomp (v : S →₀ ℝ) : (∑ s, v s • Finsupp.single s (1 : ℝ)) = v := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      (Finsupp.sum_fintype v Finsupp.single (by simp)).symm.trans (Finsupp.sum_single v)
  -- Proof 1.3: strict edge coefficients, including the infinity label 0.
  have hedge (i j : S) (hij : i ≠ j ∧ M i j ≠ 2) :
      B (Finsupp.single i 1) (Finsupp.single j 1) < 0 := by
    change M.geometricForm _ _ < 0
    rw [M.geometricForm_single_single]
    simp only [one_mul]
    apply neg_neg_of_pos
    by_cases hz : M i j = 0
    · -- Infinity: division by zero is zero in ℝ, so the Gram entry is -cos 0 = -1.
      simp [hz]
    · -- A natural label excludes 0 here, 1 off the diagonal, and 2 on an edge.
      have hne : M i j ≠ 1 := M.off_diagonal i j hij.1
      have hn : 2 < M i j := by omega
      have hnR : (2 : ℝ) < (M i j : ℝ) := by exact_mod_cast hn
      exact TauCeti.cos_pi_div_pos hnR
  -- Step 1.3: a zero coordinate of a nonnegative radical vector propagates
  -- over every diagram edge; finite connected paths then force the vector zero.
  have hprop (y : S →₀ ℝ) (hy : y ∈ R) (hyn : ∀ s, 0 ≤ y s)
      (i : S) (hi : y i = 0) : y = 0 := by
    have hstep (a b : S) (hab : a ≠ b ∧ M a b ≠ 2) (ha : y a = 0) : y b = 0 := by
      have hz : ∑ t, y t * B (Finsupp.single a 1) (Finsupp.single t 1) = 0 := by
        have he : B (Finsupp.single a 1) y = 0 := by
          rw [M.geometricForm_comm]
          exact congrArg (fun f : (S →₀ ℝ) →ₗ[ℝ] ℝ => f (Finsupp.single a 1))
            ((LinearMap.mem_ker).mp hy)
        rw [← hdecomp y] at he
        simpa only [map_sum, map_smul, smul_eq_mul] using he
      have hnonpos (t : S) (_ : t ∈ Finset.univ) :
          y t * B (Finsupp.single a 1) (Finsupp.single t 1) ≤ 0 := by
        by_cases hat : a = t
        · subst t; simp [ha]
        · exact mul_nonpos_of_nonneg_of_nonpos (hyn t) (hoff a t hat)
      have hb := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hz b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hb).resolve_right (ne_of_lt (hedge a b hab))
    have hall (s : S) : y s = 0 := by
      have path := hconn.2 i s
      induction path with
      | refl => exact hi
      | tail p h ih => exact hstep _ _ h ih
    ext s
    exact hall s
  -- Step 2.1: absolute values preserve radical membership, so any zero
  -- coordinate would make the absolute-value vector, and hence x, vanish.
  have hsupport (x : S →₀ ℝ) (hx : x ∈ R) (hx0 : x ≠ 0) (s : S) : x s ≠ 0 := by
    intro hxs
    have ha0 := hprop (absv x) (habs_rad x hx)
      (fun t => by rw [habsv]; exact abs_nonneg _) s (by rw [habsv, hxs, abs_zero])
    apply hx0
    ext t
    have ht := congrArg (fun z : S →₀ ℝ => z t) ha0
    simpa only [habsv, Finsupp.zero_apply, abs_eq_zero] using ht
  exact ⟨hedge, hprop, hsupport⟩

#print axioms positiveRadicalSupportHelpers
