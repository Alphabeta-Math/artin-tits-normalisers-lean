import MeridianChains

/- Inspiration: Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
The argument motivates singular meridians; the following finite signed-chain
cancellation is proved directly and assumes no comparison theorem. -/
noncomputable section
open scoped BigOperators
namespace MeridianChains
set_option maxHeartbeats 2000000

lemma cube_face_apply (k : ℕ) (π : Equiv.Perm (Fin (k+1)))
    (r : Fin (k+2)) (t : Delta k) (j : Fin (k+1)) :
    cubeSimplex (k+1) π (face k r t) j =
      ∑ i : Fin (k+1), if (π.symm j).val < (r.succAbove i).val then t.weights i else 0 := by
  change (∑ i : Fin (k+2), if (π.symm j).val < i.val then
    (t.weights.mapDomain r.succAbove) i else 0) = _
  rw [Fin.sum_univ_succAbove _ r]
  have hz : (t.weights.mapDomain r.succAbove) r = 0 :=
    Finsupp.mapDomain_of_notMem_range t.weights r (by
      rintro ⟨i, hi⟩
      exact Fin.succAbove_ne r i hi)
  simp only [hz, ite_self, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective)]

-- Deleting the r-th vertex hides the adjacent switch at positions r-1,r.
lemma cube_face_swap (k : ℕ) (π : Equiv.Perm (Fin (k+1)))
    (r : Fin (k+2)) (h0 : 0 < r.val) (hn : r.val < k+1) :
    (cubeSimplex (k+1) (π * Equiv.swap
      (⟨r.val-1, by omega⟩ : Fin (k+1)) ⟨r.val, hn⟩)).comp (face k r) =
      (cubeSimplex (k+1) π).comp (face k r) := by
  ext t j
  simp only [ContinuousMap.comp_apply, cube_face_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change ((Equiv.swap (⟨r.val-1, by omega⟩ : Fin (k+1)) ⟨r.val, hn⟩
    (π.symm j)).val < (r.succAbove i).val) =
      ((π.symm j).val < (r.succAbove i).val)
  have hi : (r.succAbove i).val ≠ r.val := by
    exact fun h => Fin.succAbove_ne r i (Fin.ext h)
  by_cases h₁ : π.symm j = (⟨r.val-1, by omega⟩ : Fin (k+1))
  · rw [h₁, Equiv.swap_apply_left]
    change (r.val < (r.succAbove i).val) = (r.val-1 < (r.succAbove i).val)
    apply propext
    omega
  · by_cases h₂ : π.symm j = (⟨r.val, hn⟩ : Fin (k+1))
    · rw [h₂, Equiv.swap_apply_right]
      change (r.val-1 < (r.succAbove i).val) = (r.val < (r.succAbove i).val)
      apply propext
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma cube_face_rotate {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (hT : ∀ j t, T (Function.update t j 0) = T (Function.update t j 1))
    (π : Equiv.Perm (Fin (k+1))) :
    (T.comp (cubeSimplex (k+1) π)).comp (face k 0) =
      (T.comp (cubeSimplex (k+1) (π * finRotate (k+1)))).comp
        (face k (Fin.last (k+1))) := by
  ext t
  let v := cubeSimplex (k+1) (π * finRotate (k+1))
    (face k (Fin.last (k+1)) t)
  have he : cubeSimplex (k+1) π (face k 0 t) = Function.update v (π 0) 1 := by
    funext j
    rw [cube_face_apply]
    by_cases hj : j = π 0
    · subst j
      simp only [Equiv.symm_apply_apply, Fin.val_zero, Fin.zero_succAbove,
        Fin.val_succ, Function.update_self]
      exact t.total_of_fintype
    · rw [Function.update_of_ne hj]
      dsimp [v]
      rw [cube_face_apply]
      have hq : π.symm j ≠ 0 := by
        intro h
        apply hj
        exact (Equiv.symm_apply_eq π).mp h
      have hrot : ((π * finRotate (k+1)).symm j).val = (π.symm j).val - 1 :=
        coe_finRotate_symm_of_ne_zero hq
      apply Finset.sum_congr rfl
      intro i _
      rw [hrot]
      simp only [Fin.succAbove_last, Fin.val_castSucc]
      congr 1
      have hpos : 0 < (π.symm j).val := by
        have : (π.symm j).val ≠ 0 := by
          intro h
          exact hq (Fin.ext h)
        omega
      apply propext
      omega
  have hv : v (π 0) = 0 := by
    dsimp [v]
    rw [cube_face_apply]
    have heq : (π * finRotate (k+1)).symm (π 0) = Fin.last k := by
      apply (π * finRotate (k+1)).injective
      simp [Equiv.Perm.mul_apply]
    rw [heq]
    apply Finset.sum_eq_zero
    intro i _
    simp only [Fin.succAbove_last, Fin.val_castSucc, Fin.val_last]
    have := i.isLt
    simp only [show ¬ k < i.val by omega, ↓reduceIte]
  change T _ = T v
  rw [he, ← hT]
  congr 1
  rw [← hv]
  exact Function.update_eq_self (π 0) v

def faceTerm {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (π : Equiv.Perm (Fin (k+1))) (r : Fin (k+2)) : Chain X k :=
  Finsupp.single ((T.comp (cubeSimplex (k+1) π)).comp (face k r))
    (((Equiv.Perm.sign π : ℤ) : ℂ) * (-1 : ℂ) ^ r.val)

lemma boundary_torusChain {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X) :
    boundary X k (torusChain (k+1) T) = ∑ π, ∑ r, faceTerm k T π r := by
  simp [torusChain, boundary, faceTerm, map_sum, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul]

lemma faceTerm_swap {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (π : Equiv.Perm (Fin (k+1))) (r : Fin (k+2))
    (h0 : 0 < r.val) (hn : r.val < k+1) :
    faceTerm k T (π * Equiv.swap
      (⟨r.val-1, by omega⟩ : Fin (k+1)) ⟨r.val, hn⟩) r =
      - faceTerm k T π r := by
  have hne : (⟨r.val-1, by omega⟩ : Fin (k+1)) ≠ ⟨r.val, hn⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have he := cube_face_swap k π r h0 hn
  have heT : (T.comp (cubeSimplex (k+1) (π * Equiv.swap
      (⟨r.val-1, by omega⟩ : Fin (k+1)) ⟨r.val, hn⟩))).comp (face k r) =
        (T.comp (cubeSimplex (k+1) π)).comp (face k r) := by
    simpa only [ContinuousMap.comp_assoc] using congrArg (T.comp ·) he
  simp [faceTerm, heT, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne,
    Finsupp.single_neg]

lemma sum_faceTerm_interior {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X) (r : Fin (k+2))
    (h0 : 0 < r.val) (hn : r.val < k+1) :
    ∑ π : Equiv.Perm (Fin (k+1)), faceTerm k T π r = 0 := by
  classical
  let a : Fin (k+1) := ⟨r.val-1, by omega⟩
  let b : Fin (k+1) := ⟨r.val, hn⟩
  apply Finset.sum_involution (fun π _ => π * Equiv.swap a b)
  · intro π _
    rw [faceTerm_swap k T π r h0 hn]
    exact add_neg_cancel _
  · intro π _ _ he
    have h := congrArg (fun e : Equiv.Perm (Fin (k+1)) => π.symm (e a)) he
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.symm_apply_apply] at h
    have := congrArg Fin.val h
    dsimp [a, b] at this
    omega
  · intro _ _; exact Finset.mem_univ _
  · intro _ _
    simp [mul_assoc, Equiv.swap_mul_self]

lemma faceTerm_rotate {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (hT : ∀ j t, T (Function.update t j 0) = T (Function.update t j 1))
    (π : Equiv.Perm (Fin (k+1))) :
    faceTerm k T (π * finRotate (k+1)) (Fin.last (k+1)) =
      - faceTerm k T π 0 := by
  have hpow : (-1 : ℂ)^k * (-1 : ℂ)^(k+1) = -1 := by
    calc
      _ = ((-1 : ℂ) * (-1))^k * (-1) := by rw [mul_pow, pow_succ]; ring
      _ = -1 := by norm_num
  have hs : (((Equiv.Perm.sign (π * finRotate (k+1)) : ℤ) : ℂ)) *
      (-1 : ℂ)^(k+1) = - ((Equiv.Perm.sign π : ℤ) : ℂ) := by
    simp only [Equiv.Perm.sign_mul, sign_finRotate, Nat.add_sub_cancel,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [mul_assoc, hpow, mul_neg_one]
  unfold faceTerm
  rw [← cube_face_rotate k T hT π]
  simp only [Fin.val_last, hs, Fin.val_zero, pow_zero, mul_one, Finsupp.single_neg]

lemma sum_faceTerm_endpoints {X : Type} [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k+1) → ℝ) X)
    (hT : ∀ j t, T (Function.update t j 0) = T (Function.update t j 1)) :
    (∑ π : Equiv.Perm (Fin (k+1)), faceTerm k T π 0) +
      (∑ π : Equiv.Perm (Fin (k+1)), faceTerm k T π (Fin.last (k+1))) = 0 := by
  rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (k+1)))
    (fun π => faceTerm k T π (Fin.last (k+1)))]
  simp only [Equiv.coe_mulRight, faceTerm_rotate k T hT, Finset.sum_neg_distrib,
    add_neg_cancel]

/-- The exact general periodic-cube cycle identity, with the prescribed simplices. -/
theorem cube_cycle : CubeCycleEndpoint := by
  intro X _ k T hT
  rw [boundary_torusChain]
  have split (π : Equiv.Perm (Fin (k+1))) :
      (∑ r, faceTerm k T π r) =
        faceTerm k T π 0 +
        (∑ i : Fin k, faceTerm k T π i.castSucc.succ) +
        faceTerm k T π (Fin.last (k+1)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.succ_last]
    exact (add_assoc _ _ _).symm
  simp_rw [split, Finset.sum_add_distrib]
  have hi : (∑ π : Equiv.Perm (Fin (k+1)),
      ∑ i : Fin k, faceTerm k T π i.castSucc.succ) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    apply sum_faceTerm_interior k T i.castSucc.succ
    · simp
    · simp only [Fin.val_succ, Fin.val_castSucc]
      have := i.isLt
      omega
  rw [hi, add_zero]
  exact sum_faceTerm_endpoints k T hT

end MeridianChains
#print axioms MeridianChains.cube_cycle
