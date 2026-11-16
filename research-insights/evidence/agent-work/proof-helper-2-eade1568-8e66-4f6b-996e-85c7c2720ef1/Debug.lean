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
    trace_state
    omega
  · by_cases h₂ : π.symm j = (⟨r.val, hn⟩ : Fin (k+1))
    · rw [h₂, Equiv.swap_apply_right]
      change (r.val-1 < (r.succAbove i).val) = (r.val < (r.succAbove i).val)
      trace_state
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
        Fin.val_succ, Nat.lt_add_one, Nat.zero_le, ↓reduceIte, Function.update_self]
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
      simp only [Fin.zero_succAbove, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc]
      congr 1
      have hpos : 0 < (π.symm j).val := by
        have : (π.symm j).val ≠ 0 := by simpa only [Fin.ext_iff, Fin.val_zero] using hq
        omega
      trace_state
      omega
  have hv : v (π 0) = 0 := by
    dsimp [v]
    rw [cube_face_apply]
    have heq : (π * finRotate (k+1)).symm (π 0) = Fin.last k := by
      apply (π * finRotate (k+1)).injective
      simp [Equiv.Perm.mul_apply, finRotate_last]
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

end MeridianChains
