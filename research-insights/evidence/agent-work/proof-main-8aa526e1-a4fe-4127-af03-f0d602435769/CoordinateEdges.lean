import DominatedLogarithm
noncomputable section
open scoped BigOperators
open MeridianChains

/- Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
These are explicit continuous logarithms and their endpoint increments.
No differentiability of singular simplices, cycle identity, or pairing theorem
is assumed in any edge calculation. -/
namespace DominatedLogarithm

lemma dominant_constant {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (d j : ι)
    (hd : (∑ i ∈ (Finset.univ : Finset ι).erase d, ‖a i‖) < ‖a d‖) :
    if d = j then ‖∑ i ∈ (Finset.univ : Finset ι).erase j, a i‖ < ‖a j‖
    else ‖a j‖ < ‖∑ i ∈ (Finset.univ : Finset ι).erase j, a i‖ := by
  classical
  split_ifs with heq
  · subst j
    exact lt_of_le_of_lt (norm_sum_le _ _) hd
  · let s := (Finset.univ : Finset ι).erase j
    have hds : d ∈ s := by simp [s, heq]
    have hjs : j ∈ (Finset.univ : Finset ι).erase d := by simp [Ne.symm heq]
    have he : a d + ∑ i ∈ s.erase d, a i = ∑ i ∈ s, a i :=
      Finset.add_sum_erase s a hds
    have hnorm : ‖a d‖ ≤ ‖∑ i ∈ s, a i‖ + ∑ i ∈ s.erase d, ‖a i‖ := by
      calc
        ‖a d‖ = ‖(∑ i ∈ s, a i) - ∑ i ∈ s.erase d, a i‖ := by rw [← he]; simp
        _ ≤ ‖∑ i ∈ s, a i‖ + ‖∑ i ∈ s.erase d, a i‖ := norm_sub_le _ _
        _ ≤ _ := by have hb := norm_sum_le (s.erase d) a; linarith
    have hs : (Finset.univ.erase d).erase j = s.erase d := by
      ext i; simp [s, and_comm]
    have hsum := Finset.add_sum_erase (Finset.univ.erase d) (fun i => ‖a i‖) hjs
    rw [hs] at hsum
    dsimp [s] at hnorm
    linarith

lemma coordinate_lift (n : ℕ) (a : Fin (n + 1) → ℂ) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d, ‖a i‖) < ‖a d‖)
    (j : Fin n) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) =
        (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j.succ, a i) +
          a j.succ * phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (if d = j.succ then 1 else 0) := by
  have h := dominant_constant a d j.succ hd
  by_cases hj : d = j.succ
  · simp only [hj, ite_true] at h ⊢
    simpa using winding_lift _ _ h
  · simp only [hj, ite_false] at h ⊢
    simpa using constant_lift _ _ h

lemma weights_two (t : Delta 1) :
    t.weights = Finsupp.single (0 : Fin 2) (t.weights 0) +
      Finsupp.single (1 : Fin 2) (t.weights 1) := by
  ext i
  fin_cases i <;> simp

lemma weights_two_sum (t : Delta 1) : t.weights 0 + t.weights 1 = 1 := by
  simp

lemma cube_edge (n : ℕ) (π : Equiv.Perm (Fin n)) (j k : Fin n) (t : Delta 1) :
    cubeSimplex n π (ArrangementCupEvaluation.edge n j t) k =
      if π.symm k < j then 1 else if π.symm k = j then t.weights 1 else 0 := by
  classical
  let f : Fin 2 → Fin (n + 1) := fun i => ⟨j.val + i.val, by omega⟩
  change (∑ i : Fin (n + 1), if (π.symm k).val < i.val then
    (Convexity.StdSimplex.map f t).weights i else 0) = _
  conv_lhs => rw [Convexity.StdSimplex.weights_map, weights_two t, Finsupp.mapDomain_add]
  have hsplit (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
    split_ifs <;> simp
  simp only [Finsupp.mapDomain_single, Finsupp.add_apply, hsplit, Finset.sum_add_distrib]
  have hs (b : Fin (n + 1)) (w : ℝ) :
      (∑ i : Fin (n + 1), if (π.symm k).val < i.val then
        (Finsupp.single b w) i else 0) =
          if (π.symm k).val < b.val then w else 0 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro i hi hib
      rw [Finsupp.single_eq_of_ne hib]; simp
    · simp
  rw [hs, hs]
  dsimp [f]
  by_cases hlt : π.symm k < j
  · have h1 : (π.symm k).val < j.val + 1 := by omega
    simp [hlt, h1]
  · by_cases heq : π.symm k = j
    · simp [heq]
    · have h1 : ¬ (π.symm k).val < j.val + 1 := by
        have hne : (π.symm k).val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      simp [hlt, heq, h1]

lemma phase_cube_edge (n : ℕ) (π : Equiv.Perm (Fin n)) (j k : Fin n) (t : Delta 1) :
    phase (cubeSimplex n π (ArrangementCupEvaluation.edge n j t) k) =
      if k = π j then phase (t.weights 1) else 1 := by
  rw [cube_edge]
  by_cases hk : k = π j
  · subst k; simp
  · have hne : π.symm k ≠ j := by intro h; apply hk; simpa using congrArg π h
    simp only [hk, ite_false, hne]
    split_ifs <;> simp

lemma phases_cube_edge (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin n)
    (i : Fin (n + 1)) (t : Delta 1) :
    phases (cubeSimplex n π (ArrangementCupEvaluation.edge n j t)) i =
      if i = (π j).succ then phase (t.weights 1) else 1 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [phases, Ne.symm (Fin.succ_ne_zero (π j))]
  · simpa [phases] using phase_cube_edge n π j k t

lemma sum_phases_edge (n : ℕ) (π : Equiv.Perm (Fin n)) (j : Fin n)
    (a : Fin (n + 1) → ℂ) (t : Delta 1) :
    (∑ i, a i * phases (cubeSimplex n π (ArrangementCupEvaluation.edge n j t)) i) =
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase (π j).succ, a i) +
        a (π j).succ * phase (t.weights 1) := by
  simp_rw [phases_cube_edge]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (π j).succ)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  · simp

end DominatedLogarithm
