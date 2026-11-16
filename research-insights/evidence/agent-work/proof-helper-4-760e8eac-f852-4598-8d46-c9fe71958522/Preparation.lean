import Obligations

/- Internal proof preparation for the accepted endpoint. No missing geometric
   assertion is installed as a theorem. Alphabeta step 1.3 chooses a common
   radius; the finite minimum below includes a dummy value, so the construction
   also works when there are zero or one punctures. Step 3.1's finite bounds
   are chosen by a sum, without reindexing the punctures in increasing order. -/
namespace Planar

theorem exists_separated_bounds {k : ℕ} (c : Fin k → ℝ)
    (hc : Function.Injective c) :
    ∃ ε a b : ℝ, Separated c ε ∧ Bounds c ε a b := by
  classical
  let f : Option (Fin k × Fin k) → ℝ := fun v =>
    match v with
    | none => 1
    | some (i,j) => if i = j then 1 else |c i - c j| / 4
  have hf (v : Option (Fin k × Fin k)) : 0 < f v := by
    cases v with
    | none => norm_num [f]
    | some v =>
      rcases v with ⟨i,j⟩
      dsimp [f]
      split_ifs with hij
      · norm_num
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (hc.ne hij))) (by norm_num)
  let ε := Finset.univ.inf' (show (Finset.univ : Finset (Option (Fin k × Fin k))).Nonempty
    from ⟨none, Finset.mem_univ _⟩) f
  have hε : 0 < ε := by
    dsimp [ε]
    exact (Finset.lt_inf'_iff _).2 (fun v _ => hf v)
  have hsep : Separated c ε := by
    refine ⟨hε, ?_⟩
    intro i j hij
    have hle : ε ≤ f (some (i,j)) := by
      exact Finset.inf'_le f (Finset.mem_univ (some (i,j)))
    simp only [f, if_neg hij] at hle
    have hp : 0 < |c i - c j| := abs_pos.mpr (sub_ne_zero.mpr (hc.ne hij))
    linarith
  let M : ℝ := 1 + ∑ i : Fin k, (|c i| + ε)
  have hM (i : Fin k) : |c i| + ε < M := by
    have hi : |c i| + ε ≤ ∑ j : Fin k, (|c j| + ε) :=
      Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg _) hε.le)
        (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hM0 : 0 < M := by
    have hn : 0 ≤ ∑ i : Fin k, (|c i| + ε) :=
      Finset.sum_nonneg (fun i _ => add_nonneg (abs_nonneg _) hε.le)
    dsimp [M]
    linarith
  refine ⟨ε, -M, M, hsep, ?_⟩
  refine ⟨by linarith, ?_⟩
  intro i
  have hi := hM i
  have ha := neg_abs_le (c i)
  have hb := le_abs_self (c i)
  constructor <;> linarith

-- Step 1.3: the strict separation proves the endpoint's CLOSED-radius
-- isolation statement, including the boundary of every selected disk.
theorem separated_isolates {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hsep : Separated c ε) (i : Fin k) :
    ∀ z : ℂ, ‖z - Complex.ofReal (c i)‖ ≤ ε →
      ∀ j, z = Complex.ofReal (c j) → j = i := by
  intro z hz j hj
  subst z
  by_contra hji
  have hgt := hsep.2 j i hji
  have heq : ‖Complex.ofReal (c j) - Complex.ofReal (c i)‖ = |c j - c i| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq] at hz
  linarith [hsep.1]

#print axioms exists_separated_bounds
#print axioms separated_isolates
end Planar
