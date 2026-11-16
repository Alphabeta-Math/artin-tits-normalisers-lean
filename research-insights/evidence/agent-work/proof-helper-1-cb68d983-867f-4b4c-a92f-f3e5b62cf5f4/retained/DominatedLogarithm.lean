import MeridianChains
import CupEvaluation

/- Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
The report invokes the classical comparison. Here we prove the required periods
by explicit continuous logarithm lifts, replacing differential-form integration
on arbitrary, possibly nonsmooth, continuous singular simplices. -/
noncomputable section
open scoped BigOperators
open MeridianChains

namespace DominatedLogarithm

lemma phase_mul_neg (t : ℝ) : phase t * phase (-t) = 1 := by
  rw [phase, phase, ← Complex.exp_add]
  calc
    _ = Complex.exp (0 : ℂ) := by congr 1; push_cast; ring
    _ = 1 := Complex.exp_zero

lemma phase_neg_one : phase (-1) = 1 := by
  have h := phase_mul_neg 1
  simpa using h

lemma small_slit (q : ℂ) (hq : ‖q‖ < 1) (t : ℝ) :
    1 + q * phase t ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one
  simpa using hq

lemma ratio_small (c a : ℂ) (h : ‖c‖ < ‖a‖) : a ≠ 0 ∧ ‖c / a‖ < 1 := by
  have ha : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) h
  exact ⟨norm_pos_iff.mp ha, by rw [norm_div]; exact (div_lt_one ha).mpr h⟩

lemma winding_lift (c a : ℂ) (h : ‖c‖ < ‖a‖) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = c + a * phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
          2 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨ha, hq⟩ := ratio_small c a h
  let L : C(Delta 1, ℂ) :=
    ⟨fun t => Complex.log a +
      ((2 * Real.pi * t.weights (1 : Fin 2) : ℝ) : ℂ) * Complex.I +
      Complex.log (1 + (c / a) * phase (-t.weights (1 : Fin 2))), by
        apply Continuous.add
        · fun_prop
        · apply Continuous.clog
          · unfold phase; fun_prop
          · intro t; exact small_slit (c / a) hq _⟩
  refine ⟨L, ?_, ?_⟩
  · intro t
    dsimp [L]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log ha,
      Complex.exp_log (Complex.slitPlane_ne_zero (small_slit (c / a) hq _))]
    change a * phase (t.weights (1 : Fin 2)) *
      (1 + c / a * phase (-t.weights (1 : Fin 2))) = _
    calc
      _ = a * phase (t.weights (1 : Fin 2)) +
          (a * (c / a)) * (phase (t.weights (1 : Fin 2)) *
            phase (-t.weights (1 : Fin 2))) := by ring
      _ = _ := by rw [phase_mul_neg, mul_one, mul_div_cancel₀ c ha]; ring
  · simp [L, phase_neg_one]

lemma constant_lift (c a : ℂ) (h : ‖a‖ < ‖c‖) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = c + a * phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) = 0 := by
  obtain ⟨hc, hq⟩ := ratio_small a c h
  let L : C(Delta 1, ℂ) :=
    ⟨fun t => Complex.log c +
      Complex.log (1 + (a / c) * phase (t.weights (1 : Fin 2))), by
        apply continuous_const.add
        apply Continuous.clog
        · unfold phase; fun_prop
        · intro t; exact small_slit (a / c) hq _⟩
  refine ⟨L, ?_, ?_⟩
  · intro t
    dsimp [L]
    rw [Complex.exp_add, Complex.exp_log hc,
      Complex.exp_log (Complex.slitPlane_ne_zero (small_slit (a / c) hq _))]
    field_simp
  · simp [L]

theorem dominated_logarithm (c a : ℂ) (h : ‖c‖ < ‖a‖ ∨ ‖a‖ < ‖c‖) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = c + a * phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
          if ‖c‖ < ‖a‖ then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
  rcases h with h | h
  · simpa [h] using winding_lift c a h
  · simpa [not_lt_of_gt h] using constant_lift c a h

end DominatedLogarithm
