-- Alphabeta Math, Research insight 01, Argument and next steps, step 2; D-circle-generator.
-- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
let P : Complex := 2 * (Real.pi : Complex) * Complex.I
let line : Complex → Complex → ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex :=
  fun u v => ⟨fun t => u + (v-u) * (t.weights 1 : Complex), by fun_prop⟩
have hline (u v : Complex) : a.val (edge (line u v)) = beta v - beta u := by
  simpa [line] using edge_eval (line u v)
have hpositive : edge (line 0 P) = positiveCircle := by
  apply (TopCat.toSSetObjEquiv Cstar _).injective
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  simp [edge, line, e, expf, P, positiveCircle, circleMap]
  rfl
-- Step 2, positive-circle normalization: its zero value kills the
-- primitive increment across one exponential period.
have hperiod0 : beta P = beta 0 := by
  have h := hline 0 P
  rw [hpositive, ha] at h
  exact (sub_eq_zero.mp h.symm)
-- Translated straight edges have the same exponential image, so their
-- primitive increments agree. The increment is therefore zero everywhere.
have hperiod : Function.Periodic beta P := by
  intro z
  have heq : edge (line P (z+P)) = edge (line 0 z) := by
    apply (TopCat.toSSetObjEquiv Cstar _).injective
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    change Complex.exp (P + (z+P-P) * (t.weights 1 : Complex)) =
      Complex.exp (0 + (z-0) * (t.weights 1 : Complex))
    simp [Complex.exp_add, P, Complex.exp_two_pi_mul_I]
  have h := congrArg a.val heq
  rw [hline, hline, hperiod0] at h
  exact (sub_left_inj).mp h
have hfiber (u v : Complex) (h : Complex.exp u = Complex.exp v) : beta u = beta v := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  change u = v + (n : Complex) * P at hn
  rw [hn]
  exact hperiod.int_mul n v
