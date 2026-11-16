import SpineWedge
namespace Planar

/- Alphabeta 5.1, using the specified start at the positive real radius.
   The upper semicircle travels right to left; the lower half is collapsed. -/
 theorem lineMeridian_re {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (i : Fin k) (t : unitInterval) :
    (meridianValue (fun j => Complex.ofReal (c j)) i ε t).re =
      c i + ε * Real.cos (2 * Real.pi * t.val) := by
  simp only [meridianValue, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]

 theorem lineMeridian_im {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (i : Fin k) (t : unitInterval) :
    (meridianValue (fun j => Complex.ofReal (c j)) i ε t).im =
      ε * Real.sin (2 * Real.pi * t.val) := by
  simp only [meridianValue, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, zero_add, add_zero, Complex.exp_ofReal_mul_I_im]

 theorem lineMeridian_interval {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (i : Fin k) (t : unitInterval) :
    (meridianValue (fun j => Complex.ofReal (c j)) i ε t).re ∈
      Set.Icc (c i - ε) (c i + ε) := by
  rw [lineMeridian_re]
  constructor <;> nlinarith [Real.neg_one_le_cos (2 * Real.pi * t.val),
    Real.cos_le_one (2 * Real.pi * t.val), hs.1]

noncomputable def spineRoundPoint {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (t : unitInterval) :
    CSpine c ε a b := by
  have hx := lineMeridian_interval hs i t
  refine ⟨meridianValue (fun j => Complex.ofReal (c j)) i ε t,
    (hb.2 i).1.trans hx.1, hx.2.trans (hb.2 i).2, ?_⟩
  rw [diskHeight_eq_on_interval hs i hx, lineMeridian_re, lineMeridian_im]
  have he : ε^2 - (c i + ε * Real.cos (2 * Real.pi * t.val) - c i)^2 =
      (ε * Real.sin (2 * Real.pi * t.val))^2 := by
    have ht := congrArg (fun r : ℝ => ε^2 * r)
      (Real.sin_sq_add_cos_sq (2 * Real.pi * t.val))
    nlinarith
  rw [he,Real.sqrt_sq_eq_abs]

 theorem continuous_spineRoundPoint {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Continuous (spineRoundPoint hs hb i) := by
  apply Continuous.subtype_mk
  change Continuous (meridianValue (fun j => Complex.ofReal (c j)) i ε)
  unfold meridianValue
  fun_prop

 theorem spineRoundPoint_zero {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    spineRoundPoint hs hb i 0 = lowerSpinePoint c ε a b hb.1 (c i + ε) := by
  apply Subtype.ext
  rw [lowerSpinePoint_val c ε a b hb.1
    ⟨by linarith [(hb.2 i).1, hs.1], (hb.2 i).2⟩, (diskHeight_endpoint hs i).2]
  apply Complex.ext <;> simp [spineRoundPoint, meridianValue]

 theorem spineRoundPoint_one {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    spineRoundPoint hs hb i 1 = lowerSpinePoint c ε a b hb.1 (c i + ε) := by
  apply Subtype.ext
  rw [lowerSpinePoint_val c ε a b hb.1
    ⟨by linarith [(hb.2 i).1, hs.1], (hb.2 i).2⟩, (diskHeight_endpoint hs i).2]
  change meridianValue (fun j => Complex.ofReal (c j)) i ε 1 = _
  simp [meridianValue, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  apply Complex.ext <;> simp

noncomputable def spineRoundPath {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Path (lowerSpinePoint c ε a b hb.1 (c i + ε))
      (lowerSpinePoint c ε a b hb.1 (c i + ε)) where
  toFun := spineRoundPoint hs hb i
  continuous_toFun := continuous_spineRoundPoint hs hb i
  source' := spineRoundPoint_zero hs hb i
  target' := spineRoundPoint_one hs hb i

noncomputable def roundUpperPhase : C(unitInterval, unitInterval) where
  toFun t := ⟨(1 - Real.cos (2 * Real.pi * min t.val (1/2))) / 2, by
    constructor <;> nlinarith [Real.neg_one_le_cos (2 * Real.pi * min t.val (1/2)),
      Real.cos_le_one (2 * Real.pi * min t.val (1/2))]⟩
  continuous_toFun := by fun_prop

 theorem roundUpperPhase_zero : roundUpperPhase 0 = 0 := by
  apply Subtype.ext
  norm_num [roundUpperPhase]

 theorem roundUpperPhase_one : roundUpperPhase 1 = 1 := by
  apply Subtype.ext
  norm_num [roundUpperPhase]
  rw [show 2 * Real.pi * (1/2) = Real.pi by ring]
  simp

 theorem spineRoundPoint_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (t : unitInterval)
    (ht : t.val ≤ 1/2) :
    spineRoundPoint hs hb i t = upperSpinePoint hs hb i (roundUpperPhase t) := by
  have hz : spineRoundPoint hs hb i t ∈ upperSpinePiece c ε a b i := by
    change 0 ≤ (meridianValue (fun j => Complex.ofReal (c j)) i ε t).im ∧ _
    rw [lineMeridian_im]
    refine ⟨mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_),
      lineMeridian_interval hs i t⟩
    · exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) t.property.1
    · nlinarith [Real.pi_pos]
  have hrec := upperSpinePoint_parameter hs hb i _ hz
  have hparam : upperSpineParameter c ε a b i (spineRoundPoint hs hb i t) = roundUpperPhase t := by
    have hmem := (upperSpinePoint_range hs hb i).symm ▸ hz
    obtain ⟨u,hu⟩ := hmem
    have hre := congrArg (fun z : CSpine c ε a b => z.val.re) hu
    change c i + ε - 2 * ε * u.val =
      (meridianValue (fun j => Complex.ofReal (c j)) i ε t).re at hre
    rw [lineMeridian_re] at hre
    rw [← hu, upperSpineParameter_point hs hb i u]
    apply Subtype.ext
    change u.val = (1 - Real.cos (2 * Real.pi * min t.val (1/2))) / 2
    rw [min_eq_left ht]
    nlinarith [hs.1]
  rw [hparam] at hrec
  exact hrec.symm

 theorem spineRoundPoint_lower {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (t : unitInterval)
    (ht : 1/2 ≤ t.val) : spineRoundPoint hs hb i t ∈ CTree c ε a b := by
  have hsin : Real.sin (2 * Real.pi * t.val) ≤ 0 := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi
      (x := 2 * Real.pi * t.val - Real.pi)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, t.property.2])
    rw [Real.sin_sub_pi] at h
    linarith
  have him : (spineRoundPoint hs hb i t).val.im ≤ 0 := by
    change (meridianValue (fun j => Complex.ofReal (c j)) i ε t).im ≤ 0
    rw [lineMeridian_im]
    exact mul_nonpos_of_nonneg_of_nonpos hs.1.le hsin
  have he := (spineRoundPoint hs hb i t).property.2.2
  rw [abs_of_nonpos him] at he
  change (spineRoundPoint hs hb i t).val.im = -diskHeight c ε _
  linarith

#print axioms spineRoundPath
end Planar
