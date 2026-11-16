import CollapseTools

/- Internal finite semicircle geometry for Alphabeta 3.1. No CW theorem is
   assumed: these facts describe the actual diskHeight and bounded spine. -/
namespace Planar

 theorem diskHeight_eq_on_interval {k : ℕ} {c : Fin k → ℝ} {ε x : ℝ}
    (hs : Separated c ε) (i : Fin k) (hx : x ∈ Set.Icc (c i - ε) (c i + ε)) :
    diskHeight c ε x = Real.sqrt (ε^2 - (x - c i)^2) := by
  have hi : |x - c i| ≤ ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hj (j : Fin k) (hji : j ≠ i) : Real.sqrt (ε^2 - (x - c j)^2) = 0 := by
    have hsep := hs.2 i j (Ne.symm hji)
    have htri := abs_sub_le (c i) x (c j)
    rw [abs_sub_comm (c i) x] at htri
    have habs : ε < |x - c j| := by linarith
    apply Real.sqrt_eq_zero_of_nonpos
    nlinarith [sq_abs (x - c j), hs.1]
  apply le_antisymm
  · change (Finset.univ : Finset (Option (Fin k))).sup'
      (show (Finset.univ : Finset (Option (Fin k))).Nonempty from
        ⟨none, Finset.mem_univ _⟩)
      (fun j : Option (Fin k) => j.elim 0
        (fun j => Real.sqrt (ε^2 - (x - c j)^2))) ≤ _
    rw [Finset.sup'_le_iff]
    intro j _
    cases j with
    | none => exact Real.sqrt_nonneg _
    | some j =>
      dsimp
      by_cases hji : j = i
      · subst j; exact le_rfl
      · rw [hj j hji]
        exact Real.sqrt_nonneg _
  · exact Finset.le_sup' (fun j : Option (Fin k) =>
      j.elim 0 (fun j => Real.sqrt (ε^2 - (x - c j)^2))) (Finset.mem_univ (some i))

 theorem diskHeight_positive_iff {k : ℕ} (c : Fin k → ℝ) {ε x : ℝ}
    (hε : 0 < ε) : 0 < diskHeight c ε x ↔ ∃ i, c i - ε < x ∧ x < c i + ε := by
  have h := (diskHeightData c ε).2.2 x 0
  simp only [abs_zero, sq, zero_mul, add_zero] at h
  constructor
  · intro hp
    have hn : ¬ ∀ i, ε * ε ≤ (x - c i) * (x - c i) := by
      intro hn; exact (not_le_of_gt hp) (h.mpr hn)
    push_neg at hn
    obtain ⟨i, hi⟩ := hn
    refine ⟨i, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨i, hil, hir⟩
    by_contra hn
    have hx := h.mp (le_of_not_gt hn) i
    have hprod : 0 < (x - (c i - ε)) * (c i + ε - x) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

 theorem diskHeight_endpoint {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (i : Fin k) :
    diskHeight c ε (c i - ε) = 0 ∧ diskHeight c ε (c i + ε) = 0 := by
  constructor
  · rw [diskHeight_eq_on_interval hs i ⟨le_rfl, by linarith [hs.1]⟩]
    convert Real.sqrt_zero using 1 <;> congr 1 <;> ring
  · rw [diskHeight_eq_on_interval hs i ⟨by linarith [hs.1], le_rfl⟩]
    convert Real.sqrt_zero using 1 <;> congr 1 <;> ring

noncomputable def lowerSpinePoint {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hab : a ≤ b) (x : ℝ) : CSpine c ε a b :=
  let y := max a (min b x)
  ⟨⟨y, -diskHeight c ε y⟩,
    le_max_left _ _, max_le hab (min_le_left _ _),
    by simp [abs_of_nonneg ((diskHeightData c ε).2.1 y)]⟩

 theorem continuous_lowerSpinePoint {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (hab : a ≤ b) :
    Continuous (lowerSpinePoint c ε a b hab) := by
  apply Continuous.subtype_mk
  have hx : Continuous (fun x : ℝ => max a (min b x)) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (hx.prodMk (((diskHeightData c ε).1.comp hx).neg))

 theorem lowerSpinePoint_mem_tree {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hab : a ≤ b) (x : ℝ) : lowerSpinePoint c ε a b hab x ∈ CTree c ε a b := rfl

 theorem lowerSpinePoint_val {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hab : a ≤ b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (lowerSpinePoint c ε a b hab x).val = ⟨x, -diskHeight c ε x⟩ := by
  simp [lowerSpinePoint, min_eq_right hx.2, max_eq_right hx.1]

 theorem lowerSpinePoint_retract {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hab : a ≤ b) (z : CSpine c ε a b) (hz : z ∈ CTree c ε a b) :
    lowerSpinePoint c ε a b hab z.val.re = z := by
  apply Subtype.ext
  rw [lowerSpinePoint_val c ε a b hab ⟨z.property.1, z.property.2.1⟩]
  apply Complex.ext
  · rfl
  · exact hz.symm

/- A concrete finite closed cover, including all endpoints. Distinct upper
   pieces are disjoint because the supplied separation is strict. -/
def upperSpinePiece {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (i : Fin k) :
    Set (CSpine c ε a b) :=
  {z | 0 ≤ z.val.im ∧ c i - ε ≤ z.val.re ∧ z.val.re ≤ c i + ε}

 theorem upperSpinePiece_closed {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (i : Fin k) :
    IsClosed (upperSpinePiece c ε a b i) := by
  exact (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)).inter
    ((isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
      (isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const))

 theorem spine_closed_cover {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hs : Separated c ε) (z : CSpine c ε a b) :
    z ∈ CTree c ε a b ∨ ∃ i, z ∈ upperSpinePiece c ε a b i := by
  by_cases ht : z ∈ CTree c ε a b
  · exact Or.inl ht
  · right
    have hy : 0 < z.val.im := by
      have h := z.property.2.2
      rw [abs_eq ((diskHeightData c ε).2.1 z.val.re)] at h
      rcases h with h | h
      · have hn := (diskHeightData c ε).2.1 z.val.re
        have hne : z.val.im ≠ 0 := by
          intro h0
          apply ht
          change z.val.im = -diskHeight c ε z.val.re
          rw [h0] at h ⊢
          simp [← h]
        exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
      · exact False.elim (ht h)
    have hd : 0 < diskHeight c ε z.val.re := by
      rw [← z.property.2.2, abs_of_pos hy]
      exact hy
    obtain ⟨i, hil, hir⟩ := (diskHeight_positive_iff c hs.1).mp hd
    exact ⟨i, hy.le, hil.le, hir.le⟩

 theorem upperSpinePiece_disjoint {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (upperSpinePiece c ε a b i) (upperSpinePiece c ε a b j) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  change 0 ≤ z.val.im ∧ c i - ε ≤ z.val.re ∧ z.val.re ≤ c i + ε at hi
  change 0 ≤ z.val.im ∧ c j - ε ≤ z.val.re ∧ z.val.re ≤ c j + ε at hj
  have hsep := hs.2 i j hij
  have habs : |c i - c j| ≤ 2 * ε := abs_le.mpr ⟨by linarith [hj.2.1, hi.2.2],
    by linarith [hi.2.1, hj.2.2]⟩
  exact (not_le_of_gt hsep) habs

/- The upper edge uses its real coordinate as parameter. It runs from
   right to left. The counterclockwise round meridian later differs from
   this parameterization by (1-cos(2πt))/2 on its upper half. -/
noncomputable def upperSpinePoint {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    CSpine c ε a b := by
  let x := c i + ε - 2 * ε * u.val
  have hx : x ∈ Set.Icc (c i - ε) (c i + ε) := by
    constructor <;> dsimp [x] <;> nlinarith [u.property.1, u.property.2, hs.1]
  refine ⟨⟨x, Real.sqrt (ε^2 - (x - c i)^2)⟩,
    (hb.2 i).1.trans hx.1, hx.2.trans (hb.2 i).2, ?_⟩
  change |Real.sqrt (ε^2 - (x - c i)^2)| = diskHeight c ε x
  rw [abs_of_nonneg (Real.sqrt_nonneg _), diskHeight_eq_on_interval hs i hx]

 theorem continuous_upperSpinePoint {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Continuous (upperSpinePoint hs hb i) := by
  apply Continuous.subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((show Continuous (fun u : unitInterval => c i + ε - 2 * ε * u.val) by fun_prop).prodMk
      (show Continuous (fun u : unitInterval => Real.sqrt
        (ε^2 - (c i + ε - 2 * ε * u.val - c i)^2)) by fun_prop))

 theorem upperSpinePoint_injective {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Function.Injective (upperSpinePoint hs hb i) := by
  intro u v huv
  have he := congrArg (fun z : CSpine c ε a b => z.val.re) huv
  change c i + ε - 2 * ε * u.val = c i + ε - 2 * ε * v.val at he
  apply Subtype.ext
  nlinarith [hs.1]

 theorem upperSpinePoint_range {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Set.range (upperSpinePoint hs hb i) = upperSpinePiece c ε a b i := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    change 0 ≤ Real.sqrt _ ∧ c i - ε ≤ c i + ε - 2 * ε * u.val ∧
      c i + ε - 2 * ε * u.val ≤ c i + ε
    refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩ <;> nlinarith [u.property.1, u.property.2, hs.1]
  · intro hz
    change 0 ≤ z.val.im ∧ c i - ε ≤ z.val.re ∧ z.val.re ≤ c i + ε at hz
    let u : unitInterval := ⟨(c i + ε - z.val.re) / (2 * ε), by
      constructor
      · exact div_nonneg (by linarith [hz.2.2]) (by linarith [hs.1])
      · apply (div_le_one (by linarith [hs.1])).mpr
        linarith [hz.2.1]⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply Complex.ext
    · change c i + ε - 2 * ε * ((c i + ε - z.val.re) / (2 * ε)) = z.val.re
      field_simp [ne_of_gt hs.1]
      <;> ring
    · have hre : c i + ε - 2 * ε * u.val = z.val.re := by
        dsimp [u]
        field_simp [ne_of_gt hs.1]
        <;> ring
      change Real.sqrt (ε^2 - (c i + ε - 2 * ε * u.val - c i)^2) = z.val.im
      rw [hre, ← diskHeight_eq_on_interval hs i hz.2,
        ← z.property.2.2, abs_of_nonneg hz.1]

 theorem upperSpinePiece_inter_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (i : Fin k) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) (ht : z ∈ CTree c ε a b) :
    z.val.re = c i - ε ∨ z.val.re = c i + ε := by
  change 0 ≤ z.val.im ∧ c i - ε ≤ z.val.re ∧ z.val.re ≤ c i + ε at hz
  change z.val.im = -diskHeight c ε z.val.re at ht
  have hd0 : diskHeight c ε z.val.re = 0 := by
    have hn := (diskHeightData c ε).2.1 z.val.re
    linarith [hz.1]
  have hs0 : Real.sqrt (ε^2 - (z.val.re - c i)^2) = 0 := by
    rw [← diskHeight_eq_on_interval hs i hz.2, hd0]
  have hh := Real.sqrt_eq_zero'.mp hs0
  have ha : 0 ≤ (z.val.re - (c i - ε)) * (c i + ε - z.val.re) :=
    mul_nonneg (by linarith [hz.2.1]) (by linarith [hz.2.2])
  by_cases he : z.val.re = c i - ε
  · exact Or.inl he
  · right
    have hp : 0 < z.val.re - (c i - ε) := by
      have : c i - ε < z.val.re := lt_of_le_of_ne hz.2.1 (Ne.symm he)
      linarith
    by_contra hn
    have hp' : 0 < c i + ε - z.val.re := by
      have : z.val.re < c i + ε := lt_of_le_of_ne hz.2.2 hn
      linarith
    have := mul_pos hp hp'
    nlinarith

theorem upperSpinePoint_zero {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    upperSpinePoint hs hb i 0 = lowerSpinePoint c ε a b hb.1 (c i + ε) := by
  apply Subtype.ext
  rw [lowerSpinePoint_val c ε a b hb.1 ⟨by linarith [(hb.2 i).1, hs.1], (hb.2 i).2⟩]
  apply Complex.ext
  · simp [upperSpinePoint]
  · change Real.sqrt (ε^2 - (c i + ε - 2 * ε * (0 : ℝ) - c i)^2) =
      -diskHeight c ε (c i + ε)
    rw [(diskHeight_endpoint hs i).2]
    have he : ε^2 - (c i + ε - 2 * ε * (0 : ℝ) - c i)^2 = 0 := by ring
    rw [he]
    simp

 theorem upperSpinePoint_one {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    upperSpinePoint hs hb i 1 = lowerSpinePoint c ε a b hb.1 (c i - ε) := by
  apply Subtype.ext
  rw [lowerSpinePoint_val c ε a b hb.1 ⟨(hb.2 i).1, by linarith [(hb.2 i).2, hs.1]⟩]
  apply Complex.ext
  · change c i + ε - 2 * ε * (1 : ℝ) = c i - ε
    ring
  · change Real.sqrt (ε^2 - (c i + ε - 2 * ε * (1 : ℝ) - c i)^2) =
      -diskHeight c ε (c i - ε)
    rw [(diskHeight_endpoint hs i).1]
    have he : ε^2 - (c i + ε - 2 * ε * (1 : ℝ) - c i)^2 = 0 := by ring
    rw [he]
    simp

noncomputable def upperSpinePath {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    Path (lowerSpinePoint c ε a b hb.1 (c i + ε))
      (lowerSpinePoint c ε a b hb.1 (c i - ε)) where
  toFun := upperSpinePoint hs hb i
  continuous_toFun := continuous_upperSpinePoint hs hb i
  source' := upperSpinePoint_zero hs hb i
  target' := upperSpinePoint_one hs hb i

noncomputable def upperSpineParameter {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (i : Fin k) :
    C(CSpine c ε a b, unitInterval) where
  toFun z := ⟨max 0 (min 1 ((c i + ε - z.val.re) / (2 * ε))),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  continuous_toFun := by fun_prop

 theorem upperSpineParameter_point {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    upperSpineParameter c ε a b i (upperSpinePoint hs hb i u) = u := by
  apply Subtype.ext
  change max 0 (min 1 ((c i + ε - (c i + ε - 2 * ε * u.val)) / (2 * ε))) = u.val
  have he : (c i + ε - (c i + ε - 2 * ε * u.val)) / (2 * ε) = u.val := by
    field_simp [ne_of_gt hs.1]
    <;> ring
  rw [he, min_eq_right u.property.2, max_eq_right u.property.1]

 theorem upperSpinePoint_parameter {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) :
    upperSpinePoint hs hb i (upperSpineParameter c ε a b i z) = z := by
  obtain ⟨u, rfl⟩ := (upperSpinePoint_range hs hb i).symm ▸ hz
  rw [upperSpineParameter_point hs hb i u]

#print axioms upperSpinePoint_parameter
#print axioms upperSpinePoint_range
#print axioms upperSpinePiece_inter_tree
#print axioms diskHeight_eq_on_interval
#print axioms spine_closed_cover
#print axioms upperSpinePiece_disjoint
end Planar
