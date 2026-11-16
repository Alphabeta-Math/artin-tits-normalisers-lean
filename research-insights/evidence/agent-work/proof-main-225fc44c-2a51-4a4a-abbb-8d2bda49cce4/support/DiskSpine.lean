import Preparation

/- Internal construction for Alphabeta's punctured-disk lemma, steps 1.3,
2.1 and the ray trimming of 3.1. We keep the supplied (not necessarily strict)
bounds. A finite sum of displacements replaces choosing a disk; separation
makes all but one displacement vanish. No CW collapse is used here. -/
namespace Planar
noncomputable section
open scoped BigOperators

private def center {k : ℕ} (c : Fin k → ℝ) (i : Fin k) : ℂ := (c i : ℂ)

private theorem center_separated {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) {i j : Fin k} (hij : i ≠ j) :
    2 * ε < ‖center c i - center c j‖ := by
  simpa [center, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    using hs.2 i j hij

private theorem away_other {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) {i j : Fin k} (hij : i ≠ j) {z : ℂ}
    (hz : ‖z - center c i‖ ≤ ε) : ε < ‖z - center c j‖ := by
  have ht : ‖center c i - center c j‖ ≤ ‖z - center c i‖ + ‖z - center c j‖ := by
    simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub (center c i) z (center c j)
  linarith [center_separated hs hij]

private def delta {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (i : Fin k) (z : ℂ) : ℂ :=
  (max 1 (ε / ‖z - center c i‖) - 1) • (z - center c i)

private def push {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  z + t • ∑ i, delta c ε i z

private theorem delta_zero {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hε : 0 < ε) {i : Fin k} {z : ℂ} (hz : ε ≤ ‖z - center c i‖) :
    delta c ε i z = 0 := by
  have hn : 0 < ‖z - center c i‖ := lt_of_lt_of_le hε hz
  simp [delta, max_eq_left ((div_le_one hn).2 hz)]

private theorem push_outside {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hε : 0 < ε) (t : ℝ) {z : ℂ} (hz : ∀ i, ε ≤ ‖z - center c i‖) :
    push c ε t z = z := by
  simp [push, delta_zero hε (hz _)]

private theorem push_inside {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (t : ℝ) {i : Fin k} {z : ℂ}
    (hn : z ≠ center c i) (hz : ‖z - center c i‖ ≤ ε) :
    push c ε t z = center c i +
      ((1-t) + t * (ε / ‖z - center c i‖)) • (z - center c i) := by
  have hp : 0 < ‖z - center c i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hj (j : Fin k) (hji : j ≠ i) : delta c ε j z = 0 :=
    delta_zero hs.1 (away_other hs (Ne.symm hji) hz).le
  have hsum : ∑ j, delta c ε j z = delta c ε i z :=
    Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
  rw [push, hsum, delta, max_eq_right ((one_le_div hp).2 hz)]
  module

private theorem push_inside_norm {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (t : unitInterval) {i : Fin k} {z : ℂ}
    (hn : z ≠ center c i) (hz : ‖z - center c i‖ ≤ ε) :
    ‖push c ε t z - center c i‖ = (1-t.val)*‖z-center c i‖ + t.val*ε := by
  have hp : 0 < ‖z - center c i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ht0 := t.property.1
  have ht1 := t.property.2
  have hε := hs.1
  rw [push_inside hs t hn hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1-t.val) + t.val*(ε/‖z-center c i‖))]
  field_simp

private theorem push_stays {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (t : unitInterval) (z : Complement (fun i => (c i : ℂ))) :
    push c ε t z.val ∉ Set.range (fun i => (c i : ℂ)) := by
  have hn (i : Fin k) : z.val ≠ center c i := by
    intro h; exact z.property ⟨i, h.symm⟩
  by_cases h : ∃ i, ‖z.val - center c i‖ ≤ ε
  · obtain ⟨i,hi⟩ := h
    have hr := push_inside_norm hs t (hn i) hi
    have hp : 0 < ‖z.val-center c i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hn i))
    have hrpos : 0 < ‖push c ε t z.val-center c i‖ := by
      have := t.property.1; have := t.property.2
      nlinarith [hs.1]
    have hrle : ‖push c ε t z.val-center c i‖ ≤ ε := by
      have := t.property.1; have := t.property.2
      nlinarith
    rintro ⟨j,hj⟩
    by_cases hji : j = i
    · subst j; simpa [hj, center] using hrpos
    · have := away_other hs (Ne.symm hji) hrle
      have hh : ε < 0 := by simpa [hj, center] using this
      linarith [hs.1]
  · rw [push_outside hs.1 t (fun i => (lt_of_not_ge (not_exists.mp h i)).le)]
    exact z.property

private theorem push_end_outside {k : ℕ} {c : Fin k → ℝ} {ε : ℝ}
    (hs : Separated c ε) (z : Complement (fun i => (c i : ℂ))) :
    ∀ j, ε ≤ ‖push c ε 1 z.val - center c j‖ := by
  by_cases h : ∃ i, ‖z.val-center c i‖ ≤ ε
  · obtain ⟨i,hi⟩ := h
    have hn : z.val ≠ center c i := by
      intro h; exact z.property ⟨i,h.symm⟩
    have hr : ‖push c ε 1 z.val-center c i‖ = ε := by
      simpa using push_inside_norm hs (1 : unitInterval) hn hi
    intro j
    by_cases hji : j = i
    · subst j; exact hr.ge
    · exact (away_other hs (Ne.symm hji) hr.le).le
  · have hz : ∀ i, ε ≤ ‖z.val-center c i‖ :=
      fun i => (lt_of_not_ge (not_exists.mp h i)).le
    rw [push_outside hs.1 1 hz]
    exact hz

private theorem push_continuous {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) :
    Continuous (fun tz : unitInterval × Complement (fun i => (c i : ℂ)) =>
      push c ε tz.1.val tz.2.val) := by
  have hz : Continuous (fun tz : unitInterval × Complement (fun i => (c i : ℂ)) =>
    tz.2.val) := continuous_subtype_val.comp continuous_snd
  have hsum : Continuous (fun tz : unitInterval × Complement (fun i => (c i : ℂ)) =>
      ∑ i, delta c ε i tz.2.val) := by
    apply continuous_finsetSum
    intro i _
    have hn : ∀ tz : unitInterval × Complement (fun i => (c i : ℂ)),
        ‖tz.2.val-center c i‖ ≠ 0 := by
      intro tz h
      exact tz.2.property ⟨i, (sub_eq_zero.mp (norm_eq_zero.mp h)).symm⟩
    exact ((continuous_const.max (continuous_const.div (hz.sub continuous_const).norm hn)).sub
      continuous_const).smul (hz.sub continuous_const)
  exact hz.add ((continuous_subtype_val.comp continuous_fst).smul hsum)

abbrev DiskExterior {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) :=
  {z : ℂ // ∀ i, ε ≤ ‖z-center c i‖}

-- The radial stage of step 1.3, with its actual homotopy.
def diskExteriorEquiv {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (hs : Separated c ε) :
    ContinuousMap.HomotopyEquiv (Complement (fun i => (c i : ℂ))) (DiskExterior c ε) := by
  let r : C(Complement (fun i => (c i : ℂ)), DiskExterior c ε) :=
    ⟨fun z => ⟨push c ε 1 z.val, push_end_outside hs z⟩,
      ((push_continuous c ε).comp ((continuous_const : Continuous (fun _ : Complement (fun i => (c i : ℂ)) => (1:unitInterval))).prodMk continuous_id)).subtype_mk _⟩
  have hj : ∀ z : DiskExterior c ε, z.val ∉ Set.range (fun i => (c i : ℂ)) := by
    intro z
    rintro ⟨i,hi⟩
    have h := z.property i
    simp [← hi, center] at h
    linarith [hs.1]
  let j : C(DiskExterior c ε, Complement (fun i => (c i : ℂ))) :=
    ⟨fun z => ⟨z.val, hj z⟩, continuous_subtype_val.subtype_mk hj⟩
  refine { toFun := r, invFun := j, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{
      toFun := fun tz => ⟨push c ε (1-tz.1.val) tz.2.val,
        push_stays hs ⟨1-tz.1.val, by constructor <;> linarith [tz.1.property.1, tz.1.property.2]⟩ tz.2⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      have hrev : Continuous (fun tz : unitInterval × Complement (fun i => (c i : ℂ)) =>
          (⟨1-tz.1.val, by constructor <;> linarith [tz.1.property.1,tz.1.property.2]⟩ : unitInterval)) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).subtype_mk _
      exact (push_continuous c ε).comp (hrev.prodMk continuous_snd)
    · intro z; apply Subtype.ext; simp [r,j]
    · intro z; apply Subtype.ext; simp [push]
  · have h : r.comp j = ContinuousMap.id _ := by
      ext z
      exact push_outside hs.1 1 z.property
    rw [h]

#print axioms diskExteriorEquiv

private theorem norm_center_sq {k : ℕ} (c : Fin k → ℝ) (i : Fin k) (z : ℂ) :
    ‖z-center c i‖^2 = (z.re-c i)^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, center, pow_two]

-- Step 2.1: the inequalities defining the actual disk exterior, not a new
-- abstract deformation-retract hypothesis.
def exteriorCoordinates {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) (hε : 0 < ε) :
    DiskExterior c ε ≃ₜ Exterior (diskHeight c ε) := by
  have he (z : ℂ) : (∀ i, ε ≤ ‖z-center c i‖) ↔
      diskHeight c ε z.re ≤ |z.im| := by
    rw [(diskHeightData c ε).2.2]
    apply forall_congr'
    intro i
    rw [← norm_center_sq]
    exact (sq_le_sq₀ hε.le (norm_nonneg _)).symm
  refine {
    toFun := fun z => ⟨(z.val.re,z.val.im), (he z.val).mp z.property⟩
    invFun := fun z => ⟨Complex.equivRealProd.symm z.val, (he _).mpr ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · simpa using z.property
  · intro z; apply Subtype.ext; exact Complex.equivRealProd.symm_apply_apply z.val
  · intro z; apply Subtype.ext; exact Complex.equivRealProd.apply_symm_apply z.val
  · exact ((Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)).subtype_mk _
  · exact (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem height_left {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hε : 0 < ε) (hb : Bounds c ε a b) {x : ℝ} (hx : x ≤ a) :
    diskHeight c ε x = 0 := by
  apply le_antisymm _ ((diskHeightData c ε).2.1 x)
  have h : ∀ i, ε^2 ≤ (x-c i)^2 + (0:ℝ)^2 := by
    intro i
    have := (hb.2 i).1
    have hn : ε ≤ c i-x := by linarith
    nlinarith
  simpa using ((diskHeightData c ε).2.2 x 0).mpr h

private theorem height_right {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hε : 0 < ε) (hb : Bounds c ε a b) {x : ℝ} (hx : b ≤ x) :
    diskHeight c ε x = 0 := by
  apply le_antisymm _ ((diskHeightData c ε).2.1 x)
  have h : ∀ i, ε^2 ≤ (x-c i)^2 + (0:ℝ)^2 := by
    intro i
    have := (hb.2 i).2
    have hn : ε ≤ x-c i := by linarith
    nlinarith
  simpa using ((diskHeightData c ε).2.2 x 0).mpr h

private def trim (a b x : ℝ) : ℝ := max a (min b x)
private theorem trim_left {a b x : ℝ} (hab : a ≤ b) (hx : x ≤ a) :
    trim a b x = a := by simp [trim, min_eq_right (hx.trans hab), max_eq_left hx]
private theorem trim_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    trim a b x = b := by simp [trim, min_eq_left hx, max_eq_right hab]
private theorem trim_middle {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) :
    trim a b x = x := by simp [trim, min_eq_right hx.2, max_eq_right hx.1]
private theorem trim_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    a ≤ trim a b x ∧ trim a b x ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

-- Step 3.1: finite closed pasting on the left ray, middle interval, and
-- right ray. This remains valid if a=b or if k=0.
private theorem trim_continuous {a b : ℝ} (hab : a ≤ b) : Continuous (trim a b) := by
  let s : Fin 3 → Set ℝ := ![Set.Iic a, Set.Icc a b, Set.Ici b]
  apply finiteClosedPasting s (trim a b)
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hxa : x ≤ a
    · exact Set.mem_iUnion.mpr ⟨0,hxa⟩
    · by_cases hbx : b ≤ x
      · exact Set.mem_iUnion.mpr ⟨2,hbx⟩
      · exact Set.mem_iUnion.mpr ⟨1,⟨(lt_of_not_ge hxa).le,(lt_of_not_ge hbx).le⟩⟩
  · intro i; fin_cases i <;> simp [s, isClosed_Iic, isClosed_Icc, isClosed_Ici]
  · intro i; fin_cases i
    · exact continuous_const.continuousOn.congr (fun x hx => trim_left hab hx)
    · exact continuous_id.continuousOn.congr (fun x hx => trim_middle hx)
    · exact continuous_const.continuousOn.congr (fun x hx => trim_right hab hx)

private theorem trim_height {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hε : 0 < ε) (hb : Bounds c ε a b) (t : unitInterval) (x : ℝ) :
    diskHeight c ε (t.val*x + (1-t.val)*trim a b x) = diskHeight c ε x := by
  by_cases hl : x ≤ a
  · rw [trim_left hb.1 hl, height_left hε hb hl]
    apply height_left hε hb
    have := t.property.1; have := t.property.2
    nlinarith
  · by_cases hr : b ≤ x
    · rw [trim_right hb.1 hr, height_right hε hb hr]
      apply height_right hε hb
      have := t.property.1; have := t.property.2
      nlinarith
    · rw [trim_middle ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩]
      congr 1; ring

-- Continuous ray trimming, with the entire homotopy inside the actual graph.
def graphTrimEquiv {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hε : 0 < ε) (hb : Bounds c ε a b) :
    ContinuousMap.HomotopyEquiv (Graph (diskHeight c ε)) (Spine (diskHeight c ε) a b) := by
  let r : C(Graph (diskHeight c ε), Spine (diskHeight c ε) a b) :=
    ⟨fun z => ⟨(trim a b z.val.1,z.val.2), (trim_mem hb.1 _).1,
      (trim_mem hb.1 _).2, by
        have h := trim_height hε hb (0:unitInterval) z.val.1
        change diskHeight c ε (0*z.val.1+(1-0)*trim a b z.val.1) = _ at h
        simp only [zero_mul, sub_zero, one_mul, zero_add] at h
        exact z.property.trans h.symm⟩,
      (((trim_continuous hb.1).comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let j : C(Spine (diskHeight c ε) a b, Graph (diskHeight c ε)) :=
    ⟨fun z => ⟨z.val,z.property.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine { toFun := r, invFun := j, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{
      toFun := fun tz => ⟨(tz.1.val*tz.2.val.1+(1-tz.1.val)*trim a b tz.2.val.1,
        tz.2.val.2), tz.2.property.trans (trim_height hε hb tz.1 tz.2.val.1).symm⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      have ht : Continuous (fun tz : unitInterval × Graph (diskHeight c ε) => tz.1.val) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tz : unitInterval × Graph (diskHeight c ε) => tz.2.val.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have hy : Continuous (fun tz : unitInterval × Graph (diskHeight c ε) => tz.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact ((ht.mul hx).add ((continuous_const.sub ht).mul ((trim_continuous hb.1).comp hx))).prodMk hy
    · intro z; apply Subtype.ext; simp [r,j]
    · intro z; apply Subtype.ext; simp
  · have h : r.comp j = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      change (trim a b z.val.1,z.val.2) = z.val
      exact Prod.ext (trim_middle ⟨z.property.1,z.property.2.1⟩) rfl
    rw [h]

def spineCoordinates {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :
    Spine (diskHeight c ε) a b ≃ₜ CSpine c ε a b where
  toFun z := ⟨Complex.equivRealProd.symm z.val, by simpa using z.property⟩
  invFun z := ⟨(z.val.re,z.val.im),z.property⟩
  left_inv z := by apply Subtype.ext; exact Complex.equivRealProd.apply_symm_apply z.val
  right_inv z := by apply Subtype.ext; exact Complex.equivRealProd.symm_apply_apply z.val
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((Complex.continuous_re.comp continuous_subtype_val).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)).subtype_mk _

#print axioms graphTrimEquiv

private theorem diskExterior_right {k : ℕ} (c : Fin k → ℝ) (ε : ℝ)
    (hs : Separated c ε) (z : DiskExterior c ε) :
    diskExteriorEquiv c ε hs ((diskExteriorEquiv c ε hs).invFun z) = z := by
  apply Subtype.ext
  exact push_outside hs.1 1 z.property

private theorem vertical_right (d : ℝ → ℝ) (hd : Continuous d) (hn : ∀ x, 0 ≤ d x)
    (z : Graph d) : verticalEquiv d hd hn ((verticalEquiv d hd hn).invFun z) = z := by
  apply Subtype.ext
  change (z.val.1, vertical d ⟨z.val, le_of_eq z.property.symm⟩) = z.val
  have h : vertical d ⟨z.val, le_of_eq z.property.symm⟩ = z.val.2 := by
    unfold vertical
    dsimp
    split_ifs with hy
    · have hz := z.property
      rw [abs_of_nonneg hy] at hz
      exact hz.symm
    · have hz := z.property
      rw [abs_of_neg (lt_of_not_ge hy)] at hz
      linarith
  rw [h]

private theorem graphTrim_right {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ)
    (hε : 0 < ε) (hb : Bounds c ε a b) (z : Spine (diskHeight c ε) a b) :
    graphTrimEquiv c ε a b hε hb ((graphTrimEquiv c ε a b hε hb).invFun z) = z := by
  apply Subtype.ext
  exact Prod.ext (trim_middle ⟨z.property.1,z.property.2.1⟩) rfl

private theorem trans_right {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv X Y)
    (f : ContinuousMap.HomotopyEquiv Y Z)
    (he : ∀ y, e (e.invFun y) = y) (hf : ∀ z, f (f.invFun z) = z) :
    ∀ z, (e.trans f) ((e.trans f).invFun z) = z := by
  intro z
  change f (e (e.invFun (f.invFun z))) = z
  rw [he, hf]

-- This is exactly the requested obligation; all three constituent homotopies
-- have been constructed above or are the existing verticalEquiv homotopy.
theorem missingDiskSpineComparison : MissingDiskSpineComparison := by
  intro k c ε a b hs hb
  let e₁ := diskExteriorEquiv c ε hs
  let e₂ := (exteriorCoordinates c ε hs.1).toHomotopyEquiv
  let e₃ := verticalEquiv (diskHeight c ε) (diskHeightData c ε).1
    (diskHeightData c ε).2.1
  let e₄ := graphTrimEquiv c ε a b hs.1 hb
  let e₅ := (spineCoordinates c ε a b).toHomotopyEquiv
  let e := (((e₁.trans e₂).trans e₃).trans e₄).trans e₅
  refine ⟨e, ?_, ?_⟩
  · intro z
    change Complex.equivRealProd.symm (Complex.equivRealProd z.val) = z.val
    exact Complex.equivRealProd.symm_apply_apply z.val
  · apply trans_right _ _
    · apply trans_right _ _
      · apply trans_right _ _
        · apply trans_right _ _
          · exact diskExterior_right c ε hs
          · exact (exteriorCoordinates c ε hs.1).apply_symm_apply
        · exact vertical_right _ _ _
      · exact graphTrim_right c ε a b hs.1 hb
    · exact (spineCoordinates c ε a b).apply_symm_apply

#print axioms missingDiskSpineComparison
end
end Planar
