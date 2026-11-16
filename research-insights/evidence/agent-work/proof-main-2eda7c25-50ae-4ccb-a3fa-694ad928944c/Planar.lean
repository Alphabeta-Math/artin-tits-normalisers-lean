import Mathlib

/- New local proof fragments inspired by Alphabeta steps 1.2 and 2.1.
   Mathlib is Apache-2.0, revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
   This file does not assume or assert the punctured-plane comparison. -/

namespace Planar

abbrev Exterior (d : ℝ → ℝ) := {z : ℝ × ℝ // d z.1 ≤ |z.2|}
abbrev Graph (d : ℝ → ℝ) := {z : ℝ × ℝ // |z.2| = d z.1}

noncomputable def vertical (d : ℝ → ℝ) (z : Exterior d) : ℝ :=
  if 0 ≤ z.val.2 then d z.val.1 else -d z.val.1

noncomputable def verticalEquiv (d : ℝ → ℝ) (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) : ContinuousMap.HomotopyEquiv (Exterior d) (Graph d) := by
  have hv : Continuous (vertical d) := by
    have hx : Continuous (fun z : Exterior d => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hy : Continuous (fun z : Exterior d => z.val.2) :=
      continuous_snd.comp continuous_subtype_val
    apply continuous_if_le continuous_const hy (hd.comp hx).continuousOn
      (hd.comp hx).neg.continuousOn
    intro z hz
    have hzero : d z.val.1 = 0 := by
      have h := z.property
      rw [← hz, abs_zero] at h
      exact le_antisymm h (hn _)
    simp [hzero]
  have habs (z : Exterior d) : |vertical d z| = d z.val.1 := by
    unfold vertical
    split_ifs <;> simp [abs_of_nonneg (hn _)]
  have hfix (z : Exterior d) (hz : |z.val.2| = d z.val.1) :
      vertical d z = z.val.2 := by
    unfold vertical
    split_ifs with h
    · rw [abs_of_nonneg h] at hz
      exact hz.symm
    · rw [abs_of_neg (lt_of_not_ge h)] at hz
      linarith
  let r : C(Exterior d, Graph d) :=
    ⟨fun z => ⟨(z.val.1, vertical d z), habs z⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk hv).subtype_mk _⟩
  let j : C(Graph d, Exterior d) :=
    ⟨fun z => ⟨z.val, le_of_eq z.property.symm⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hstay (t : unitInterval) (z : Exterior d) :
      d z.val.1 ≤ |t.val * z.val.2 + (1 - t.val) * vertical d z| := by
    have ht0 := t.property.1
    have ht1 := t.property.2
    have hz := z.property
    by_cases h : 0 ≤ z.val.2
    · rw [vertical, ite_eq_left h]
      rw [abs_of_nonneg h] at hz
      have hd0 := hn z.val.1
      have hm : 0 ≤ t.val * z.val.2 + (1 - t.val) * d z.val.1 := by positivity
      rw [abs_of_nonneg hm]
      nlinarith
    · rw [vertical, ite_eq_right h]
      rw [abs_of_neg (lt_of_not_ge h)] at hz
      have hm : t.val * z.val.2 + (1 - t.val) * -d z.val.1 ≤ 0 := by
        have := hn z.val.1
        nlinarith
      rw [abs_of_nonpos hm]
      nlinarith
  refine { toFun := r, invFun := j, left_inv := ?_, right_inv := ?_ }
  · refine ⟨{
      toFun := fun tz => ⟨(tz.2.val.1,
        tz.1.val * tz.2.val.2 + (1 - tz.1.val) * vertical d tz.2), hstay tz.1 tz.2⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      have ht : Continuous (fun tz : unitInterval × Exterior d => tz.1.val) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tz : unitInterval × Exterior d => tz.2.val.1) :=
        continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
      have hy : Continuous (fun tz : unitInterval × Exterior d => tz.2.val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
      exact hx.prodMk ((ht.mul hy).add ((continuous_const.sub ht).mul (hv.comp continuous_snd)))
    · intro z
      apply Subtype.ext
      simp [j, r]
    · intro z
      apply Subtype.ext
      simp
  · have h : r.comp j = ContinuousMap.id (Graph d) := by
      apply ContinuousMap.ext
      intro z
      apply Subtype.ext
      change (z.val.1, vertical d (j z)) = z.val
      rw [hfix (j z) z.property]
      rfl
    rw [h]

noncomputable def shear (f : ℝ → ℝ) (hf : Continuous f) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1, z.2 - f z.1)
  invFun z := (z.1, z.2 + f z.1)
  left_inv z := by dsimp; congr 1; ring
  right_inv z := by dsimp; congr 1; ring
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))

/- A finite maximum includes a zero summand, so it also handles k = 0.
   On separated disks this is exactly the height function of step 2.1. -/
noncomputable def diskHeight {k : ℕ} (c : Fin k → ℝ) (ε x : ℝ) : ℝ :=
  Finset.univ.sup' ⟨none, Finset.mem_univ _⟩
    (fun i : Option (Fin k) => i.elim 0 (fun i => Real.sqrt (ε^2 - (x-c i)^2)))

theorem diskHeightData {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) :
    Continuous (diskHeight c ε) ∧ (∀ x, 0 ≤ diskHeight c ε x) ∧
      ∀ x y, diskHeight c ε x ≤ |y| ↔ ∀ i, ε^2 ≤ (x-c i)^2 + y^2 := by
  have hcont : Continuous (diskHeight c ε) := by
    apply Continuous.finset_sup'_apply
    intro i _
    cases i <;> dsimp <;> fun_prop
  have hnon (x : ℝ) : 0 ≤ diskHeight c ε x := by
    exact Finset.le_sup' (fun i : Option (Fin k) =>
      i.elim 0 (fun i => Real.sqrt (ε^2 - (x-c i)^2))) (Finset.mem_univ none)
  refine ⟨hcont, hnon, ?_⟩
  intro x y
  change (Finset.univ : Finset (Option (Fin k))).sup'
    (show (Finset.univ : Finset (Option (Fin k))).Nonempty from ⟨none, Finset.mem_univ _⟩)
    (fun i : Option (Fin k) => i.elim 0 (fun i => Real.sqrt (ε^2 - (x-c i)^2))) ≤ |y| ↔ _
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := h (some i) (Finset.mem_univ _)
    dsimp at hi
    rw [Real.sqrt_le_left (abs_nonneg _), sq_abs] at hi
    linarith
  · intro h i _
    cases i with
    | none => exact abs_nonneg _
    | some i =>
      dsimp
      rw [Real.sqrt_le_left (abs_nonneg _), sq_abs]
      linarith [h i]

abbrev A (k : ℕ) := Sum Unit (Fin k × AddCircle (1 : ℝ))

def isBase {k : ℕ} : A k → Prop
  | .inl _ => True
  | .inr v => v.2 = 0

def wedgeRel {k : ℕ} (a b : A k) : Prop := a = b ∨ (isBase a ∧ isBase b)
def W (k : ℕ) := Quot (@wedgeRel k)
instance (k : ℕ) : TopologicalSpace (W k) := inferInstanceAs (TopologicalSpace (Quot _))

def wedgePoint (k : ℕ) : W k := Quot.mk _ (.inl ())

noncomputable def standardLoop {k : ℕ} (i : Fin k) : Path (wedgePoint k) (wedgePoint k) where
  toFun t := Quot.mk _ (.inr (i, (t.val : AddCircle (1 : ℝ))))
  continuous_toFun := continuous_quot_mk.comp
    (continuous_inr.comp (continuous_const.prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)))
  source' := by
    apply Quot.sound
    right
    simp [isBase]
  target' := by
    apply Quot.sound
    right
    simp [isBase, AddCircle.coe_period]

noncomputable def zeroWedgeHomeomorph : W 0 ≃ₜ Unit := by
  letI : Subsingleton (W 0) := by
    have hb (a : A 0) : isBase a := by
      cases a with
      | inl _ => trivial
      | inr v => exact Fin.elim0 v.1
    refine ⟨?_⟩
    intro a b
    induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
        apply Quot.sound
        right
        exact ⟨hb a, hb b⟩
  letI : Unique (W 0) := ⟨⟨wedgePoint 0⟩, fun _ => Subsingleton.elim _ _⟩
  exact Homeomorph.homeomorphOfUnique _ _

theorem finiteClosedPasting {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] (s : ι → Set X) (f : X → Y) (hcov : ⋃ i, s i = Set.univ)
    (hclosed : ∀ i, IsClosed (s i)) (hcont : ∀ i, ContinuousOn f (s i)) :
    Continuous f :=
  (locallyFinite_of_finite s).continuous hcov hclosed hcont

abbrev Spine (d : ℝ → ℝ) (a b : ℝ) :=
  {z : ℝ × ℝ // a ≤ z.1 ∧ z.1 ≤ b ∧ |z.2| = d z.1}

def treeSet (d : ℝ → ℝ) (a b : ℝ) : Set (Spine d a b) :=
  {z | z.val.2 = -d z.val.1}

noncomputable def lowerTreeHomeomorph (d : ℝ → ℝ) (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (a b : ℝ) : (treeSet d a b) ≃ₜ Set.Icc a b where
  toFun z := ⟨z.val.val.1, z.val.property.1, z.val.property.2.1⟩
  invFun x := ⟨⟨(x.val, -d x.val), x.property.1, x.property.2,
    by simp [abs_of_nonneg (hn _)]⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl z.property.symm
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.prodMk (hd.comp continuous_subtype_val).neg).subtype_mk _).subtype_mk _

theorem lowerTreeFacts (d : ℝ → ℝ) (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (a b : ℝ) (hab : a ≤ b) :
    IsClosed (treeSet d a b) ∧ ContractibleSpace (treeSet d a b) := by
  have hclosed : IsClosed (treeSet d a b) :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val)
      (hd.comp (continuous_fst.comp continuous_subtype_val)).neg
  let : ContractibleSpace (Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, le_rfl, hab⟩
  exact ⟨hclosed, (lowerTreeHomeomorph d hd hn a b).contractibleSpace⟩

abbrev Complement {k : ℕ} (p : Fin k → ℂ) := {z : ℂ // z ∉ Set.range p}

noncomputable def complementHomeomorph {k : ℕ} (p q : Fin k → ℂ) (h : ℂ ≃ₜ ℂ)
    (hpq : ∀ i, h (p i) = q i) : Complement p ≃ₜ Complement q :=
  h.subtype (by
    intro z
    constructor
    · intro hz hm
      obtain ⟨i, hi⟩ := hm
      apply hz
      exact ⟨i, h.injective ((hpq i).trans hi)⟩
    · intro hz hm
      obtain ⟨i, hi⟩ := hm
      apply hz
      exact ⟨i, (hpq i).symm.trans (congrArg h hi)⟩)

noncomputable def emptyComplementHomeomorph (p : Fin 0 → ℂ) : Complement p ≃ₜ ℂ where
  toFun := Subtype.val
  invFun z := ⟨z, by rintro ⟨i, _⟩; exact Fin.elim0 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem zeroPlaneComparison (p : Fin 0 → ℂ) :
    Nonempty (ContinuousMap.HomotopyEquiv (Complement p) (W 0)) := by
  let : ContractibleSpace (Complement p) := (emptyComplementHomeomorph p).contractibleSpace
  let : ContractibleSpace (W 0) := zeroWedgeHomeomorph.contractibleSpace
  exact ContractibleSpace.hequiv _ _

noncomputable def meridianValue {k : ℕ} (p : Fin k → ℂ) (i : Fin k) (r : ℝ)
    (t : unitInterval) : ℂ :=
  p i + Complex.ofReal r *
    Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)

theorem exists_roundMeridian {k : ℕ} (p : Fin k → ℂ) (i : Fin k) (r : ℝ)
    (hr : 0 < r)
    (hiso : ∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j, z = p j → j = i) :
    ∃ a : Complement p, a.val = p i + Complex.ofReal r ∧
      ∃ c : Path a a, ∀ t : unitInterval, (c t).val = meridianValue p i r t := by
  have hn (t : unitInterval) : ‖meridianValue p i r t - p i‖ = r := by
    simp only [meridianValue, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  have hav (t : unitInterval) : meridianValue p i r t ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have hji := hiso _ (hn t).le j hj.symm
    subst j
    have h := hn t
    rw [← hj, sub_self, norm_zero] at h
    linarith
  have hzero : meridianValue p i r 0 = p i + Complex.ofReal r := by
    simp [meridianValue]
  have hone : meridianValue p i r 1 = p i + Complex.ofReal r := by
    simp [meridianValue, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  let a : Complement p := ⟨meridianValue p i r 0, hav 0⟩
  refine ⟨a, hzero, ?_⟩
  refine ⟨{
    toFun := fun t => ⟨meridianValue p i r t, hav t⟩
    continuous_toFun := ?_
    source' := rfl
    target' := ?_ }, fun _ => rfl⟩
  · apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval => p i + Complex.ofReal r *
      Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I))
    fun_prop
  · apply Subtype.ext
    exact hone.trans hzero.symm

noncomputable def horizontalShear (s : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun z := (z.1 + s * z.2, z.2)
  invFun z := (z.1 - s * z.2, z.2)
  left_inv z := by dsimp; congr 1; ring
  right_inv z := by dsimp; congr 1; ring
  continuous_toFun := (continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd

/- Step 1.2: finite slope avoidance and polynomial interpolation replace
   the rotation and piecewise-linear interpolation. Both shears have explicit inverses.
   This establishes point straightening, not the remaining meridian homotopy. -/
theorem exists_lineStraightening {k : ℕ} (p : Fin k → ℂ) (hp : Function.Injective p) :
    ∃ (s : ℝ) (q : Polynomial ℝ) (c : Fin k → ℝ)
      (h : ℂ ≃ₜ ℂ), Function.Injective c ∧
      (∀ i, h (p i) = Complex.ofReal (c i)) ∧
      ∀ z, h z = Complex.ofReal (z.re + s * z.im) +
        Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I := by
  let bad : Fin k × Fin k → ℝ := fun v =>
    ((p v.2).re - (p v.1).re) / ((p v.1).im - (p v.2).im)
  obtain ⟨s, hs⟩ := (Set.finite_range bad).exists_notMem
  let c : Fin k → ℝ := fun i => (p i).re + s * (p i).im
  have hc : Function.Injective c := by
    intro i j hij
    by_cases hy : (p i).im = (p j).im
    · apply hp
      apply Complex.ext
      · dsimp [c] at hij
        rw [hy] at hij
        exact add_right_cancel hij
      · exact hy
    · exfalso
      apply hs
      refine ⟨(i,j), ?_⟩
      dsimp [bad]
      apply (div_eq_iff (sub_ne_zero.mpr hy)).2
      dsimp [c] at hij
      nlinarith
  obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff c (fun i => (p i).im)).2
    (fun i j hij => congrArg (fun i => (p i).im) (hc hij))
  let h : ℂ ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph |>.trans
    ((horizontalShear s).trans ((shear (fun x => q.eval x) q.continuous).trans
      Complex.equivRealProdCLM.toHomeomorph.symm))
  have hval (z : ℂ) : h z = Complex.ofReal (z.re + s * z.im) +
      Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I := by
    change Complex.equivRealProdCLM.symm (z.re + s * z.im,
      z.im - q.eval (z.re + s * z.im)) = _
    exact Complex.equivRealProdCLM_symm_apply _
  refine ⟨s, q, c, h, hc, ?_, hval⟩
  intro i
  rw [hval]
  change Complex.ofReal (c i) + Complex.ofReal ((p i).im - q.eval (c i)) * Complex.I = _
  simp [hq]

#print axioms verticalEquiv
#print axioms shear
#print axioms diskHeightData
#print axioms standardLoop
#print axioms zeroWedgeHomeomorph
#print axioms finiteClosedPasting
#print axioms lowerTreeFacts
#print axioms exists_roundMeridian
#print axioms exists_lineStraightening
#print axioms complementHomeomorph
#print axioms zeroPlaneComparison

end Planar
