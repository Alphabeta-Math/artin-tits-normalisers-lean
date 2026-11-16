import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

/- Internal proof of the accepted finite planar bouquet comparison.
Alphabeta source: https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles
Steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1 guide the construction.
Departures are justified at the constructions: two explicit shears straighten
finite punctures; finite radial displacements and vertical projection give the
spine; an explicit finite-graph expansion proves the tree-collapse equivalence;
continuous cylinders track the exact round meridians and their moving seams.
In particular closedness and contractibility alone are not used to infer a
CW-pair collapse theorem. This supplies a direct alternative to step 3.1's
invocation of [F8], by constructing both inverse homotopies explicitly.
Each formerly missing proposition below is discharged by a proved theorem;
none is an assumption of the final proof. The zero-puncture case is retained.
All generated geometry is internal code. External proof attribution appears
at the adapted cylinder argument, with complete provenance in the JSON ledger.
-/
namespace FinitePlanarProof
set_option maxHeartbeats 4000000


/- Internal construction from Planar. -/
section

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


end Planar
end


/- Internal construction from Obligations. -/
section

/- These are definitions of remaining proof obligations. No theorem below
   asserts any of these propositions. No axioms or sorry declarations are used. -/
namespace Planar

def Separated {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j, i ≠ j → 2 * ε < |c i - c j|

def Bounds {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ i, a ≤ c i - ε ∧ c i + ε ≤ b

abbrev CSpine {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :=
  {z : ℂ // a ≤ z.re ∧ z.re ≤ b ∧ |z.im| = diskHeight c ε z.re}

def CTree {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) : Set (CSpine c ε a b) :=
  {z | z.val.im = -diskHeight c ε z.val.re}

def spineRel {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (z w : CSpine c ε a b) : Prop :=
  z = w ∨ (z ∈ CTree c ε a b ∧ w ∈ CTree c ε a b)

abbrev SpineQuot {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :=
  Quot (@spineRel k c ε a b)

def collapse {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (z : CSpine c ε a b) : SpineQuot c ε a b := Quot.mk _ z

def Round {k : ℕ} {p : Fin k → ℂ} (i : Fin k) (r : ℝ)
    {a : Complement p} (γ : Path a a) : Prop :=
  a.val = p i + Complex.ofReal r ∧ ∀ t, (γ t).val = meridianValue p i r t

/- Steps 1.3, 2.1, and the ray trimming in 3.1. The provided proof of
   verticalEquiv discharges the vertical stage once the exterior is identified.
   No wedge occurs in this obligation. -/
def MissingDiskSpineComparison : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℝ) (ε a b : ℝ), Separated c ε → Bounds c ε a b →
    ∃ e : ContinuousMap.HomotopyEquiv
      (Complement (fun i => Complex.ofReal (c i))) (CSpine c ε a b),
      (∀ z : CSpine c ε a b, (e.invFun z).val = z.val) ∧
      ∀ z : CSpine c ε a b, e (e.invFun z) = z

/- Step 3.1 and step 4.1, with the positive loop convention needed for
   integration. This is a specific geometric finite-graph quotient obligation,
   not a generic unproved CW collapse axiom. -/
def MissingSpineCollapse : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℝ) (ε a b : ℝ), Separated c ε → Bounds c ε a b →
    ∃ e : ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b),
      (∀ z, e z = collapse z) ∧
      ∃ w : SpineQuot c ε a b ≃ₜ W k,
        (∀ z ∈ CTree c ε a b, w (collapse z) = wedgePoint k) ∧
        ∃ root : CSpine c ε a b, root ∈ CTree c ε a b ∧
          ∃ hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint k,
          ∀ i : Fin k, ∃ aᵢ : CSpine c ε a b, aᵢ ∈ CTree c ε a b ∧
            aᵢ.val = Complex.ofReal (c i) + Complex.ofReal ε ∧
            ∃ α : Path root aᵢ, (∀ t, α t ∈ CTree c ε a b) ∧
              ∃ γ : Path aᵢ aᵢ,
                (∀ t, (γ t).val = meridianValue (fun j => Complex.ofReal (c j)) i ε t) ∧
                (((α.trans γ).trans α.symm).map (e.trans w.toHomotopyEquiv).continuous).Homotopic
                  ((standardLoop i).cast hbase hbase)

/- Step 1.2 integration with the accepted round meridian parametrisation.
   The formula specifies precisely the shear/interpolation homeomorphisms
   constructed by exists_lineStraightening. The path δ accounts for the
   different startpoints of the transported and round target circles. -/
def MissingRoundMeridianTransport : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ) (c : Fin k → ℝ) (s : ℝ) (q : Polynomial ℝ)
    (h : ℂ ≃ₜ ℂ), Function.Injective p →
    ∀ hpq : ∀ i, h (p i) = Complex.ofReal (c i),
    (∀ z, h z = Complex.ofReal (z.re + s * z.im) +
      Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I) →
    ∀ ε : ℝ, Separated c ε →
    ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧
      (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j, z = p j → j = i) ∧
      ∃ a : Complement p, ∃ γ : Path a a, Round i r γ ∧
        ∃ a' : Complement (fun j => Complex.ofReal (c j)), ∃ γ' : Path a' a',
          Round i ε γ' ∧
          ∃ δ : Path ((complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq) a) a',
            (((γ.map (complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq).continuous).trans δ)).Homotopic
              (δ.trans γ')


end Planar
end


/- Internal construction from Preparation. -/
section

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

end Planar
end


/- Internal construction from Meridian. -/
section
/-
SPDX-License-Identifier: Apache-2.0
The square-boundary argument adapts mathlib's Path.Homotopic.map_trans_evalAt.
Copyright (c) 2022 Praneeth Kolichala. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.mathlib.
Original authors of that argument: Praneeth Kolichala, Yury Kudryashov.
Modified here to accept a cylinder with equal seam edges.
-/
-- Original meridian helpers for the prescribed research-insights environment.
-- Radial support reused from the task-supplied implementation; see proposal.json provenance.

-- Alphabeta step 1.1: construct exactly w / (1 + ‖w‖).
-- The library's Homeomorph.unitBall has a different formula, so it is not used.
noncomputable def radialDiskHomeomorph :
    Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)} := by
  let f : Complex → Complex := fun w => w / Complex.ofReal (1 + ‖w‖)
  let g : {z : Complex // ‖z‖ < (1 : Real)} → Complex :=
    fun z => z.val / Complex.ofReal (1 - ‖z.val‖)
  have denpos (w : Complex) : 0 < 1 + ‖w‖ := by positivity
  have fnorm (w : Complex) : ‖f w‖ = ‖w‖ / (1 + ‖w‖) := by
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (denpos w))]
  have fmem (w : Complex) : ‖f w‖ < (1 : Real) := by
    rw [fnorm]
    exact (div_lt_one (denpos w)).2 (by linarith)
  have gnorm (z : {z : Complex // ‖z‖ < (1 : Real)}) :
      ‖g z‖ = ‖z.val‖ / (1 - ‖z.val‖) := by
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [z.property])]
  refine
    { toFun := fun w => ⟨f w, fmem w⟩
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro w
    dsimp [g]
    rw [fnorm]
    have hr : 1 - ‖w‖ / (1 + ‖w‖) = (1 + ‖w‖)⁻¹ := by
      field_simp [ne_of_gt (denpos w)]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [f]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))]
  · intro z
    apply Subtype.ext
    change f (g z) = z.val
    dsimp [f]
    rw [gnorm]
    have hr : 1 + ‖z.val‖ / (1 - ‖z.val‖) = (1 - ‖z.val‖)⁻¹ := by
      field_simp [show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [g]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]))]
  · apply Continuous.subtype_mk
    exact continuous_id.div
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
      (fun w => Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))
  · exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))
      (fun z => Complex.ofReal_ne_zero.mpr (by linarith [z.property]))


-- Step 1.1: restriction to complements uses only injectivity of the homeomorphism.
-- No injectivity assumption on the indexed family is needed for this local fact.
noncomputable def radialPuncturedHomeomorph (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)}) :
    {z : Complex // z ∉ Set.range p} ≃ₜ
    {z : Complex // ‖z‖ < (1 : Real) ∧
      z ∉ Set.range (fun i : Fin k => (h (p i)).val)} := by
  let e := h.subtype (p := fun z => z ∉ Set.range p)
    (q := fun z => z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)) (by
      intro z
      constructor
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, h.injective (Subtype.ext hi)⟩
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, congrArg (fun z => (h z).val) hi⟩)
  let flatten :
      {z : {z : Complex // ‖z‖ < (1 : Real)} //
        z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)} ≃ₜ
      {z : Complex // ‖z‖ < (1 : Real) ∧
        z ∉ Set.range (fun i : Fin k => (h (p i)).val)} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.trans flatten

example (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)})
    (z : {z : Complex // z ∉ Set.range p}) :
    (radialPuncturedHomeomorph k p h z).val = (h z.val).val := rfl

-- Step 6.1 at EVERY basepoint, with no path-connectedness premise.
theorem transportHigherVanishing {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : ∀ (y : Y) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j Y y)) :
    ∀ (x : X) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j X x) := by
  intro x j hj
  letI := hY (e.toFun x) j hj
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) e x).injective.subsingleton



noncomputable section
open scoped unitInterval
namespace Meridian
abbrev X {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) :=
  {z : ℂ // z ∈ U ∧ z ∉ Set.range p}

def zeroPoint (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U) : X U p :=
  ⟨0, h0, by simp⟩

-- Step 1.2: direct contraction in the original subtype, not radial transport.
def zeroContraction (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hs : ∀ (t : I) (z : ℂ), z ∈ U → (1 - (t : ℝ)) • z ∈ U) :
    (ContinuousMap.id (X U p)).Homotopy
      (ContinuousMap.const (X U p) (zeroPoint U p h0)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • tx.2.val, hs tx.1 tx.2.val tx.2.property.1,
    by simp⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp [zeroPoint]

theorem zeroPlane (p : Fin 0 → ℂ) : ContractibleSpace (X Set.univ p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  exact ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) (by simp)⟩⟩

theorem zeroDisk (p : Fin 0 → ℂ) :
    ContractibleSpace (X {z : ℂ | ‖z‖ < (1 : ℝ)} p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) ?_⟩⟩
  intro t z hz
  change ‖(1 - (t : ℝ)) • z‖ < (1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [t.property.2])]
  have : (1 - (t : ℝ)) * ‖z‖ ≤ ‖z‖ := by
    nlinarith [t.property.1, norm_nonneg z]
  exact lt_of_le_of_lt this hz

-- The endpoint's closed-radius condition, including all boundary points.
def Isolates {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) (i : Fin k) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z - p i‖ ≤ r → z ∈ U ∧ ∀ j : Fin k, z = p j → j = i

theorem exists_isolates {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U) (i : Fin k) :
    ∃ r : ℝ, 0 < r ∧ Isolates U p i r := by
  let bad : Set ℂ := p '' {j | j ≠ i}
  have hbad : IsClosed bad := (Set.toFinite _).image p |>.isClosed
  have hmem : p i ∈ U ∩ badᶜ := by
    refine ⟨hi i, ?_⟩
    rintro ⟨j, hj, heq⟩
    exact hj (hp heq)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hbad.isOpen_compl) (p i) hmem
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz
  have hz' : z ∈ U ∩ badᶜ := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith)
  refine ⟨hz'.1, ?_⟩
  intro j heq
  by_contra hj
  exact hz'.2 ⟨j, hj, heq.symm⟩

def u (t : I) : ℂ := Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)
@[simp] theorem u_zero : u 0 = 1 := by simp [u]
@[simp] theorem u_one : u 1 = 1 := by
  simp [u, Complex.ofReal_mul]
@[simp] theorem norm_u (t : I) : ‖u t‖ = 1 := by
  simp [u, Complex.norm_exp]
theorem u_ne (t : I) : u t ≠ 0 := Complex.exp_ne_zero _

def round (q : ℂ) (r : ℝ) (t : I) : ℂ := q + Complex.ofReal r * u t

theorem round_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) (t : I) :
    round (p i) r t ∈ U ∧ round (p i) r t ∉ Set.range p := by
  have hn : ‖round (p i) r t - p i‖ = r := by
    simp [round, Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨hU, hother⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := hother j hj.symm
  subst j
  have heq : round (p i) r t - p i = 0 := sub_eq_zero.mpr hj.symm
  rw [heq, norm_zero] at hn
  linarith

def roundBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) : X U p :=
  ⟨round (p i) r 0, round_mem hr hiso 0⟩

-- Exactly p i + ofReal r * exp (ofReal (2*pi*t.val)*I).
def roundPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) :
    Path (roundBase hr hiso) (roundBase hr hiso) where
  toFun t := ⟨round (p i) r t, round_mem hr hiso t⟩
  continuous_toFun := by unfold round u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [roundBase, round]

-- A cylinder allows the initial point of the loop to move.
structure Cylinder {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    (c₀ : Path a₀ a₀) (c₁ : Path a₁ a₁) where
  H : C(I × I, Y)
  start : ∀ t, H (0, t) = c₀ t
  finish : ∀ t, H (1, t) = c₁ t
  seam : ∀ s, H (s, 0) = H (s, 1)

namespace Cylinder
variable {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁}

def seamPath (C : Cylinder c₀ c₁) : Path a₀ a₁ where
  toFun s := C.H (s, 0)
  continuous_toFun := by fun_prop
  source' := by rw [C.start]; exact c₀.source
  target' := by rw [C.finish]; exact c₁.source

theorem boundary (C : Cylinder c₀ c₁) :
    (c₀.trans C.seamPath).Homotopic (C.seamPath.trans c₁) := by
  let p₁ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans (.refl _) .id) (.trans .id (.refl _))
  let p₂ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
  let Fsq : p₁.Homotopy p₂ :=
    Path.Homotopic.prodHomotopy (.trans (.reflTrans _) (.symm <| .transRefl _))
      (.trans (.transRefl _) (.symm <| .reflTrans _))
  refine ⟨((Fsq.map C.H).pathCast ?H0 ?H1).cast ?hp ?hq⟩
  · exact ((C.start 0).trans c₀.source).symm
  · exact ((C.finish 1).trans c₁.target).symm
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₁]
    split_ifs <;> simp_all [seamPath, C.start, ← C.seam]
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₂]
    split_ifs <;> simp_all [seamPath, C.finish]

-- For any old whisker α, the new one is α followed by the cylinder seam.
theorem whisker {b : Y} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    ((α.trans c₀).trans α.symm).Homotopic
      (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  have hb := Path.Homotopic.Quotient.eq.mpr C.boundary
  have hc := congrArg (fun z => Path.Homotopic.Quotient.trans z
      (Path.Homotopic.Quotient.mk C.seamPath.symm)) hb
  simp only [← Path.Homotopic.Quotient.mk_trans] at hc
  have hc' : Path.Homotopic.Quotient.mk c₀ =
      Path.Homotopic.Quotient.mk ((C.seamPath.trans c₁).trans C.seamPath.symm) := by
    simpa only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] using hc
  have hw := congrArg (fun z => Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α) z)
      (Path.Homotopic.Quotient.mk α.symm)) hc'
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.trans_symm] using hw
end Cylinder

-- A compact family of embeddings at the origin. No orientation hypothesis.
structure Anchored (q : ℂ) where
  F : C(I × ℂ, ℂ)
  center : ∀ s, F (s, 0) = q
  avoids : ∀ s v, v ≠ 0 → F (s, v) ≠ q
  finish : ∀ v, F (1, v) = q + v

namespace Anchored
variable {q : ℂ} (A : Anchored q)

-- Compactness of the parameter interval supplies a single small input radius.
theorem small {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  let N : Set (I × ℂ) := {sv | ‖A.F sv - q‖ < ρ}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have hsub : (Set.univ : Set I) ×ˢ ({0} : Set ℂ) ⊆ N := by
    rintro ⟨s, v⟩ ⟨_, hv⟩
    simp only [Set.mem_singleton_iff] at hv
    subst v
    simpa [N, A.center] using hρ
  obtain ⟨V, W, _, hW, hV, h0W, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hsub
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨min (ε / 2) ρ, lt_min (by positivity) hρ, min_le_right _ _, ?_⟩
  intro s v hv
  apply hVW
  refine ⟨hV (Set.mem_univ s), hεW ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (by linarith)

-- Every intermediate point is in the target complement, using CLOSED isolation.
theorem mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ)
    (s t : I) : A.F (s, Complex.ofReal r * u t) ∈ U ∧
      A.F (s, Complex.ofReal r * u t) ∉ Set.range p := by
  have hn : ‖Complex.ofReal r * u t‖ = r := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hball := hb s _ hn.le
  have hball' : ‖A.F (s, Complex.ofReal r * u t) - p i‖ < ρ := by
    simpa only [hq] using hball
  obtain ⟨hU, ho⟩ := hiso _ hball'.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  apply A.avoids s _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (u_ne t))
  exact hj.symm.trans hq.symm

def inputBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) : X U p :=
  ⟨A.F (0, Complex.ofReal r * u 0), A.mem hq hr hiso hb 0 0⟩

def inputPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Path (A.inputBase hq hr hiso hb) (A.inputBase hq hr hiso hb) where
  toFun t := ⟨A.F (0, Complex.ofReal r * u t), A.mem hq hr hiso hb 0 t⟩
  continuous_toFun := by unfold u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [inputBase]

def cylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ) (hrρ : r ≤ ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Cylinder (A.inputPath hq hr hiso hb)
      (roundPath hr (fun z hz => hiso z (hz.trans hrρ))) where
  H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * u st.2),
    A.mem hq hr hiso hb st.1 st.2⟩, by unfold u; fun_prop⟩
  start t := rfl
  finish t := by apply Subtype.ext; simp [A.finish, roundPath, round, hq]
  seam s := by apply Subtype.ext; simp
end Anchored

-- Radial family: K_a(w) = w/(1+a*‖w‖), a≥0.
def K (a : ℝ) (w : ℂ) : ℂ := w / Complex.ofReal (1 + a * ‖w‖)

theorem K_injective {a : ℝ} (ha : 0 ≤ a) : Function.Injective (K a) := by
  intro z w heq
  have hd (x : ℂ) : 0 < 1 + a * ‖x‖ := by positivity
  have hn (x : ℂ) : ‖K a x‖ = ‖x‖ / (1 + a * ‖x‖) := by
    simp only [K, norm_div, Complex.norm_real, Real.norm_of_nonneg (hd x).le]
  have he := congrArg norm heq
  rw [hn, hn] at he
  have hx := (div_eq_div_iff (hd z).ne' (hd w).ne').mp he
  have hnzw : ‖z‖ = ‖w‖ := by nlinarith
  dsimp [K] at heq
  rw [hnzw] at heq
  exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (hd w).ne')).mp heq

def radialAnchored (c : ℂ) : Anchored (K 1 c) where
  F := ⟨fun sv => K 1 c + K (1 - (sv.1 : ℝ)) (c + sv.2) -
      K (1 - (sv.1 : ℝ)) c, by
    have hd (s : I) (w : ℂ) : Complex.ofReal (1 + (1 - (s : ℝ)) * ‖w‖) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have : 0 ≤ 1 - (s : ℝ) := by linarith [s.property.2]
      positivity
    have hs : Continuous (fun sv : I × ℂ => 1 - (sv.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hc : Continuous (fun sv : I × ℂ => c + sv.2) :=
      continuous_const.add continuous_snd
    have hd₁ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c + sv.2‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul hc.norm))
    have hd₂ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul continuous_const))
    exact (continuous_const.add (hc.div hd₁ (fun sv => hd sv.1 (c + sv.2)))).sub
      (continuous_const.div hd₂ (fun sv => hd sv.1 c))⟩
  center s := by
    change K 1 c + K (1 - (s : ℝ)) (c + 0) - K (1 - (s : ℝ)) c = K 1 c
    simp only [add_zero, add_sub_cancel_right]
  avoids s v hv := by
    intro he
    change K 1 c + K (1 - (s : ℝ)) (c + v) - K (1 - (s : ℝ)) c = K 1 c at he
    have : K (1 - (s : ℝ)) (c + v) = K (1 - (s : ℝ)) c := by
      linear_combination he
    have hv' := K_injective (by linarith [s.property.2]) this
    apply hv
    linear_combination hv'
  finish v := by
    change K 1 c + K (1 - 1) (c + v) - K (1 - 1) c = K 1 c + v
    simp only [sub_self, K, zero_mul, add_zero, Complex.ofReal_one, div_one]
    ring

-- Inverse shear, followed by a rotation through θ; its final chart is a translation.
def shearCore (f : ℝ → ℝ) (a lam : ℝ) (v : ℂ) : ℂ :=
  v + Complex.I * Complex.ofReal (lam * (f (a + v.re) - f a))

theorem shearCore_ne (f : ℝ → ℝ) (a lam : ℝ) {v : ℂ} (hv : v ≠ 0) :
    shearCore f a lam v ≠ 0 := by
  intro he
  have hr : v.re = 0 := by simpa [shearCore] using congrArg Complex.re he
  have he' : v = 0 := by simpa [shearCore, hr] using he
  exact hv he'

def shearAnchored (q : ℂ) (f : ℝ → ℝ) (hf : Continuous f) (a θ : ℝ) : Anchored q where
  F := ⟨fun sv => q +
    Complex.exp (Complex.ofReal ((1 - (sv.1 : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (sv.1 : ℝ)) sv.2, by unfold shearCore; fun_prop⟩
  center s := by simp [shearCore]
  avoids s v hv := by
    intro he
    change q + Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (s : ℝ)) v = q at he
    have he' : Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
        shearCore f a (1 - (s : ℝ)) v = 0 := by linear_combination he
    exact (mul_ne_zero (Complex.exp_ne_zero _) (shearCore_ne f a _ hv)) he'
  finish v := by simp [shearCore]

-- Shrink an already chosen meridian before applying the small-chart construction.
def radiusCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) (hiso : Isolates U p i R) :
    Cylinder (roundPath hR hiso)
      (roundPath hr (fun z hz => hiso z (hz.trans hrR))) := by
  let a : I → ℝ := fun s => (1 - (s : ℝ)) * R + (s : ℝ) * r
  have ha (s : I) : 0 < a s ∧ a s ≤ R := by
    dsimp [a]
    constructor <;> nlinarith [s.property.1, s.property.2]
  refine {
    H := ⟨fun st => ⟨round (p i) (a st.1) st.2,
      round_mem (ha st.1).1 (fun z hz => hiso z (hz.trans (ha st.1).2)) st.2⟩,
      by unfold round u a; fun_prop⟩
    start := ?_
    finish := ?_
    seam := ?_ }
  · intro t; apply Subtype.ext
    change round (p i) (a 0) t = round (p i) R t
    simp [a]
  · intro t; apply Subtype.ext
    change round (p i) (a 1) t = round (p i) r t
    simp [a]
  · intro s; apply Subtype.ext; simp [round]

def Cylinder.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a₀ a₁ : Y} {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁)
    (f : C(Y, Z)) : Cylinder (c₀.map f.continuous) (c₁.map f.continuous) where
  H := f.comp C.H
  start t := congrArg f (C.start t)
  finish t := congrArg f (C.finish t)
  seam s := congrArg f (C.seam s)

theorem localTransfer {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U)
    (i : Fin k) (A : Anchored (p i)) :
    ∃ (r : ℝ) (hr : 0 < r) (hiso : Isolates U p i r),
      ∃ (a : X U p) (c : Path a a),
        (∀ t : I, (c t).val = A.F (0, Complex.ofReal r * u t)) ∧
        Nonempty (Cylinder c (roundPath hr hiso)) := by
  obtain ⟨ρ, hρ, hρiso⟩ := exists_isolates hU p hp hi i
  obtain ⟨r, hr, hrρ, hb⟩ := A.small hρ
  refine ⟨r, hr, (fun z hz => hρiso z (hz.trans hrρ)),
    A.inputBase rfl hr hρiso hb, A.inputPath rfl hr hρiso hb, (fun _ => rfl), ?_⟩
  exact ⟨A.cylinder rfl hr hρiso hrρ hb⟩

@[simp] theorem roundBase_val {k : Nat} {U : Set ℂ} {p : Fin k → ℂ}
    {i : Fin k} {r : ℝ} (hr : 0 < r) (hiso : Isolates U p i r) :
    (roundBase hr hiso).val = p i + Complex.ofReal r := by
  simp [roundBase, round]

-- This is the precise group-class equality required to replace an old meridian.
theorem Cylinder.whisker_class {Y : Type*} [TopologicalSpace Y] {a₀ a₁ b : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((α.trans c₀).trans α.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm)) := by
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (C.whisker α))

abbrev A0 := Sum Unit (Fin 0 × AddCircle (1 : ℝ))
abbrev W0 : Type := Quot (fun a b : A0 => a = b ∨
  ((match a with | .inl _ => True | .inr v => v.2 = 0) ∧
   (match b with | .inl _ => True | .inr v => v.2 = 0)))

instance : Subsingleton A0 := ⟨by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => congr
    | inr b => exact Fin.elim0 b.1
  | inr a => exact Fin.elim0 a.1⟩

instance : Unique W0 where
  default := Quot.mk _ (Sum.inl ())
  uniq x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (Subsingleton.elim a (Sum.inl ()))

def zeroWedgeHomeomorph : W0 ≃ₜ Unit := Homeomorph.homeomorphOfUnique W0 Unit



-- The zero case also supplies the wedge equivalence, trivial free group, and all higher groups.
theorem zeroConsequences (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hc : ContractibleSpace (X U p)) :
    Nonempty (ContinuousMap.HomotopyEquiv (X U p) W0) ∧
      (∃ b : X U p, Nonempty (FreeGroup (Fin 0) ≃* FundamentalGroup (X U p) b)) ∧
      (∀ (x : X U p) (j : ℕ), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j (X U p) x)) := by
  letI := hc
  refine ⟨ContractibleSpace.hequiv _ _, ?_, ?_⟩
  · let b := zeroPoint U p h0
    letI : Unique (FundamentalGroup (X U p) b) :=
      { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
    exact ⟨b, ⟨MulEquiv.ofUnique⟩⟩
  · intro x j _
    infer_instance

-- r can be selected below a pre-existing source-meridian radius.
theorem Anchored.small_capped {q : ℂ} (A : Anchored q) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  obtain ⟨r, hr, hrmin, hb⟩ := A.small (lt_min hρ hR)
  exact ⟨r, hr, hrmin.trans (min_le_right _ _), hrmin.trans (min_le_left _ _),
    fun s v hv => lt_of_lt_of_le (hb s v hv) (min_le_left _ _)⟩


-- Explicit compatibility with the exact radial implementation reused above.
theorem K_one_eq_radial (w : ℂ) : K 1 w = (radialDiskHomeomorph w).val := by
  simp only [K, one_mul]
  rfl

theorem radial_start (c v : ℂ) :
    (radialAnchored c).F (0, v) = (radialDiskHomeomorph (c + v)).val := by
  change K 1 c + K (1 - (0 : ℝ)) (c + v) - K (1 - (0 : ℝ)) c = _
  rw [sub_zero, ← K_one_eq_radial]
  ring

-- A loop initially based at any angular phase is moved to the positive real radius.
def phase (q : ℂ) (R θ : ℝ) (s t : I) : ℂ :=
  q + Complex.ofReal R *
    Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) * u t

theorem phase_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) (s t : I) :
    phase (p i) R θ s t ∈ U ∧ phase (p i) R θ s t ∉ Set.range p := by
  have hn : ‖phase (p i) R θ s t - p i‖ = R := by
    simp [phase, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
  obtain ⟨hU, ho⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  rw [sub_eq_zero.mpr hj.symm, norm_zero] at hn
  linarith

def phaseBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) : X U p :=
  ⟨phase (p i) R θ 0 0, phase_mem hR hiso θ 0 0⟩

def phasePath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Path (phaseBase hR hiso θ) (phaseBase hR hiso θ) where
  toFun t := ⟨phase (p i) R θ 0 t, phase_mem hR hiso θ 0 t⟩
  continuous_toFun := by unfold phase u; fun_prop
  source' := rfl
  target' := by
    apply Subtype.ext
    change phase (p i) R θ 0 1 = phase (p i) R θ 0 0
    simp only [phase, u_zero, u_one]

def phaseCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Cylinder (phasePath hR hiso θ) (roundPath hR hiso) where
  H := ⟨fun st => ⟨phase (p i) R θ st.1 st.2, phase_mem hR hiso θ st.1 st.2⟩,
    by unfold phase u; fun_prop⟩
  start t := rfl
  finish t := by
    apply Subtype.ext
    change phase (p i) R θ 1 t = round (p i) R t
    simp [phase, round]
  seam s := by
    apply Subtype.ext
    change phase (p i) R θ s 0 = phase (p i) R θ s 1
    simp only [phase, u_zero, u_one]


end Meridian

end
end


/- Internal construction from TwoShear. -/
section

namespace Planar

/- Alphabeta 1.2 and 5.1. The actual straightening used in Planar is two
   shears, rather than the source's rotation followed by one shear. This
   centered family matches those exact shears and contracts through maps
   which fix the puncture and do not map any nonzero displacement to zero.
   In particular orientation alone is not used to assert a round-loop formula. -/
noncomputable def twoShearCore (x₀ s : ℝ) (q : Polynomial ℝ) (τ : ℝ) (v : ℂ) : ℂ :=
  Complex.ofReal (v.re + τ * s * v.im) +
    Complex.ofReal (v.im - τ * (q.eval (x₀ + (v.re + τ * s * v.im)) - q.eval x₀)) * Complex.I

theorem twoShearCore_ne (x₀ s : ℝ) (q : Polynomial ℝ) (τ : ℝ)
    {v : ℂ} (hv : v ≠ 0) : twoShearCore x₀ s q τ v ≠ 0 := by
  intro he
  have hx : v.re + τ * s * v.im = 0 := by
    simpa [twoShearCore] using congrArg Complex.re he
  have hy : v.im = 0 := by
    simpa [twoShearCore, hx] using congrArg Complex.im he
  apply hv
  apply Complex.ext
  · simpa [hy] using hx
  · exact hy

-- The first coordinate of the centered chart is the first coordinate AFTER
-- the horizontal shear, so it can be different from the original real part.
-- This explicit chart version permits that coordinate to be supplied.
noncomputable def chartAnchored (a : ℂ) (x₀ s : ℝ) (q : Polynomial ℝ) :
    Meridian.Anchored a where
  F := ⟨fun tv => a + twoShearCore x₀ s q (1 - (tv.1 : ℝ)) tv.2,
    by unfold twoShearCore; fun_prop⟩
  center t := by simp [twoShearCore]
  avoids t v hv := by
    intro he
    apply twoShearCore_ne x₀ s q (1 - (t : ℝ)) hv
    exact add_left_cancel (he.trans (add_zero a).symm)
  finish v := by
    change a + twoShearCore x₀ s q (1 - (1 : ℝ)) v = a + v
    simp only [sub_self, twoShearCore, zero_mul, add_zero, zero_sub, sub_zero]
    rw [Complex.re_add_im]

theorem chartAnchored_start (h : ℂ ≃ₜ ℂ) (s : ℝ) (q : Polynomial ℝ)
    (hh : ∀ z, h z = Complex.ofReal (z.re + s * z.im) +
      Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I)
    (p v : ℂ) :
    (chartAnchored (h p) (p.re + s * p.im) s q).F (0, v) = h (p + v) := by
  have hx : p.re + s * p.im + (v.re + s * v.im) =
      p.re + v.re + s * (p.im + v.im) := by ring
  change h p + twoShearCore (p.re + s * p.im) s q (1 - (0 : ℝ)) v = _
  simp only [hh, sub_zero, twoShearCore, one_mul, Complex.add_re, Complex.add_im, hx]
  apply Complex.ext <;> simp <;> ring

end Planar
end


/- Internal construction from Endpoint. -/
section

namespace Planar

/- This definition copies the accepted endpoint verbatim. It is used only
   for typechecking the export bridge and the vacuous zero-puncture case. -/
def AcceptedEndpoint : Prop :=
∀ (k : Nat) (p : Fin k → Complex), Function.Injective p →
  let X := {z : Complex // z ∈ (Set.univ : Set Complex) ∧ z ∉ Set.range p};
  let A := Sum Unit (Fin k × AddCircle (1 : Real));
  let isBase : A → Prop := fun a =>
    match a with
    | Sum.inl _ => True
    | Sum.inr v => v.2 = 0;
  let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b);
  let W := Quot R;
  let w₀ : W := Quot.mk R (Sum.inl ());
  let incl : Fin k → AddCircle (1 : Real) → W :=
    fun i t => Quot.mk R (Sum.inr (i, t));
  let hIncl : ∀ i : Fin k, Continuous (incl i) := fun i =>
    Continuous.comp continuous_quot_mk
      (Continuous.comp continuous_inr
        (Continuous.prodMk continuous_const continuous_id));
  let σ : (i : Fin k) → Path w₀ w₀ := fun i =>
    { toFun := fun t => incl i (t.val : AddCircle (1 : Real))
      continuous_toFun :=
        (hIncl i).comp
          ((AddCircle.continuous_mk' (1 : Real)).comp continuous_subtype_val)
      source' := by
        change Quot.mk R (Sum.inr (i, ((0 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_zero]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩)
      target' := by
        change Quot.mk R (Sum.inr (i, ((1 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_period]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩) };
  ∃ E : ContinuousMap.HomotopyEquiv W X,
    ∀ i : Fin k, ∃ r : Real, 0 < r ∧
      (∀ z : Complex, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
      ∃ a : X, a.val = p i + Complex.ofReal r ∧
        ∃ α : Path (E w₀) a, ∃ c : Path a a,
          (∀ t : Set.Icc (0 : Real) 1,
            (c t).val = p i + Complex.ofReal r *
              Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
          Path.Homotopic (Path.map (σ i) E.continuous)
            (Path.trans (Path.trans α c) (Path.symm α))

-- A spelling of the same geometric obligation using the previously compiled
-- local wedge and complement definitions. This is a proposition, not a proof.
def PlaneComparison : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ), Function.Injective p →
    ∃ E : ContinuousMap.HomotopyEquiv (W k) (Complement p),
      ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧
        (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
        ∃ a : Complement p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (E (wedgePoint k)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = meridianValue p i r t) ∧
            ((standardLoop i).map E.continuous).Homotopic ((α.trans c).trans α.symm)

-- Subtype bookkeeping for step 4.1; no mathematical endpoint is changed.
def flattenComplement {k : ℕ} (p : Fin k → ℂ) : Complement p ≃ₜ
    {z : ℂ // z ∈ (Set.univ : Set ℂ) ∧ z ∉ Set.range p} where
  toFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  invFun z := ⟨z.val, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem export_comparison (G : PlaneComparison) : AcceptedEndpoint := by
  intro k p hp
  dsimp only
  obtain ⟨E, hE⟩ := G k p hp
  let f := flattenComplement p
  refine ⟨E.trans f.toHomotopyEquiv, ?_⟩
  intro i
  obtain ⟨r, hr, hi, a, ha, α, c, hc, hh⟩ := hE i
  refine ⟨r, hr, hi, f a, ha, α.map f.continuous, c.map f.continuous, hc, ?_⟩
  change ((standardLoop i).map (f.continuous.comp E.continuous)).Homotopic
    (((α.map f.continuous).trans (c.map f.continuous)).trans (α.map f.continuous).symm)
  have hh' := hh.map ⟨f, f.continuous⟩
  simpa only [Path.map_map, Path.map_trans, Path.map_symm] using hh'

-- Alphabeta 1.2: the empty complement is a plane and the empty wedge is a
-- point. The previously checked contractions prove this case directly.
theorem zero_comparison (p : Fin 0 → ℂ) :
    ∃ E : ContinuousMap.HomotopyEquiv (W 0) (Complement p),
      ∀ i : Fin 0, ∃ r : ℝ, 0 < r ∧
        (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j : Fin 0, z = p j → j = i) ∧
        ∃ a : Complement p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (E (wedgePoint 0)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = meridianValue p i r t) ∧
            ((standardLoop i).map E.continuous).Homotopic ((α.trans c).trans α.symm) := by
  obtain ⟨E⟩ := zeroPlaneComparison p
  exact ⟨E.symm, fun i => Fin.elim0 i⟩

end Planar
end


/- Internal construction from DiskSpine. -/
section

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

end
end Planar
end


/- Internal construction from CollapseTools. -/
section

/- Internal supporting code for Alphabeta steps 3.1 and 4.1.
   We use a homotopy that preserves the collapsed relation instead of assuming
   a CW-pair collapse theorem. This lemma imposes no CW assumptions. -/
namespace Planar
open scoped unitInterval
open Topology

noncomputable def quotientEquivOfHomotopy {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : C(X, X))
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x y, R x y → f x = f y)
    (hH : ∀ t x y, R x y → Quot.mk R (H (t, x)) = Quot.mk R (H (t, y))) :
    ContinuousMap.HomotopyEquiv X (Quot R) := by
  let q : C(X, Quot R) := ⟨Quot.mk R, continuous_quot_mk⟩
  let g : C(Quot R, X) := ⟨Quot.lift f hf, continuous_quot_lift hf f.continuous⟩
  let K : unitInterval × Quot R → Quot R := fun tq =>
    Quot.lift (fun x => Quot.mk R (H (tq.1, x))) (hH tq.1) tq.2
  have hK : Continuous K := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact continuous_quot_mk.comp H.continuous
  let KH : (ContinuousMap.id (Quot R)).Homotopy (q.comp g) :=
    { toFun := K
      continuous_toFun := hK
      map_zero_left := by
        intro z
        induction z using Quot.ind with | _ x =>
          change Quot.mk R (H (0, x)) = Quot.mk R x
          exact congrArg (Quot.mk R) (H.map_zero_left x)
      map_one_left := by
        intro z
        induction z using Quot.ind with | _ x =>
          change Quot.mk R (H (1, x)) = Quot.mk R (f x)
          exact congrArg (Quot.mk R) (H.map_one_left x) }
  exact { toFun := q, invFun := g, left_inv := ⟨H.symm⟩, right_inv := ⟨KH.symm⟩ }

@[simp] theorem quotientEquivOfHomotopy_apply {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : C(X, X))
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x y, R x y → f x = f y)
    (hH : ∀ t x y, R x y → Quot.mk R (H (t, x)) = Quot.mk R (H (t, y)))
    (x : X) : quotientEquivOfHomotopy R f H hf hH x = Quot.mk R x := rfl


noncomputable def complexSpineHomeomorph {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :
    CSpine c ε a b ≃ₜ Spine (diskHeight c ε) a b :=
  Complex.equivRealProdCLM.toHomeomorph.subtype (fun _ => Iff.rfl)

noncomputable def complexLowerTreeHomeomorph {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :
    CTree c ε a b ≃ₜ Set.Icc a b :=
  ((complexSpineHomeomorph c ε a b).subtype (fun _ => Iff.rfl)).trans
    (lowerTreeHomeomorph (diskHeight c ε) (diskHeightData c ε).1
      (diskHeightData c ε).2.1 a b)

 theorem complexLowerTreeFacts {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (hab : a ≤ b) :
    IsClosed (CTree c ε a b) ∧ ContractibleSpace (CTree c ε a b) := by
  have facts := lowerTreeFacts (diskHeight c ε) (diskHeightData c ε).1
    (diskHeightData c ε).2.1 a b hab
  refine ⟨?_, ?_⟩
  · exact facts.1.preimage (complexSpineHomeomorph c ε a b).continuous
  · exact ((complexSpineHomeomorph c ε a b).subtype
      (fun _ => Iff.rfl)).contractibleSpace_iff.mpr facts.2

/- Explicit edge expansion. At time s, the upper edge has a tree segment
   of width s/(1+2s) at either end. The middle still runs right to left.
   The formulas are nonsingular at s=0, unlike normalized variable-length
   concatenation. Alphabeta 3.1 and 4.1, replacing its appeal to [F8]. -/
noncomputable def expandEdge {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) :
    C(unitInterval × unitInterval, X) := by
  let v : unitInterval × unitInterval → ℝ := fun su =>
    (1 + 2 * su.1.val) * su.2.val - su.1.val
  have hv : Continuous v := by dsimp [v]; fun_prop
  refine ⟨fun su => if v su ≤ 0 then ℓ (R - v su * (r - R))
      else if v su ≤ 1 then U.extend (v su)
      else ℓ (L + (v su - 1) * (r - L)), ?_⟩
  apply continuous_if_le hv continuous_const
    (ℓ.continuous.comp (by fun_prop)).continuousOn
  · apply Continuous.continuousOn
    apply continuous_if_le hv continuous_const
      (U.continuous_extend.comp hv).continuousOn
      (ℓ.continuous.comp (by fun_prop)).continuousOn
    intro su hs
    change U.extend (v su) = ℓ (L + (v su - 1) * (r - L))
    rw [hs]
    simp
  · intro su hs
    change ℓ (R - v su * (r - R)) =
      if v su ≤ 1 then U.extend (v su) else ℓ (L + (v su - 1) * (r - L))
    rw [hs]
    simp

 theorem expandEdge_zero {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (u : unitInterval) :
    expandEdge ℓ r R L U (0, u) = U u := by
  change (if (1 + 2 * (0 : ℝ)) * u.val - 0 ≤ 0 then
    ℓ (R - ((1 + 2 * 0) * u.val - 0) * (r - R)) else
    if (1 + 2 * 0) * u.val - 0 ≤ 1 then U.extend ((1 + 2 * 0) * u.val - 0)
    else ℓ (L + ((1 + 2 * 0) * u.val - 0 - 1) * (r - L))) = U u
  simp only [mul_zero, add_zero, one_mul, sub_zero]
  rw [ite_eq_left u.property.2]
  split_ifs with hu
  · have h : u = 0 := Subtype.ext (le_antisymm hu u.property.1)
    subst u
    simp
  · exact Path.extend_apply U u.property

 theorem expandEdge_left {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (s : unitInterval) :
    expandEdge ℓ r R L U (s, 0) = ℓ ((1 - s.val) * R + s.val * r) := by
  change (if (1 + 2 * s.val) * (0 : ℝ) - s.val ≤ 0 then
    ℓ (R - ((1 + 2 * s.val) * 0 - s.val) * (r - R)) else
    if (1 + 2 * s.val) * 0 - s.val ≤ 1 then U.extend ((1 + 2 * s.val) * 0 - s.val)
    else ℓ (L + ((1 + 2 * s.val) * 0 - s.val - 1) * (r - L))) = _
  simp only [mul_zero, zero_sub, neg_nonpos.mpr s.property.1, ↓reduceIte]
  congr 1
  ring

 theorem expandEdge_right {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (s : unitInterval) :
    expandEdge ℓ r R L U (s, 1) = ℓ ((1 - s.val) * L + s.val * r) := by
  change (if (1 + 2 * s.val) * (1 : ℝ) - s.val ≤ 0 then
    ℓ (R - ((1 + 2 * s.val) * 1 - s.val) * (r - R)) else
    if (1 + 2 * s.val) * 1 - s.val ≤ 1 then U.extend ((1 + 2 * s.val) * 1 - s.val)
    else ℓ (L + ((1 + 2 * s.val) * 1 - s.val - 1) * (r - L))) = _
  have hv : (1 + 2 * s.val) * 1 - s.val = 1 + s.val := by ring
  simp only [hv]
  rw [ite_eq_right (by linarith [s.property.1])]
  split_ifs with hs
  · have hz : s.val = 0 := by linarith [s.property.1]
    simp [hz]
  · congr 1
    ring

/- Alphabeta 5.1: after the outer stems and lower semicircle collapse,
   a round loop remains constant before and after its upper half. This gives
   a based Path.Homotopic witness, not just a fundamental-group equality. -/
noncomputable def positivePause : C(unitInterval, unitInterval) where
  toFun t := ⟨min 1 (max 0 (8 * t.val - 2)), by
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _⟩
  continuous_toFun := by fun_prop

 theorem positivePause_zero : positivePause 0 = 0 := by
  apply Subtype.ext
  norm_num [positivePause]

 theorem positivePause_one : positivePause 1 = 1 := by
  apply Subtype.ext
  norm_num [positivePause]

 theorem positivePause_homotopic {X : Type*} [TopologicalSpace X]
    {x : X} (p : Path x x) :
    (p.reparam positivePause positivePause.continuous positivePause_zero
      positivePause_one).Homotopic p :=
  ⟨(Path.Homotopy.reparam p positivePause positivePause.continuous
    positivePause_zero positivePause_one).symm⟩

/- The degenerate finite graph in step 3.1 is the whole lower interval.
   Arbitrary bounds a≤b, including a=b, are retained. -/
theorem diskHeight_zero (c : Fin 0 → ℝ) (ε x : ℝ) : diskHeight c ε x = 0 := by
  apply le_antisymm _ ((diskHeightData c ε).2.1 x)
  have h := ((diskHeightData c ε).2.2 x 0).mpr (fun i => Fin.elim0 i)
  simpa using h

 theorem zeroSpine_mem_tree (c : Fin 0 → ℝ) (ε a b : ℝ)
    (z : CSpine c ε a b) : z ∈ CTree c ε a b := by
  have h := z.property.2.2
  rw [diskHeight_zero] at h
  have hz : z.val.im = 0 := abs_eq_zero.mp h
  change z.val.im = -diskHeight c ε z.val.re
  rw [diskHeight_zero, neg_zero, hz]

noncomputable def zeroSpineHomeomorph (c : Fin 0 → ℝ) (ε a b : ℝ) :
    CSpine c ε a b ≃ₜ Set.Icc a b where
  toFun z := ⟨z.val.re, z.property.1, z.property.2.1⟩
  invFun x := ⟨Complex.ofReal x.val, x.property.1, x.property.2,
    by simp [diskHeight_zero]⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · have h := zeroSpine_mem_tree c ε a b z
      change z.val.im = -diskHeight c ε z.val.re at h
      simpa [diskHeight_zero] using h.symm
  right_inv _ := rfl
  continuous_toFun := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

theorem spineCollapse_zero (c : Fin 0 → ℝ) (ε a b : ℝ)
    (_hsep : Separated c ε) (hb : Bounds c ε a b) :
    ∃ e : ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b),
      (∀ z, e z = collapse z) ∧
      ∃ w : SpineQuot c ε a b ≃ₜ W 0,
        (∀ z ∈ CTree c ε a b, w (collapse z) = wedgePoint 0) ∧
        ∃ root : CSpine c ε a b, root ∈ CTree c ε a b ∧
          ∃ hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint 0,
          ∀ i : Fin 0, ∃ aᵢ : CSpine c ε a b, aᵢ ∈ CTree c ε a b ∧
            aᵢ.val = Complex.ofReal (c i) + Complex.ofReal ε ∧
            ∃ α : Path root aᵢ, (∀ t, α t ∈ CTree c ε a b) ∧
              ∃ γ : Path aᵢ aᵢ,
                (∀ t, (γ t).val = meridianValue (fun j => Complex.ofReal (c j)) i ε t) ∧
                (((α.trans γ).trans α.symm).map (e.trans w.toHomotopyEquiv).continuous).Homotopic
                  ((standardLoop i).cast hbase hbase) := by
  classical
  let root : CSpine c ε a b :=
    (zeroSpineHomeomorph c ε a b).symm ⟨a, le_rfl, hb.1⟩
  letI : ContractibleSpace (Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, le_rfl, hb.1⟩
  letI : ContractibleSpace (CSpine c ε a b) :=
    (zeroSpineHomeomorph c ε a b).contractibleSpace
  letI : Subsingleton (SpineQuot c ε a b) := ⟨by
    intro x y
    induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
        exact Quot.sound (Or.inr ⟨zeroSpine_mem_tree c ε a b x,
          zeroSpine_mem_tree c ε a b y⟩)⟩
  letI : Unique (SpineQuot c ε a b) :=
    ⟨⟨collapse root⟩, fun _ => Subsingleton.elim _ _⟩
  letI : Subsingleton (W 0) := ⟨fun x y =>
    zeroWedgeHomeomorph.injective (Subsingleton.elim _ _)⟩
  let e := Classical.choice (ContractibleSpace.hequiv
    (CSpine c ε a b) (SpineQuot c ε a b))
  let w : SpineQuot c ε a b ≃ₜ W 0 :=
    (Homeomorph.homeomorphOfUnique _ Unit).trans zeroWedgeHomeomorph.symm
  refine ⟨e, fun _ => Subsingleton.elim _ _, w, ?_, root,
    zeroSpine_mem_tree c ε a b root, ?_⟩
  · intro z _
    exact Subsingleton.elim _ _
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    intro i
    exact Fin.elim0 i

end Planar
end


/- Internal construction from SpineGeometry. -/
section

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

end Planar
end


/- Internal construction from SpineExpansion. -/
section

/- Alphabeta 3.1 and 4.1. Explicit inverse and homotopies for the actual
   lower-tree quotient. This replaces the source's CW-pair argument. -/
namespace Planar

noncomputable def spineTreeExpansion {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) : C(unitInterval × CSpine c ε a b, CSpine c ε a b) where
  toFun p := lowerSpinePoint c ε a b hb.1 ((1 - p.1.val) * p.2.val.re + p.1.val * a)
  continuous_toFun := (continuous_lowerSpinePoint c ε a b hb.1).comp (by fun_prop)

noncomputable def spineUpperExpansion {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(unitInterval × CSpine c ε a b, CSpine c ε a b) :=
  (expandEdge ⟨_, continuous_lowerSpinePoint c ε a b hb.1⟩ a (c i + ε) (c i - ε)
    (upperSpinePath hs hb i)).comp
      ⟨fun p => (p.1, upperSpineParameter c ε a b i p.2),
        continuous_fst.prodMk ((upperSpineParameter c ε a b i).continuous.comp continuous_snd)⟩

 theorem expansion_compatible {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (s : unitInterval) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) (ht : z ∈ CTree c ε a b) :
    spineUpperExpansion hs hb i (s, z) = spineTreeExpansion hb (s, z) := by
  obtain ⟨u, hu⟩ : ∃ u, upperSpinePoint hs hb i u = z :=
    by
      have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
        rw [upperSpinePoint_range hs hb i]
        exact hz
      exact hm
  subst z
  have hcases := upperSpinePiece_inter_tree hs i (upperSpinePoint hs hb i u) hz ht
  change c i + ε - 2 * ε * u.val = c i - ε ∨
    c i + ε - 2 * ε * u.val = c i + ε at hcases
  change expandEdge _ a (c i + ε) (c i - ε) _
    (s, upperSpineParameter c ε a b i (upperSpinePoint hs hb i u)) = _
  rw [upperSpineParameter_point hs hb i u]
  rcases hcases with h | h
  · have hu : u = 1 := by
      apply Subtype.ext
      change u.val = 1
      nlinarith [hs.1]
    subst u
    rw [expandEdge_right]
    change lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i - ε) + s.val * a) =
      lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε - 2 * ε * (1 : ℝ)) + s.val * a)
    congr 1
    ring
  · have hu : u = 0 := by
      apply Subtype.ext
      change u.val = 0
      nlinarith [hs.1]
    subst u
    rw [expandEdge_left]
    change lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε) + s.val * a) =
      lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε - 2 * ε * (0 : ℝ)) + s.val * a)
    congr 1
    ring

noncomputable def spineExpansionFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b)
    (p : unitInterval × CSpine c ε a b) : CSpine c ε a b := by
  classical
  exact if ht : p.2 ∈ CTree c ε a b then spineTreeExpansion hb p
    else spineUpperExpansion hs hb
      (Classical.choose ((spine_closed_cover c ε a b hs p.2).resolve_left ht)) p

 theorem spineExpansionFun_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (s, z) = spineTreeExpansion hb (s, z) := by
  simp [spineExpansionFun, ht]

 theorem spineExpansionFun_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (i : Fin k) (hz : z ∈ upperSpinePiece c ε a b i) :
    spineExpansionFun hs hb (s, z) = spineUpperExpansion hs hb i (s, z) := by
  classical
  by_cases ht : z ∈ CTree c ε a b
  · rw [spineExpansionFun_tree hs hb s z ht]
    exact (expansion_compatible hs hb i s z hz ht).symm
  · simp only [spineExpansionFun, ht, ↓reduceDIte]
    let h := (spine_closed_cover c ε a b hs z).resolve_left ht
    have hj := Classical.choose_spec h
    have he : Classical.choose h = i := by
      by_contra hne
      exact Set.disjoint_left.mp (upperSpinePiece_disjoint hs hne) hj hz
    change spineUpperExpansion hs hb (Classical.choose h) (s, z) = _
    rw [he]

 theorem continuous_spineExpansionFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : Continuous (spineExpansionFun hs hb) := by
  let pieces : Option (Fin k) → Set (unitInterval × CSpine c ε a b) := fun i =>
    match i with
    | none => {p | p.2 ∈ CTree c ε a b}
    | some i => {p | p.2 ∈ upperSpinePiece c ε a b i}
  apply finiteClosedPasting pieces _
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases spine_closed_cover c ε a b hs p.2 with ht | ⟨i, hi⟩
    · exact ⟨none, ht⟩
    · exact ⟨some i, hi⟩
  · intro i
    cases i with
    | none => exact (complexLowerTreeFacts c ε a b hb.1).1.preimage continuous_snd
    | some i => exact (upperSpinePiece_closed c ε a b i).preimage continuous_snd
  · intro i
    cases i with
    | none =>
      apply (spineTreeExpansion hb).continuous.continuousOn.congr
      intro p hp
      exact spineExpansionFun_tree hs hb p.1 p.2 hp
    | some i =>
      apply (spineUpperExpansion hs hb i).continuous.continuousOn.congr
      intro p hp
      exact spineExpansionFun_upper hs hb p.1 p.2 i hp

 theorem spineExpansionFun_zero {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b) :
    spineExpansionFun hs hb (0, z) = z := by
  rcases spine_closed_cover c ε a b hs z with ht | ⟨i, hi⟩
  · rw [spineExpansionFun_tree hs hb 0 z ht]
    change lowerSpinePoint c ε a b hb.1 ((1 - (0 : ℝ)) * z.val.re + (0 : ℝ) * a) = z
    simpa using lowerSpinePoint_retract c ε a b hb.1 z ht
  · rw [spineExpansionFun_upper hs hb 0 z i hi]
    change expandEdge _ a (c i + ε) (c i - ε) _
      (0, upperSpineParameter c ε a b i z) = z
    rw [expandEdge_zero]
    exact upperSpinePoint_parameter hs hb i z hi

 theorem spineExpansionFun_preserves_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (s, z) ∈ CTree c ε a b := by
  rw [spineExpansionFun_tree hs hb s z ht]
  exact lowerSpinePoint_mem_tree c ε a b hb.1 _

 theorem spineExpansionFun_one_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (1, z) = lowerSpinePoint c ε a b hb.1 a := by
  rw [spineExpansionFun_tree hs hb 1 z ht]
  change lowerSpinePoint c ε a b hb.1 ((1 - (1 : ℝ)) * z.val.re + (1 : ℝ) * a) = _
  simp

noncomputable def spineCollapseEquiv {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) :
    ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b) := by
  let f : C(CSpine c ε a b, CSpine c ε a b) :=
    ⟨fun z => spineExpansionFun hs hb (1, z),
      (continuous_spineExpansionFun hs hb).comp (continuous_const.prodMk continuous_id)⟩
  let H : (ContinuousMap.id (CSpine c ε a b)).Homotopy f :=
    { toFun := spineExpansionFun hs hb
      continuous_toFun := continuous_spineExpansionFun hs hb
      map_zero_left := spineExpansionFun_zero hs hb
      map_one_left := fun _ => rfl }
  apply quotientEquivOfHomotopy spineRel f H
  · intro x y hxy
    rcases hxy with he | ⟨hx, hy⟩
    · exact congrArg f he
    · exact (spineExpansionFun_one_tree hs hb x hx).trans
        (spineExpansionFun_one_tree hs hb y hy).symm
  · intro s x y hxy
    apply Quot.sound
    rcases hxy with he | ⟨hx, hy⟩
    · exact Or.inl (congrArg (fun z => H (s, z)) he)
    · exact Or.inr ⟨spineExpansionFun_preserves_tree hs hb s x hx,
        spineExpansionFun_preserves_tree hs hb s y hy⟩

@[simp] theorem spineCollapseEquiv_apply {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b) :
    spineCollapseEquiv hs hb z = collapse z := rfl

end Planar
end


/- Internal construction from SpineWedge. -/
section
namespace Planar

noncomputable def wedgeIncl {k : ℕ} (i : Fin k) : C(AddCircle (1 : ℝ), W k) :=
  ⟨fun t => Quot.mk _ (.inr (i,t)), continuous_quot_mk.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

 theorem wedgeIncl_zero {k : ℕ} (i : Fin k) : wedgeIncl i 0 = wedgePoint k := by
  exact Quot.sound (Or.inr ⟨rfl, trivial⟩)

 theorem wedgeIncl_one {k : ℕ} (i : Fin k) : wedgeIncl i ((1 : ℝ) : AddCircle (1 : ℝ)) = wedgePoint k := by
  rw [AddCircle.coe_period]
  exact wedgeIncl_zero i

 theorem upperParameter_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) (ht : z ∈ CTree c ε a b) :
    upperSpineParameter c ε a b i z = 0 ∨ upperSpineParameter c ε a b i z = 1 := by
  have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
    rw [upperSpinePoint_range hs hb i]; exact hz
  obtain ⟨u,rfl⟩ := hm
  rw [upperSpineParameter_point hs hb i u]
  have he := upperSpinePiece_inter_tree hs i _ hz ht
  change c i + ε - 2 * ε * u.val = c i - ε ∨
    c i + ε - 2 * ε * u.val = c i + ε at he
  rcases he with he | he
  · right; apply Subtype.ext; change u.val = 1; nlinarith [hs.1]
  · left; apply Subtype.ext; change u.val = 0; nlinarith [hs.1]

noncomputable def upperWedgeMap {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (i : Fin k) :
    C(CSpine c ε a b, W k) :=
  (wedgeIncl i).comp ⟨fun z => ((upperSpineParameter c ε a b i z).val : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.comp (upperSpineParameter c ε a b i).continuous)⟩

noncomputable def spineWedgeFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (z : CSpine c ε a b) : W k := by
  classical
  exact if ht : z ∈ CTree c ε a b then wedgePoint k
    else upperWedgeMap c ε a b
      (Classical.choose ((spine_closed_cover c ε a b hs z).resolve_left ht)) z

 theorem spineWedgeFun_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineWedgeFun hs z = wedgePoint k := by simp [spineWedgeFun, ht]

 theorem spineWedgeFun_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (i : Fin k) (hz : z ∈ upperSpinePiece c ε a b i) :
    spineWedgeFun hs z = upperWedgeMap c ε a b i z := by
  classical
  by_cases ht : z ∈ CTree c ε a b
  · rw [spineWedgeFun_tree hs z ht]
    change wedgePoint k = wedgeIncl i ((upperSpineParameter c ε a b i z).val : AddCircle (1 : ℝ))
    rcases upperParameter_tree hs hb i z hz ht with he | he
    · rw [he]; exact (wedgeIncl_zero i).symm
    · rw [he]; exact (wedgeIncl_one i).symm
  · simp only [spineWedgeFun, ht, ↓reduceDIte]
    let h := (spine_closed_cover c ε a b hs z).resolve_left ht
    have hj := Classical.choose_spec h
    have he : Classical.choose h = i := by
      by_contra hne
      exact Set.disjoint_left.mp (upperSpinePiece_disjoint hs hne) hj hz
    change upperWedgeMap c ε a b (Classical.choose h) z = _
    rw [he]

 theorem continuous_spineWedgeFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : Continuous (spineWedgeFun (a := a) (b := b) hs) := by
  let pieces : Option (Fin k) → Set (CSpine c ε a b) := fun i =>
    match i with | none => CTree c ε a b | some i => upperSpinePiece c ε a b i
  apply finiteClosedPasting pieces _
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases spine_closed_cover c ε a b hs z with ht | ⟨i,hi⟩
    · exact ⟨none,ht⟩
    · exact ⟨some i,hi⟩
  · intro i
    cases i with
    | none => exact (complexLowerTreeFacts c ε a b hb.1).1
    | some i => exact upperSpinePiece_closed c ε a b i
  · intro i
    cases i with
    | none =>
      apply continuous_const.continuousOn.congr
      intro z hz
      exact spineWedgeFun_tree hs z hz
    | some i =>
      apply (upperWedgeMap c ε a b i).continuous.continuousOn.congr
      intro z hz
      exact spineWedgeFun_upper hs hb z i hz

noncomputable def spineQuotToWedge {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(SpineQuot c ε a b, W k) := by
  let hr : ∀ z w : CSpine c ε a b, spineRel z w → spineWedgeFun hs z = spineWedgeFun hs w := by
    intro z w h
    rcases h with h | ⟨hz,hw⟩
    · exact congrArg _ h
    · rw [spineWedgeFun_tree hs z hz, spineWedgeFun_tree hs w hw]
  exact ⟨Quot.lift (spineWedgeFun hs) hr,
    continuous_quot_lift hr (continuous_spineWedgeFun hs hb)⟩

 theorem spineQuotToWedge_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (hz : z ∈ CTree c ε a b) : spineQuotToWedge hs hb (collapse z) = wedgePoint k :=
  spineWedgeFun_tree hs z hz

 theorem spineQuotToWedge_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    spineQuotToWedge hs hb (collapse (upperSpinePoint hs hb i u)) =
      wedgeIncl i (u.val : AddCircle (1 : ℝ)) := by
  change spineWedgeFun hs (upperSpinePoint hs hb i u) = _
  rw [spineWedgeFun_upper hs hb _ i
    ((upperSpinePoint_range hs hb i) ▸ Set.mem_range_self u)]
  change wedgeIncl i ((upperSpineParameter c ε a b i (upperSpinePoint hs hb i u)).val : AddCircle (1 : ℝ)) = _
  rw [upperSpineParameter_point hs hb i u]

/- The exact AddCircle quotient is used here, rather than a replacement
   circle type. The maps descend to the literal Planar.W of the obligation. -/
noncomputable def upperQuotLine {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(ℝ, SpineQuot c ε a b) :=
  ⟨fun t => collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one t)),
    continuous_quot_mk.comp ((continuous_upperSpinePoint hs hb i).comp
      (by fun_prop))⟩

 theorem upperQuotLine_zero_one {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    upperQuotLine hs hb i 0 = upperQuotLine hs hb i 1 := by
  change collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one 0)) =
    collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one 1))
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by ext; simp
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by ext; simp
  rw [h0,h1,upperSpinePoint_zero,upperSpinePoint_one]
  exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
    lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)

noncomputable def upperQuotCircle {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(AddCircle (1 : ℝ), SpineQuot c ε a b) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 (upperQuotLine hs hb i),
    AddCircle.liftIco_zero_continuous (upperQuotLine_zero_one hs hb i)
      (upperQuotLine hs hb i).continuous.continuousOn⟩

 theorem upperQuotCircle_coe_lt {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (u : unitInterval) (hu : u.val < 1) :
    upperQuotCircle hs hb i (u.val : AddCircle (1 : ℝ)) = collapse (upperSpinePoint hs hb i u) := by
  change AddCircle.liftIco (1 : ℝ) 0 (upperQuotLine hs hb i) (u.val : AddCircle (1 : ℝ)) = _
  rw [AddCircle.liftIco_zero_coe_apply ⟨u.property.1, hu⟩]
  change collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one u.val)) = _
  rw [Set.projIcc_val]

 theorem upperQuotCircle_apply {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    upperQuotCircle hs hb i (u.val : AddCircle (1 : ℝ)) = collapse (upperSpinePoint hs hb i u) := by
  by_cases hu : u.val < 1
  · exact upperQuotCircle_coe_lt hs hb i u hu
  · have he : u = 1 := by apply Subtype.ext; exact le_antisymm u.property.2 (le_of_not_gt hu)
    subst u
    change upperQuotCircle hs hb i ((1 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_period]
    have h0 := upperQuotCircle_coe_lt hs hb i 0 (by norm_num)
    change upperQuotCircle hs hb i 0 = _ at h0
    rw [h0,upperSpinePoint_zero,upperSpinePoint_one]
    exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
      lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)

noncomputable def wedgeToSpineQuot {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(W k, SpineQuot c ε a b) := by
  let root := lowerSpinePoint c ε a b hb.1 a
  let F : A k → SpineQuot c ε a b :=
    Sum.elim (fun _ => collapse root) (fun it => upperQuotCircle hs hb it.1 it.2)
  have hF : Continuous F := continuous_sum_dom.mpr ⟨continuous_const,
    continuous_prod_of_discrete_left.mpr (fun i => (upperQuotCircle hs hb i).continuous)⟩
  have hbase : ∀ x, isBase x → F x = collapse root := by
    intro x hx
    cases x with
    | inl u => rfl
    | inr it =>
      change it.2 = 0 at hx
      change upperQuotCircle hs hb it.1 it.2 = _
      rw [hx]
      have h0 := upperQuotCircle_apply hs hb it.1 0
      change upperQuotCircle hs hb it.1 0 = _ at h0
      rw [h0, upperSpinePoint_zero]
      exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
        lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)
  let hr : ∀ x y, wedgeRel x y → F x = F y := by
    intro x y h
    rcases h with he | ⟨hx,hy⟩
    · exact congrArg F he
    · exact (hbase x hx).trans (hbase y hy).symm
  exact ⟨Quot.lift F hr, continuous_quot_lift hr hF⟩

 theorem wedgeToSpineQuot_base {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) :
    wedgeToSpineQuot hs hb (wedgePoint k) =
      collapse (lowerSpinePoint c ε a b hb.1 a) := rfl

 theorem wedgeToSpineQuot_incl {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    wedgeToSpineQuot hs hb (wedgeIncl i (u.val : AddCircle (1 : ℝ))) =
      collapse (upperSpinePoint hs hb i u) := upperQuotCircle_apply hs hb i u

noncomputable def spineQuotWedgeHomeomorph {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : SpineQuot c ε a b ≃ₜ W k where
  toFun := spineQuotToWedge hs hb
  invFun := wedgeToSpineQuot hs hb
  continuous_toFun := (spineQuotToWedge hs hb).continuous
  continuous_invFun := (wedgeToSpineQuot hs hb).continuous
  left_inv := by
    intro z
    induction z using Quot.ind with | _ z =>
      rcases spine_closed_cover c ε a b hs z with ht | ⟨i,hi⟩
      · change wedgeToSpineQuot hs hb (spineQuotToWedge hs hb (collapse z)) = collapse z
        rw [spineQuotToWedge_tree hs hb z ht, wedgeToSpineQuot_base]
        exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _, ht⟩)
      · have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
          rw [upperSpinePoint_range hs hb i]; exact hi
        obtain ⟨u,rfl⟩ := hm
        change wedgeToSpineQuot hs hb (spineQuotToWedge hs hb (collapse _)) = collapse _
        rw [spineQuotToWedge_upper, wedgeToSpineQuot_incl]
  right_inv := by
    intro w
    induction w using Quot.ind with | _ x =>
      cases x with
      | inl u =>
        change spineQuotToWedge hs hb (wedgeToSpineQuot hs hb (wedgePoint k)) = wedgePoint k
        rw [wedgeToSpineQuot_base]
        exact spineQuotToWedge_tree hs hb _ (lowerSpinePoint_mem_tree _ _ _ _ hb.1 _)
      | inr it =>
        obtain ⟨u,hu⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective it.2
        let v : unitInterval := ⟨u.val, u.property.1, by simpa using u.property.2.le⟩
        have hv : (v.val : AddCircle (1 : ℝ)) = it.2 := hu
        change spineQuotToWedge hs hb (wedgeToSpineQuot hs hb (wedgeIncl it.1 it.2)) = wedgeIncl it.1 it.2
        rw [← hv, wedgeToSpineQuot_incl, spineQuotToWedge_upper]

end Planar
end


/- Internal construction from SpineMeridians. -/
section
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

end Planar
end


/- Internal construction from SpineCollapse. -/
section
namespace Planar

noncomputable def collapseToWedge {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(CSpine c ε a b, W k) :=
  ((spineCollapseEquiv hs hb).trans (spineQuotWedgeHomeomorph hs hb).toHomotopyEquiv).toFun

 theorem collapseToWedge_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (hz : z ∈ CTree c ε a b) : collapseToWedge hs hb z = wedgePoint k :=
  spineQuotToWedge_tree hs hb z hz

 theorem collapseToWedge_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    collapseToWedge hs hb (upperSpinePoint hs hb i u) = wedgeIncl i (u.val : AddCircle (1 : ℝ)) :=
  spineQuotToWedge_upper hs hb i u

 theorem spineRoundPath_mapped {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (hbase : collapseToWedge hs hb (lowerSpinePoint c ε a b hb.1 (c i + ε)) = wedgePoint k) :
    ((spineRoundPath hs hb i).map (collapseToWedge hs hb).continuous).Homotopic
      ((standardLoop i).cast hbase hbase) := by
  let p := (standardLoop i).cast hbase hbase
  have he : (spineRoundPath hs hb i).map (collapseToWedge hs hb).continuous =
      p.reparam roundUpperPhase roundUpperPhase.continuous roundUpperPhase_zero roundUpperPhase_one := by
    apply Path.ext
    funext t
    change collapseToWedge hs hb (spineRoundPoint hs hb i t) = standardLoop i (roundUpperPhase t)
    by_cases ht : t.val ≤ 1/2
    · rw [spineRoundPoint_upper hs hb i t ht, collapseToWedge_upper]
      rfl
    · rw [collapseToWedge_tree hs hb _ (spineRoundPoint_lower hs hb i t (le_of_not_ge ht))]
      have hp : roundUpperPhase t = 1 := by
        apply Subtype.ext
        change (1 - Real.cos (2 * Real.pi * min t.val (1/2))) / 2 = 1
        rw [min_eq_right (le_of_not_ge ht), show 2 * Real.pi * (1/2) = Real.pi by ring]
        simp
      rw [hp]
      exact (standardLoop i).target.symm
  rw [he]
  exact ⟨(Path.Homotopy.reparam p roundUpperPhase roundUpperPhase.continuous
    roundUpperPhase_zero roundUpperPhase_one).symm⟩

noncomputable def spineStem {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) (i : Fin k) :
    Path (lowerSpinePoint c ε a b hb.1 a) (lowerSpinePoint c ε a b hb.1 (c i + ε)) where
  toFun t := lowerSpinePoint c ε a b hb.1 ((1 - t.val) * a + t.val * (c i + ε))
  continuous_toFun := (continuous_lowerSpinePoint c ε a b hb.1).comp (by fun_prop)
  source' := by simp
  target' := by simp

 theorem spineStem_mem_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) (i : Fin k) (t : unitInterval) :
    spineStem hb i t ∈ CTree c ε a b := lowerSpinePoint_mem_tree _ _ _ _ hb.1 _

 theorem spineMeridian_whiskered {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (hbase : collapseToWedge hs hb (lowerSpinePoint c ε a b hb.1 a) = wedgePoint k) :
    ((((spineStem hb i).trans (spineRoundPath hs hb i)).trans (spineStem hb i).symm).map
      (collapseToWedge hs hb).continuous).Homotopic ((standardLoop i).cast hbase hbase) := by
  let f := collapseToWedge hs hb
  let α := spineStem hb i
  let γ := spineRoundPath hs hb i
  have hi : f (lowerSpinePoint c ε a b hb.1 (c i + ε)) = wedgePoint k :=
    collapseToWedge_tree hs hb _ (lowerSpinePoint_mem_tree _ _ _ _ hb.1 _)
  have hα : α.map f.continuous = (Path.refl (wedgePoint k)).cast hbase hi := by
    apply Path.ext
    funext t
    exact collapseToWedge_tree hs hb _ (spineStem_mem_tree hb i t)
  have hα' : α.symm.map f.continuous = (Path.refl (wedgePoint k)).cast hi hbase := by
    apply Path.ext
    funext t
    exact collapseToWedge_tree hs hb _ (spineStem_mem_tree hb i (unitInterval.symm t))
  have hγ : (γ.map f.continuous).Homotopic ((standardLoop i).cast hi hi) :=
    spineRoundPath_mapped hs hb i hi
  have h := ((Path.Homotopic.refl (α.map f.continuous)).hcomp hγ).hcomp
    (Path.Homotopic.refl (α.symm.map f.continuous))
  rw [hα,hα'] at h
  have hc := ((Path.Homotopic.trans_refl ((Path.refl (wedgePoint k)).trans (standardLoop i))).trans
    (Path.Homotopic.refl_trans (standardLoop i))).pathCast hbase hbase
  change (((α.trans γ).trans α.symm).map f.continuous).Homotopic _
  rw [Path.map_trans, Path.map_trans, hα, hα']
  exact h.trans hc

/- Alphabeta 3.1, 4.1, 5.1. All bounds remain arbitrary, and the empty
   family is handled by the same construction. No CW collapse is assumed. -/
theorem missingSpineCollapse : MissingSpineCollapse := by
  intro k c ε a b hs hb
  let e := spineCollapseEquiv hs hb
  let w := spineQuotWedgeHomeomorph hs hb
  let root := lowerSpinePoint c ε a b hb.1 a
  have htroot : root ∈ CTree c ε a b := lowerSpinePoint_mem_tree _ _ _ _ hb.1 _
  have hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint k :=
    collapseToWedge_tree hs hb root htroot
  refine ⟨e, spineCollapseEquiv_apply hs hb, w, ?_, root, htroot, hbase, ?_⟩
  · intro z hz
    exact spineQuotToWedge_tree hs hb z hz
  · intro i
    let aᵢ := lowerSpinePoint c ε a b hb.1 (c i + ε)
    refine ⟨aᵢ, lowerSpinePoint_mem_tree _ _ _ _ hb.1 _, ?_,
      spineStem hb i, spineStem_mem_tree hb i, spineRoundPath hs hb i, fun _ => rfl, ?_⟩
    · change (lowerSpinePoint c ε a b hb.1 (c i + ε)).val = _
      rw [lowerSpinePoint_val c ε a b hb.1
        ⟨by linarith [(hb.2 i).1, hs.1], (hb.2 i).2⟩, (diskHeight_endpoint hs i).2]
      apply Complex.ext <;> simp
    · exact spineMeridian_whiskered hs hb i hbase

end Planar
end


/- Internal construction from RoundTransport. -/
section

noncomputable section
open scoped unitInterval

namespace Meridian.Cylinder

-- Reverse the family parameter, keeping the orientation of each circle.
def reverse {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {c : Path a a} {d : Path b b} (C : Meridian.Cylinder c d) :
    Meridian.Cylinder d c where
  H := ⟨fun st => C.H (unitInterval.symm st.1, st.2),
    C.H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩
  start t := by simpa using C.finish t
  finish t := by simpa using C.start t
  seam s := C.seam (unitInterval.symm s)

-- Two cylinders give the displayed boundary relation with the concatenated seam.
theorem boundary_trans {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    {l₀ : Path a a} {l₁ : Path b b} {l₂ : Path c c}
    (C : Meridian.Cylinder l₀ l₁) (D : Meridian.Cylinder l₁ l₂) :
    (l₀.trans (C.seamPath.trans D.seamPath)).Homotopic
      ((C.seamPath.trans D.seamPath).trans l₂) := by
  apply Path.Homotopic.Quotient.eq.mp
  have hC := Path.Homotopic.Quotient.eq.mpr C.boundary
  have hD := Path.Homotopic.Quotient.eq.mpr D.boundary
  simp only [Path.Homotopic.Quotient.mk_trans] at hC hD ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, hC,
    Path.Homotopic.Quotient.trans_assoc, hD,
    ← Path.Homotopic.Quotient.trans_assoc]

end Meridian.Cylinder

namespace Planar

-- Explicit maps between the two literal complement subtypes.
def univComplementHomeomorph {k : ℕ} (p : Fin k → ℂ) :
    Meridian.X Set.univ p ≃ₜ Complement p where
  toFun z := ⟨z.val, z.property.2⟩
  invFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/- Alphabeta steps 1.2 and 5.1 inspire the chart transfer; step 1.3 supplies
   the isolated target disk. The actual chart is the horizontal shear followed
   by a polynomial vertical shear, as required by the accepted obligation.
   We use its explicit centered family, not an orientation-only assertion.
   Compactness caps the SOURCE radius by its own closed isolation radius and
   controls the entire image family inside the target disk. A second cylinder
   expands the resulting small round circle to exactly the requested epsilon.
   Its seam, concatenated with the chart seam, records the moving basepoint. -/
theorem roundMeridianTransport : MissingRoundMeridianTransport := by
  intro k p c s q h hp hpq hh ε hsep i
  let target : Fin k → ℂ := fun j => Complex.ofReal (c j)
  let e := complementHomeomorph p target h hpq
  let B := univComplementHomeomorph p
  let B' := univComplementHomeomorph target
  have htiso : Meridian.Isolates Set.univ target i ε := by
    intro z hz
    exact ⟨Set.mem_univ _, separated_isolates hsep i z hz⟩
  obtain ⟨R, hR, hRiso⟩ := Meridian.exists_isolates isOpen_univ p hp
    (fun _ => Set.mem_univ _) i
  let A := chartAnchored (h (p i)) ((p i).re + s * (p i).im) s q
  obtain ⟨r, hr, hrR, hrε, hb⟩ := A.small_capped hsep.1 hR
  have hsiso : Meridian.Isolates Set.univ p i r :=
    fun z hz => hRiso z (hz.trans hrR)
  have hsmalliso : Meridian.Isolates Set.univ target i r :=
    fun z hz => htiso z (hz.trans hrε)
  let a := B (Meridian.roundBase hr hsiso)
  let γ : Path a a := (Meridian.roundPath hr hsiso).map B.continuous
  let a' := B' (Meridian.roundBase hsep.1 htiso)
  let γ' : Path a' a' := (Meridian.roundPath hsep.1 htiso).map B'.continuous
  let a₁ := B' (Meridian.roundBase hr hsmalliso)
  let γ₁ : Path a₁ a₁ := (Meridian.roundPath hr hsmalliso).map B'.continuous
  have hmem (u t : unitInterval) := A.mem (hpq i) hr htiso hb u t
  let C : Meridian.Cylinder (γ.map e.continuous) γ₁ := {
    H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * Meridian.u st.2),
      (hmem st.1 st.2).2⟩, by unfold Meridian.u; fun_prop⟩
    start := by
      intro t
      apply Subtype.ext
      change A.F (0, Complex.ofReal r * Meridian.u t) =
        h (Meridian.round (p i) r t)
      exact chartAnchored_start h s q hh (p i) _
    finish := by
      intro t
      apply Subtype.ext
      change A.F (1, Complex.ofReal r * Meridian.u t) =
        Meridian.round (target i) r t
      rw [A.finish, hpq i]
      rfl
    seam := by intro u; apply Subtype.ext; simp }
  let D : Meridian.Cylinder γ₁ γ' :=
    ((Meridian.radiusCylinder hsep.1 hr hrε htiso).map ⟨B', B'.continuous⟩).reverse
  refine ⟨r, hr, (fun z hz j hj => (hsiso z hz).2 j hj), a, γ, ?_,
    a', γ', ?_, C.seamPath.trans D.seamPath, C.boundary_trans D⟩
  · constructor
    · exact Meridian.roundBase_val hr hsiso
    · intro t; rfl
  · constructor
    · exact Meridian.roundBase_val hsep.1 htiso
    · intro t; rfl


end Planar
end
end


/- Internal construction from Composition. -/
section

/- Internal composition for Alphabeta steps 1.2, 4.1, 5.1.
   Departure: keep all homotopies at Path.Homotopic, including the moving
   basepoint seam, instead of invoking a fundamental-group calculation. -/
set_option backward.isDefEq.respectTransparency false

namespace Planar
open Path.Homotopic

private theorem seam_conjugate {X : Type*} [TopologicalSpace X]
    {a b : X} {P : Path a a} {Q : Path b b} (δ : Path a b)
    (h : (P.trans δ).Homotopic (δ.trans Q)) :
    P.Homotopic ((δ.trans Q).trans δ.symm) := by
  have hc : ((P.trans δ).trans δ.symm).Homotopic P :=
    (trans_assoc P δ δ.symm).trans
      (((Path.Homotopic.refl P).hcomp (trans_symm δ)).trans (trans_refl P))
  exact hc.symm.trans (h.hcomp (Path.Homotopic.refl δ.symm))

private theorem unseam {X : Type*} [TopologicalSpace X]
    {a b : X} {P : Path a a} {Q : Path b b} (δ : Path a b)
    (h : (P.trans δ).Homotopic (δ.trans Q)) :
    Q.Homotopic ((δ.symm.trans P).trans δ) := by
  have hc : (δ.symm.trans (δ.trans Q)).Homotopic Q :=
    (trans_assoc δ.symm δ Q).symm.trans
      (((symm_trans δ).hcomp (Path.Homotopic.refl Q)).trans (refl_trans Q))
  exact hc.symm.trans (((Path.Homotopic.refl δ.symm).hcomp h.symm).trans
    (trans_assoc δ.symm P δ).symm)

private theorem join_whiskers {X : Type*} [TopologicalSpace X]
    {a b c : X} (η : Path a b) (α : Path b c) (γ : Path c c) :
    ((η.trans ((α.trans γ).trans α.symm)).trans η.symm).Homotopic
      (((η.trans α).trans γ).trans (η.trans α).symm) := by
  rw [Path.trans_symm]
  exact ((trans_assoc η (α.trans γ) α.symm).symm.hcomp (Path.Homotopic.refl η.symm)).trans
    (((trans_assoc η α γ).symm.hcomp (Path.Homotopic.refl α.symm)).hcomp (Path.Homotopic.refl η.symm) |>.trans
      (trans_assoc ((η.trans α).trans γ) α.symm η.symm))

-- The inverse homotopy supplies a path e⁻¹(e x) → x. No fixed-basepoint
-- hypothesis on this homotopy is needed: map_trans_evalAt handles its seam.
private theorem inverse_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {y : Y}
    (hx : e x = y) (L : Path x x) (σ : Path y y)
    (h : (L.map e.continuous).Homotopic (σ.cast hx hx)) :
    ∃ η : Path (e.symm y) x,
      (σ.map e.symm.continuous).Homotopic ((η.trans L).trans η.symm) := by
  subst y
  let H := e.left_inv.some
  let η := H.evalAt x
  refine ⟨η, ?_⟩
  have hn := Path.Homotopic.map_trans_evalAt H L
  have hn' : (((L.map e.continuous).map e.symm.continuous).trans η).Homotopic
      (η.trans L) := by
    change ((L.map (e.invFun.continuous.comp e.continuous)).trans η).Homotopic
      (η.trans (L.map continuous_id)) at hn
    have hid : L.map (ContinuousMap.id X).continuous = L := by ext t; rfl
    rw [hid] at hn
    simpa only [Path.map_map] using hn
  have hm := (h.map e.invFun).symm
  simp only [Path.cast_rfl_rfl] at hm
  exact hm.trans (seam_conjugate η hn')

-- Alphabeta 4.1 composes the geometric equivalences; 5.1 tracks the loops.
-- D, C, T remain explicit proposition arguments, never axioms or instances.
theorem comparison_of_inputs
    (D : MissingDiskSpineComparison) (C : MissingSpineCollapse)
    (T : MissingRoundMeridianTransport) : PlaneComparison := by
  intro k p hp
  cases k with
  | zero => exact zero_comparison p
  | succ n =>
    obtain ⟨s, q, c, h, hc, hpq, hformula⟩ := exists_lineStraightening p hp
    obtain ⟨ε, a, b, hsep, hbounds⟩ := exists_separated_bounds c hc
    obtain ⟨d, hdval, hdret⟩ := D (n+1) c ε a b hsep hbounds
    obtain ⟨e, he, w, hw, root, hroot, hbase, hloops⟩ :=
      C (n+1) c ε a b hsep hbounds
    let F := e.trans w.toHomotopyEquiv
    let H := complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq
    let G := F.symm.trans d.symm
    let E := G.trans H.symm.toHomotopyEquiv
    refine ⟨E, ?_⟩
    intro i
    obtain ⟨aᵢ, haiTree, hai, α, hα, γ, hγ, hloop⟩ := hloops i
    obtain ⟨η, hη⟩ := inverse_loop F hbase ((α.trans γ).trans α.symm)
      (standardLoop i) hloop
    have hsp := hη.trans (join_whiskers η α γ)
    let β := (η.trans α).map d.symm.continuous
    let γX := γ.map d.symm.continuous
    have hstraight : ((standardLoop i).map G.continuous).Homotopic
        ((β.trans γX).trans β.symm) := by
      simpa only [β, γX, Path.map_map, Path.map_trans, ← Path.map_symm] using hsp.map d.invFun
    obtain ⟨r, hr, hiso, ar, γr, hround, a', γ', hround', δ, ht⟩ :=
      T (n+1) p c s q h hp hpq hformula ε hsep i
    have ha' : a' = d.symm aᵢ := by
      apply Subtype.ext
      exact hround'.1.trans ((hdval aᵢ).trans hai).symm
    subst a'
    have heqγ : γ' = γX := by
      apply Path.ext
      funext t
      apply Subtype.ext
      exact (hround'.2 t).trans ((hdval (γ t)).trans (hγ t)).symm
    subst γ'
    have hback := unseam δ ht
    have hconj := ((Path.Homotopic.refl β).hcomp hback).hcomp
      (Path.Homotopic.refl β.symm)
    have hj := join_whiskers β δ.symm (γr.map H.continuous)
    simp only [Path.symm_symm] at hj
    have hnew := hstraight.trans (hconj.trans hj)
    let αr : Path (E (wedgePoint (n+1))) ar :=
      ((β.trans δ.symm).map H.symm.continuous).cast rfl (H.symm_apply_apply ar).symm
    refine ⟨r, hr, hiso, ar, hround.1, αr, γr, hround.2, ?_⟩
    have hm := hnew.map ⟨H.symm, H.symm.continuous⟩
    have heq :
        ((((β.trans δ.symm).trans (γr.map H.continuous)).trans
          (β.trans δ.symm).symm).map H.symm.continuous) =
          ((αr.trans γr).trans αr.symm) := by
      apply Path.ext
      funext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply,
        Path.symm_apply, Path.cast_coe, αr]
      split_ifs <;> first | rfl | exact H.symm_apply_apply _
    rw [heq] at hm
    simpa only [Path.map_map] using hm

end Planar
end

end FinitePlanarProof


theorem FinitePlanarRoundMeridianBouquetComparison : (∀ (k : Nat) (p : Fin k → Complex), Function.Injective p →
  let X := {z : Complex // z ∈ (Set.univ : Set Complex) ∧ z ∉ Set.range p};
  let A := Sum Unit (Fin k × AddCircle (1 : Real));
  let isBase : A → Prop := fun a =>
    match a with
    | Sum.inl _ => True
    | Sum.inr v => v.2 = 0;
  let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b);
  let W := Quot R;
  let w₀ : W := Quot.mk R (Sum.inl ());
  let incl : Fin k → AddCircle (1 : Real) → W :=
    fun i t => Quot.mk R (Sum.inr (i, t));
  let hIncl : ∀ i : Fin k, Continuous (incl i) := fun i =>
    Continuous.comp continuous_quot_mk
      (Continuous.comp continuous_inr
        (Continuous.prodMk continuous_const continuous_id));
  let σ : (i : Fin k) → Path w₀ w₀ := fun i =>
    { toFun := fun t => incl i (t.val : AddCircle (1 : Real))
      continuous_toFun :=
        (hIncl i).comp
          ((AddCircle.continuous_mk' (1 : Real)).comp continuous_subtype_val)
      source' := by
        change Quot.mk R (Sum.inr (i, ((0 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_zero]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩)
      target' := by
        change Quot.mk R (Sum.inr (i, ((1 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_period]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩) };
  ∃ E : ContinuousMap.HomotopyEquiv W X,
    ∀ i : Fin k, ∃ r : Real, 0 < r ∧
      (∀ z : Complex, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
      ∃ a : X, a.val = p i + Complex.ofReal r ∧
        ∃ α : Path (E w₀) a, ∃ c : Path a a,
          (∀ t : Set.Icc (0 : Real) 1,
            (c t).val = p i + Complex.ofReal r *
              Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
          Path.Homotopic (Path.map (σ i) E.continuous)
            (Path.trans (Path.trans α c) (Path.symm α))) :=
(by
  -- Alphabeta 1.2--5.1: substitute the three proved geometric inputs.
  have D : FinitePlanarProof.Planar.MissingDiskSpineComparison :=
    FinitePlanarProof.Planar.missingDiskSpineComparison
  have C : FinitePlanarProof.Planar.MissingSpineCollapse :=
    FinitePlanarProof.Planar.missingSpineCollapse
  have T : FinitePlanarProof.Planar.MissingRoundMeridianTransport :=
    FinitePlanarProof.Planar.roundMeridianTransport
  exact FinitePlanarProof.Planar.export_comparison
    (FinitePlanarProof.Planar.comparison_of_inputs D C T))
