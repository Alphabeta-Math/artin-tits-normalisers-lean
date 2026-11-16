import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.GroupTheory.FreeGroup.Basic
import PresentationComplex.Bouquet

open unitInterval
noncomputable section

namespace ExactWedge

def A (k : ℕ) := Unit ⊕ (Fin k × AddCircle (1 : ℝ))
instance (k : ℕ) : TopologicalSpace (A k) := inferInstanceAs (TopologicalSpace (Unit ⊕ (Fin k × AddCircle (1 : ℝ))))

def isBase {k : ℕ} : A k → Prop
  | .inl _ => True
  | .inr v => v.2 = 0

def R {k : ℕ} (a b : A k) : Prop := a = b ∨ (isBase a ∧ isBase b)
abbrev W (k : ℕ) := Quot (@R k)
def w0 (k : ℕ) : W k := Quot.mk _ (.inl ())

def incl {k : ℕ} (i : Fin k) (x : AddCircle (1 : ℝ)) : W k :=
  Quot.mk _ (.inr (i, x))

theorem continuous_incl {k : ℕ} (i : Fin k) : Continuous (incl i) :=
  continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))

@[simp] theorem incl_zero {k : ℕ} (i : Fin k) : incl i 0 = w0 k :=
  Quot.sound (Or.inr ⟨rfl, trivial⟩)

def sigma {k : ℕ} (i : Fin k) : Path (w0 k) (w0 k) where
  toFun t := incl i (t.val : AddCircle (1 : ℝ))
  continuous_toFun := (continuous_incl i).comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)
  source' := by simp
  target' := by
    change incl i ((1 : ℝ) : AddCircle (1 : ℝ)) = w0 k
    rw [AddCircle.coe_period]
    exact incl_zero i

@[simp] theorem sigma_apply {k : ℕ} (i : Fin k) (t : I) :
    sigma i t = Quot.mk (@R k) (.inr (i, (t.val : AddCircle (1 : ℝ)))) := rfl

def standardLoop : Path (0 : AddCircle (1 : ℝ)) 0 := AddCircle.zsmulLoop 1 0 1

@[simp] theorem standardLoop_apply (t : I) :
    standardLoop t = (t.val : AddCircle (1 : ℝ)) := by
  change (AddCircle.zsmulLoop (1 : ℝ) 0 1) t = _
  rw [AddCircle.zsmulLoop_apply]
  simp

theorem standardLoop_winding :
    AddCircle.windingNumber (FundamentalGroup.fromPath (.mk standardLoop)) = 1 := by
  exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 1

theorem sigma_eq_map_standardLoop {k : ℕ} (i : Fin k) :
    sigma i = (standardLoop.map (continuous_incl i)).cast
      (incl_zero i).symm (incl_zero i).symm := by
  ext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, standardLoop_apply]
  rfl

def generator {k : ℕ} (i : Fin k) : FundamentalGroup (W k) (w0 k) :=
  FundamentalGroup.fromPath (.mk (sigma i))

noncomputable def loopMap (k : ℕ) : FreeGroup (Fin k) →* FundamentalGroup (W k) (w0 k) :=
  FreeGroup.lift generator

@[simp] theorem loopMap_of {k : ℕ} (i : Fin k) :
    loopMap k (FreeGroup.of i) = FundamentalGroup.fromPath (.mk (sigma i)) :=
  FreeGroup.lift_apply_of

instance : Subsingleton (W 0) := by
  constructor
  intro x y
  induction x using Quot.inductionOn with | h a =>
    induction y using Quot.inductionOn with | h b =>
      cases a with
      | inl u =>
        cases b with
        | inl v => rfl
        | inr v => exact Fin.elim0 v.1
      | inr v => exact Fin.elim0 v.1

def zeroHomeo : W 0 ≃ₜ Unit where
  toFun _ := ()
  invFun _ := w0 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

end ExactWedge

namespace ExactWedge
open FiniteGraphFreeGroup PresentationComplex

abbrev B (k : ℕ) := PresentationComplex.Bouquet (Fin k)

def toWPre (k : ℕ) : graphRealizationPre (Vertex (Fin k)) → W k :=
  Sum.elim (fun _ => w0 k)
    (fun z => incl (graphEdgeUnderlying z.1).hom (z.2.val : AddCircle (1 : ℝ)))

theorem continuous_toWPre (k : ℕ) : Continuous (toWPre k) := by
  unfold toWPre
  apply Continuous.sumElim
  · exact continuous_const
  · apply continuous_sigma
    intro e
    exact (continuous_incl (graphEdgeUnderlying e).hom).comp
      ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

theorem toWPre_respects {k : ℕ} {a b : graphRealizationPre (Vertex (Fin k))}
    (h : Relation.EqvGen graphRealizationGenerator a b) : toWPre k a = toWPre k b := by
  induction h with
  | rel a b h =>
    cases h with
    | source e => exact incl_zero e.hom
    | target e =>
      change incl e.hom ((1 : ℝ) : AddCircle (1 : ℝ)) = w0 k
      rw [AddCircle.coe_period]
      exact incl_zero e.hom
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def toW (k : ℕ) : B k → W k := Quotient.lift (toWPre k) (fun _ _ h => toWPre_respects h)

theorem continuous_toW (k : ℕ) : Continuous (toW k) :=
  continuous_quot_lift _ (continuous_toWPre k)

@[simp] theorem toW_base (k : ℕ) : toW k (base (Fin k)) = w0 k := rfl

@[simp] theorem toW_edgeLoop {k : ℕ} (i : Fin k) (t : I) :
    toW k (edgeLoop i t) = sigma i t := rfl

-- Descend each actual interval cell through the circle's endpoint quotient.
def circleToB {k : ℕ} (i : Fin k) : AddCircle (1 : ℝ) → B k :=
  (Quot.lift (fun t : Set.Icc (0 : ℝ) (0 + 1) => edgeLoop i ⟨t.val, by simpa using t.property⟩)
    (by
      intro a b h
      cases h
      simpa using (edgeLoop i).source.trans (edgeLoop i).target.symm)) ∘
    (AddCircle.homeoIccQuot (1 : ℝ) 0)

theorem continuous_circleToB {k : ℕ} (i : Fin k) : Continuous (circleToB i) := by
  apply Continuous.comp _ (AddCircle.homeoIccQuot (1 : ℝ) 0).continuous
  apply continuous_quot_lift
  exact (edgeLoop i).continuous.comp (continuous_subtype_val.subtype_mk _)

@[simp] theorem circleToB_coe {k : ℕ} (i : Fin k) (t : I) :
    circleToB i (t.val : AddCircle (1 : ℝ)) = edgeLoop i t := by
  let u : Set.Icc (0 : ℝ) (0 + 1) := ⟨t.val, by simpa using t.property⟩
  have hu : (AddCircle.homeoIccQuot (1 : ℝ) 0).symm (Quot.mk _ u) =
      (t.val : AddCircle (1 : ℝ)) := rfl
  rw [circleToB, Function.comp_apply, ← hu, Homeomorph.apply_symm_apply]

@[simp] theorem circleToB_zero {k : ℕ} (i : Fin k) :
    circleToB i 0 = base (Fin k) := by
  simpa using (circleToB_coe i (0 : I)).trans (edgeLoop i).source

def fromWPre (k : ℕ) : A k → B k :=
  Sum.elim (fun _ => base (Fin k)) (fun v => circleToB v.1 v.2)

theorem fromWPre_of_base {k : ℕ} {a : A k} (h : isBase a) :
    fromWPre k a = base (Fin k) := by
  cases a with
  | inl u => rfl
  | inr v =>
    change v.2 = 0 at h
    simp [fromWPre, h]

theorem fromWPre_respects {k : ℕ} {a b : A k} (h : R a b) :
    fromWPre k a = fromWPre k b := by
  rcases h with rfl | ⟨ha, hb⟩
  · rfl
  · exact (fromWPre_of_base ha).trans (fromWPre_of_base hb).symm

def fromW (k : ℕ) : W k → B k := Quot.lift (fromWPre k) (fun _ _ h => fromWPre_respects h)

theorem continuous_fromWPre (k : ℕ) : Continuous (fromWPre k) := by
  unfold fromWPre
  apply Continuous.sumElim
  · exact continuous_const
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    exact continuous_circleToB i

theorem continuous_fromW (k : ℕ) : Continuous (fromW k) :=
  continuous_quot_lift _ (continuous_fromWPre k)

@[simp] theorem fromW_w0 (k : ℕ) : fromW k (w0 k) = base (Fin k) := rfl

@[simp] theorem fromW_incl {k : ℕ} (i : Fin k) (x : AddCircle (1 : ℝ)) :
    fromW k (incl i x) = circleToB i x := rfl

end ExactWedge

namespace ExactWedge
open FiniteGraphFreeGroup PresentationComplex

theorem toW_fromW (k : ℕ) (x : W k) : toW k (fromW k x) = x := by
  induction x using Quot.inductionOn with | h a =>
    cases a with
    | inl u => rfl
    | inr v =>
      rcases v with ⟨i, c⟩
      change toW k (circleToB i c) = incl i c
      let h := AddCircle.homeoIccQuot (1 : ℝ) 0
      obtain ⟨q, rfl⟩ := h.symm.surjective c
      induction q using Quot.inductionOn with | h t =>
        change toW k (circleToB i (t.val : AddCircle (1 : ℝ))) = _
        rw [circleToB_coe i ⟨t.val, by simpa using t.property⟩]
        rfl

theorem fromW_toW (k : ℕ) (x : B k) : fromW k (toW k x) = x := by
  induction x using Quotient.inductionOn with | h a =>
    cases a with
    | inl v =>
      change base (Fin k) = graphVertex (graphVertexUnderlying v)
      exact congrArg graphVertex (Subsingleton.elim _ _)
    | inr v =>
      rcases v with ⟨e, t⟩
      change circleToB (graphEdgeUnderlying e).hom (t.val : AddCircle (1 : ℝ)) = _
      rw [circleToB_coe]
      change edgeLoop (graphEdgeUnderlying e).hom t =
        graphRealizationQuotient (Sum.inr ⟨graphDiscreteEdge (graphEdgeUnderlying e), t⟩)
      generalize graphEdgeUnderlying e = q
      rcases q with ⟨a, b, i⟩
      cases a
      cases b
      rfl

def bouquetHomeo (k : ℕ) : B k ≃ₜ W k where
  toFun := toW k
  invFun := fromW k
  left_inv := fromW_toW k
  right_inv := toW_fromW k
  continuous_toFun := continuous_toW k
  continuous_invFun := continuous_fromW k

end ExactWedge

namespace ExactWedge
open PresentationComplex

noncomputable def homeoPi1 (k : ℕ) :
    FundamentalGroup (B k) (base (Fin k)) ≃* FundamentalGroup (W k) (w0 k) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv
    (bouquetHomeo k).toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk (base (Fin k)))

noncomputable def e (k : ℕ) : FreeGroup (Fin k) ≃* FundamentalGroup (W k) (w0 k) :=
  (PresentationComplex.freeGroupEquiv (Fin k)).trans (homeoPi1 k)

@[simp] theorem e_of {k : ℕ} (i : Fin k) :
    e k (FreeGroup.of i) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i)) := by
  rw [e, MulEquiv.trans_apply, PresentationComplex.freeGroupEquiv_of]
  rfl

theorem loopMap_eq_e (k : ℕ) : loopMap k = (e k).toMonoidHom := by
  apply FreeGroup.lift.symm.injective
  funext i
  change loopMap k (FreeGroup.of i) = e k (FreeGroup.of i)
  rw [loopMap_of, e_of]

theorem fundamentalGroup_calculation (k : ℕ) :
    ∃ e : FreeGroup (Fin k) ≃* FundamentalGroup (W k) (w0 k),
      ∀ i : Fin k, e (FreeGroup.of i) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i)) :=
  ⟨e k, fun i => e_of i⟩

end ExactWedge

namespace ExactWedge

theorem fundamentalGroup_zero_subsingleton :
    Subsingleton (FundamentalGroup (W 0) (w0 0)) :=
  ⟨fun _ _ => (e 0).symm.injective (Subsingleton.elim _ _)⟩

-- This theorem uses the literal accepted quotient, with its inferred quotient topology.
theorem exactQuotientF2 (k : ℕ) :
    let A : Type := Sum Unit (Fin k × AddCircle (1 : ℝ))
    let isBase : A → Prop := fun a => match a with
      | .inl _ => True
      | .inr v => v.2 = 0
    let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b)
    let W : Type := Quot R
    ∃ w0 : W, ∃ sigma : Fin k → Path w0 w0,
      (∀ (i : Fin k) (t : I), sigma i t = Quot.mk R (.inr (i, (t.val : AddCircle (1 : ℝ))))) ∧
      (∃ e : FreeGroup (Fin k) ≃* FundamentalGroup W w0,
        ∀ i : Fin k, e (FreeGroup.of i) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (sigma i))) ∧
      (k = 0 → Nonempty (W ≃ₜ Unit)) := by
  refine ⟨w0 k, sigma, fun _ _ => rfl, ⟨e k, fun i => e_of i⟩, ?_⟩
  intro hk
  subst k
  exact ⟨zeroHomeo⟩

#print axioms e
#print axioms e_of
#print axioms bouquetHomeo
#print axioms zeroHomeo
#print axioms standardLoop_winding
#print axioms exactQuotientF2
end ExactWedge
