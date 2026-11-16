import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.GroupTheory.FreeGroup.Basic

open unitInterval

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
