import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

noncomputable section

namespace ResearchProofs.ClassicalDiagonal

open ArtinNormalisers.Theorem18

variable {S : Type} (M : CoxeterMatrix S)

/-- These are precisely the chamber, orbit union, and subtype in the accepted endpoint. -/
def C : Set (Dual S) := {f | ∀ s : S, 0 ≤ f (simpleRoot s)}
def U : Set (Dual S) :=
  {f | ∃ (w : M.Group) (g : Dual S), g ∈ C ∧ dualAction M w g = f}
abbrev I : Set (Dual S) := interior (U M)
abbrev X := {p : Dual S × Dual S // p.1 ∈ I M ∧ p.2 ∈ I M ∧
  ∀ r ∈ roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)}

theorem C_eq_dominant : C (S := S) = {f | ArtinNormalisers.Landmark1.IsDominant f} := rfl

/-- An orbit union is invariant under the representation, in every Coxeter type. -/
theorem dualAction_mem_U (w : M.Group) {f : Dual S} (hf : f ∈ U M) :
    dualAction M w f ∈ U M := by
  obtain ⟨v, g, hg, rfl⟩ := hf
  refine ⟨w * v, g, hg, ?_⟩
  rw [map_mul, mul_apply_eq_comp]

theorem dualAction_mem_U_iff (w : M.Group) (f : Dual S) :
    dualAction M w f ∈ U M ↔ f ∈ U M := by
  constructor
  · intro hf
    have h := dualAction_mem_U M w⁻¹ hf
    simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self] using h
  · exact dualAction_mem_U M w

/-- Continuous inverse maps are supplied by the existing contragredient action. -/
noncomputable def dualHomeomorph (w : M.Group) : Dual S ≃ₜ Dual S where
  toFun := dualAction M w
  invFun := dualAction M w⁻¹
  left_inv f := by
    simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]
  right_inv f := by
    simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self]
  continuous_toFun := continuous_dualAction M w
  continuous_invFun := continuous_dualAction M w⁻¹

theorem dualAction_mem_I_iff (w : M.Group) (f : Dual S) :
    dualAction M w f ∈ I M ↔ f ∈ I M := by
  change f ∈ (dualHomeomorph M w) ⁻¹' interior (U M) ↔ f ∈ interior (U M)
  rw [(dualHomeomorph M w).preimage_interior]
  have hU : (dualHomeomorph M w) ⁻¹' U M = U M := by
    ext g
    exact dualAction_mem_U_iff M w g
  rw [hU]

/-- Pull roots back by w⁻¹; both evaluations are pulled back by the same map. -/
theorem dualAction_preserves_root_avoidance (w : M.Group) {p : Dual S × Dual S}
    (hp : ∀ r ∈ roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)) :
    ∀ r ∈ roots M,
      ¬(dualAction M w p.1 r = 0 ∧ dualAction M w p.2 r = 0) := by
  intro r hr hz
  apply hp _ (geometricAction_mem_roots M w⁻¹ hr)
  simpa only [dualAction_apply] using hz

theorem diagonal_preserves_X (w : M.Group) (x : X M) :
    (dualAction M w x.val.1, dualAction M w x.val.2) ∈
      {p : Dual S × Dual S | p.1 ∈ I M ∧ p.2 ∈ I M ∧
        ∀ r ∈ roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)} :=
  ⟨(dualAction_mem_I_iff M w x.val.1).mpr x.property.1,
   (dualAction_mem_I_iff M w x.val.2).mpr x.property.2.1,
   dualAction_preserves_root_avoidance M w x.property.2.2⟩

/-- The diagonal action on the exact accepted subtype; no finite-W assumption. -/
@[instance_reducible]
noncomputable def action : MulAction M.Group (X M) where
  smul w x := ⟨(dualAction M w x.val.1, dualAction M w x.val.2),
    diagonal_preserves_X M w x⟩
  one_smul x := by
    apply Subtype.ext
    change (dualAction M 1 x.val.1, dualAction M 1 x.val.2) = x.val
    simp only [map_one, one_apply_eq_self]
  mul_smul w v x := by
    apply Subtype.ext
    change (dualAction M (w * v) x.val.1, dualAction M (w * v) x.val.2) =
      (dualAction M w (dualAction M v x.val.1),
       dualAction M w (dualAction M v x.val.2))
    simp only [map_mul, mul_apply_eq_comp]

/-- Exact formula requested for the action in the accepted endpoint. -/
theorem action_formula :
    letI : MulAction M.Group (X M) := action M
    ∀ (w : M.Group) (x : X M),
      (w • x).val = (dualAction M w x.val.1, dualAction M w x.val.2) := by
  intro w x
  rfl

theorem continuous_action (w : M.Group) :
    letI : MulAction M.Group (X M) := action M
    Continuous (fun x : X M => w • x) := by
  let : MulAction M.Group (X M) := action M
  have h₁ : Continuous (fun x : X M => dualAction M w x.val.1) :=
    (continuous_dualAction M w).comp (continuous_fst.comp continuous_subtype_val)
  have h₂ : Continuous (fun x : X M => dualAction M w x.val.2) :=
    (continuous_dualAction M w).comp (continuous_snd.comp continuous_subtype_val)
  exact (h₁.prodMk h₂).subtype_mk _

/-- Direct insertion at the existential action binder of the accepted endpoint. -/
theorem exact_action [Finite S] :
    let W := CoxeterMatrix.Group M
    let E := ArtinNormalisers.Theorem18.Dual S
    let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}
    let U : Set E := {f | ∃ (w : W) (g : E), g ∈ C ∧
      ArtinNormalisers.Theorem18.dualAction M w g = f}
    let I : Set E := interior U
    let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
      ∀ r ∈ ArtinNormalisers.Theorem18.roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)}
    ∃ action : MulAction W X,
      letI : MulAction W X := action
      ∀ (w : W) (x : X), (w • x).val =
        (ArtinNormalisers.Theorem18.dualAction M w x.val.1,
         ArtinNormalisers.Theorem18.dualAction M w x.val.2) := by
  exact ⟨action M, action_formula M⟩

#print axioms exact_action
#print axioms dualAction_mem_I_iff
#print axioms dualAction_preserves_root_avoidance
#print axioms continuous_action

end ResearchProofs.ClassicalDiagonal
