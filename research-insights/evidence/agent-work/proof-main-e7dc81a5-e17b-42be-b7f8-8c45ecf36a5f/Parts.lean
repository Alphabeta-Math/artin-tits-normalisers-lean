import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 1000000

namespace AffineSliceWork

open ArtinNormalisers.Theorem18

/- https://alphabetamath.cc/item/thm-cg-affine-gram-classification-and-euclidean-realization,
   proof 1.2, using the slice supplier's steps 1.1--1.3 and 4.1.
   These are internal local-block artifacts, not a proof of the parent.
   We use the already proved geometric representation and its contragredient,
   rather than constructing another representation from a presentation.
   No literature defect is needed for these local coordinate calculations.
   Literature-defect record: the parent's Sources.references entry for
   M. W. Davis, https://people.math.osu.edu/davis.12/davisbook.pdf,
   Appendix C, Lemma C.3.1 (printed pp. 436--438), explicitly says:
   "its proof uses positive semidefiniteness where one line says positive
   definiteness". Evidence and scope are the source's quoted wording slip,
   not a new claim about the accepted endpoint. Disposition: none of the
   local blocks invokes that lemma; classification work must supply its
   own semidefinite inequalities, as in the portal enumeration step 2.4. -/

theorem radical_fixed {S : Type} (M : CoxeterMatrix S) (δ : S →₀ ℝ)
    (hδ : δ ∈ LinearMap.ker M.geometricForm) (w : M.Group) :
    M.toCoxeterSystem.geometricRepresentation w δ = δ := by
  have hz : M.geometricForm δ = 0 := hδ
  induction w using M.toCoxeterSystem.simple_induction with
  | one => simp
  | mul u v hu hv => rw [map_mul, mul_apply_eq_comp, hv, hu]
  | simple s =>
    rw [M.toCoxeterSystem.geometricRepresentation_simple, M.geometricReflection_apply]
    have hs : M.geometricForm (Finsupp.single s 1) δ = 0 := by
      rw [M.geometricForm_comm]
      exact congrArg (fun f : Module.Dual ℝ (S →₀ ℝ) => f (Finsupp.single s 1)) hz
    simp [hs]

theorem slice_action {S : Type} (M : CoxeterMatrix S) (δ : S →₀ ℝ)
    (hδ : δ ∈ LinearMap.ker M.geometricForm) :
    let E := {f : Dual S // f δ = 1};
    ∃ act : M.Group →* Equiv.Perm E,
      ∀ w f, (act w f).val = dualAction M w f.val := by
  classical
  let E := {f : Dual S // f δ = 1}
  have hp (w : M.Group) (f : E) : dualAction M w f.val δ = 1 := by
    rw [dualAction_apply, radical_fixed M δ hδ w⁻¹]
    exact f.property
  let act (w : M.Group) : Equiv.Perm E :=
    { toFun f := ⟨dualAction M w f.val, hp w f⟩
      invFun f := ⟨dualAction M w⁻¹ f.val, hp w⁻¹ f⟩
      left_inv f := by
        apply Subtype.ext
        change dualAction M w⁻¹ (dualAction M w f.val) = f.val
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv f := by
        apply Subtype.ext
        change dualAction M w (dualAction M w⁻¹ f.val) = f.val
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  refine ⟨{ toFun := act, map_one' := ?_, map_mul' := ?_ }, fun _ _ => rfl⟩
  · apply Equiv.ext
    intro f
    apply Subtype.ext
    change dualAction M 1 f.val = f.val
    rw [map_one, one_apply_eq_self]
  · intro u v
    apply Equiv.ext
    intro f
    apply Subtype.ext
    change dualAction M (u * v) f.val = dualAction M u (dualAction M v f.val)
    rw [map_mul, mul_apply_eq_comp]

-- Supplier step 1.2: finite support suffices for the affine relation.
theorem affine_relation {S : Type} (δ : S →₀ ℝ)
    (f : {f : Dual S // f δ = 1}) :
    δ.sum (fun s a => a * f.val (Finsupp.single s 1)) = 1 := by
  have hd : δ.sum (fun s a => a • Finsupp.single s (1 : ℝ)) = δ := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using Finsupp.sum_single δ
  calc
    δ.sum (fun s a => a * f.val (Finsupp.single s 1)) =
        f.val (δ.sum (fun s a => a • Finsupp.single s (1 : ℝ))) := by
      simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    _ = f.val δ := congrArg f.val hd
    _ = 1 := f.property

-- Supplier step 1.3: construct coordinate vertices directly, without choice.
theorem coordinate_vertices {S : Type} [DecidableEq S] (δ : S →₀ ℝ) (hδ : ∀ s, 0 < δ s) :
    let E := {f : Dual S // f δ = 1};
    ∃ vertex : S → E,
      ∀ s t, (vertex s).val (Finsupp.single t 1) = if t = s then (δ s)⁻¹ else 0 := by
  classical
  let q (s : S) : Dual S := (δ s)⁻¹ • Finsupp.lapply s
  have hq (s : S) : q s δ = 1 := by
    change (δ s)⁻¹ * δ s = 1
    exact inv_mul_cancel₀ (ne_of_gt (hδ s))
  refine ⟨fun s => ⟨q s, hq s⟩, ?_⟩
  intro s t
  change (δ s)⁻¹ * (Finsupp.single t (1 : ℝ)) s = _
  by_cases ht : t = s
  · subst t; simp
  · simp [ht, Ne.symm ht]

-- Supplier step 4.1: the reflection formula holds in the entire dual space.
theorem dual_simple_formula {S : Type} (M : CoxeterMatrix S)
    (s : S) (f : Dual S) :
    dualAction M (M.simple s) f =
      f - (2 * f (Finsupp.single s 1)) • M.geometricForm (Finsupp.single s 1) := by
  apply LinearMap.ext
  intro v
  rw [dualAction_apply, ← CoxeterMatrix.toCoxeterSystem_simple,
    M.toCoxeterSystem.inv_simple, M.toCoxeterSystem.geometricRepresentation_simple,
    M.geometricReflection_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

-- Slice supplier 4.1: this proved stabilizer result has no finite-group premise.
theorem strict_stabilizer {S : Type} (M : CoxeterMatrix S) (f : Dual S)
    (hf : ∀ s, 0 < f (Finsupp.single s 1)) (w : M.Group)
    (hw : dualAction M w f = f) : w = 1 := by
  have hd : ArtinNormalisers.Landmark1.IsDominant f := fun s => (hf s).le
  have hz : ArtinNormalisers.Landmark1.zeroIndices f = ∅ := by
    ext s
    simp only [ArtinNormalisers.Landmark1.zeroIndices, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    exact ne_of_gt (hf s)
  have hm := (ArtinNormalisers.Landmark1.dominant_fixed_iff M hd w).mp hw
  rw [hz] at hm
  simpa only [ArtinNormalisers.Artin.coxeterParabolic, Set.image_empty,
    Subgroup.closure_empty, Subgroup.mem_bot] using hm

-- Parent step 3.1: dominant-to-dominant uniqueness is already proved in
-- the imported chamber library. Coverage remains a separate missing input.
theorem closed_domain_unique {S : Type} (M : CoxeterMatrix S)
    (f g : Dual S) (hf : ∀ s, 0 ≤ f (Finsupp.single s 1))
    (hg : ∀ s, 0 ≤ g (Finsupp.single s 1))
    (w : M.Group) (hw : dualAction M w f = g) : f = g := by
  have he := ArtinNormalisers.Chamber3.dominant_translate_eq M hf w (hw.symm ▸ hg)
  exact he.symm.trans hw

end AffineSliceWork

#print axioms AffineSliceWork.radical_fixed
#print axioms AffineSliceWork.slice_action
#print axioms AffineSliceWork.affine_relation
#print axioms AffineSliceWork.coordinate_vertices
#print axioms AffineSliceWork.dual_simple_formula
#print axioms AffineSliceWork.strict_stabilizer
#print axioms AffineSliceWork.closed_domain_unique
