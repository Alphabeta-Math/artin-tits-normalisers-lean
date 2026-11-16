/- Proof fragment distributed under Apache-2.0. The adapted mathlib
   neighborhood lemma retains its source attribution below. -/
import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Proofs.RelativeLocalFiniteness

/- Original local proof fragments. Inspiration: Alphabeta Math,
   Potential solution 01, numbered argument 5, D-classical.
   No nonempty-J normalizer comparison is used. -/
namespace ClassicalGeometryFragment
open ArtinNormalisers.Theorem18
variable {S : Type} [Finite S] (M : CoxeterMatrix S)

abbrev E := Dual S

def chamber : Set (E (S := S)) := {f | ∀ s, 0 ≤ f (simpleRoot s)}
def cone : Set (E (S := S)) :=
  {f | ∃ (w : M.Group) (g : E (S := S)), g ∈ chamber ∧ dualAction M w g = f}
abbrev X := {p : E (S := S) × E (S := S) //
  p.1 ∈ interior (cone M) ∧ p.2 ∈ interior (cone M) ∧
  ∀ r ∈ roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)}

noncomputable def dualHomeomorph (w : M.Group) : E (S := S) ≃ₜ E (S := S) where
  toFun := dualAction M w
  invFun := dualAction M w⁻¹
  left_inv f := by simp [← mul_apply_eq_comp, ← map_mul]
  right_inv f := by simp [← mul_apply_eq_comp, ← map_mul]
  continuous_toFun := continuous_dualAction M w
  continuous_invFun := continuous_dualAction M w⁻¹

lemma image_cone (w : M.Group) : dualAction M w '' cone M = cone M := by
  ext f
  constructor
  · rintro ⟨_, ⟨v, g, hg, rfl⟩, rfl⟩
    exact ⟨w * v, g, hg, by rw [map_mul, mul_apply_eq_comp]⟩
  · rintro ⟨v, g, hg, rfl⟩
    refine ⟨dualAction M (w⁻¹ * v) g, ⟨w⁻¹ * v, g, hg, rfl⟩, ?_⟩
    simp [← mul_apply_eq_comp, ← map_mul]

lemma action_mem_interior (w : M.Group) {f : E (S := S)}
    (hf : f ∈ interior (cone M)) : dualAction M w f ∈ interior (cone M) := by
  have he := (dualHomeomorph M w).image_interior (cone M)
  change dualAction M w '' interior (cone M) = interior (dualAction M w '' cone M) at he
  rw [image_cone] at he
  rw [← he]
  exact ⟨f, hf, rfl⟩

lemma transformed_root (w : M.Group) {r : Vector S} (hr : r ∈ roots M) :
    M.toCoxeterSystem.geometricRepresentation w r ∈ roots M := by
  obtain ⟨v, s, rfl⟩ := hr
  exact ⟨w * v, s, by simp [root, map_mul, mul_apply_eq_comp]⟩

@[instance_reducible] noncomputable def action : MulAction M.Group (X M) where
  smul w p := ⟨(dualAction M w p.val.1, dualAction M w p.val.2),
    action_mem_interior M w p.property.1,
    action_mem_interior M w p.property.2.1,
    by
      intro r hr hzero
      apply p.property.2.2 _ (transformed_root M w⁻¹ hr)
      simpa only [dualAction_apply] using hzero⟩
  one_smul p := Subtype.ext (by
    change (dualAction M 1 p.val.1, dualAction M 1 p.val.2) = p.val
    simp)
  mul_smul w v p := Subtype.ext (by
    change (dualAction M (w * v) p.val.1, dualAction M (w * v) p.val.2) =
      (dualAction M w (dualAction M v p.val.1), dualAction M w (dualAction M v p.val.2))
    simp only [map_mul, mul_apply_eq_comp])

noncomputable instance : MulAction M.Group (X M) := action M

@[simp]theorem smul_val (w : M.Group) (p : X M) :
    (w • p).val = (dualAction M w p.val.1, dualAction M w p.val.2) := rfl

instance : ContinuousConstSMul M.Group (X M) where
  continuous_const_smul w :=
    (((continuous_dualAction M w).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_dualAction M w).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

lemma group_countable : Countable M.Group :=
  M.toCoxeterSystem.wordProd_surjective.countable

lemma regular_point_fixed {f : E (S := S)} (hf : f ∈ cone M)
    (hreg : ∀ r ∈ roots M, f r ≠ 0) (w : M.Group) (hw : dualAction M w f = f) : w = 1 := by
  obtain ⟨v, g, hg, rfl⟩ := hf
  have hzero : ArtinNormalisers.Landmark1.zeroIndices g = ∅ := by
    ext s
    simp only [ArtinNormalisers.Landmark1.zeroIndices, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    intro hs
    apply hreg (root M v s) ⟨v, s, rfl⟩
    simpa [root, dualAction_pairing] using hs
  have hc := (ArtinNormalisers.Chamber3.dualAction_stabilizer_conjugate M v g w).mp hw
  have hm := (ArtinNormalisers.Landmark1.dominant_fixed_iff M hg (v⁻¹ * w * v)).mp hc
  rw [hzero] at hm
  have he : v⁻¹ * w * v = 1 := by
    simpa [ArtinNormalisers.Artin.coxeterParabolic] using hm
  have := congrArg (fun a : M.Group => v * a * v⁻¹) he
  simpa [mul_assoc] using this

lemma exists_regular_pencil (p : X M) :
    ∃ t : ℝ, p.val.1 + t • p.val.2 ∈ interior (cone M) ∧
      ∀ r ∈ roots M, (p.val.1 + t • p.val.2) r ≠ 0 := by
  classical
  let := group_countable M
  let bad : Set ℝ := Set.range (fun q : M.Group × S =>
    -(p.val.1 (root M q.1 q.2)) / (p.val.2 (root M q.1 q.2)))
  have hc : bad.Countable := Set.countable_range _
  let O : Set ℝ := {t | p.val.1 + t • p.val.2 ∈ interior (cone M)}
  have hopen : IsOpen O := isOpen_interior.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hne : O.Nonempty := ⟨0, by simpa [O] using p.property.1⟩
  obtain ⟨t, htO, ht⟩ := (hc.dense_compl ℝ).inter_open_nonempty O hopen hne
  refine ⟨t, htO, ?_⟩
  rintro r ⟨w, s, rfl⟩ hz
  change p.val.1 (root M w s) + t * p.val.2 (root M w s) = 0 at hz
  by_cases hy : p.val.2 (root M w s) = 0
  · apply p.property.2.2 _ ⟨w, s, rfl⟩
    exact ⟨by simpa [hy] using hz, hy⟩
  · apply ht
    refine ⟨(w, s), ?_⟩
    dsimp
    apply (div_eq_iff hy).mpr
    linarith

theorem free (w : M.Group) (p : X M) (hw : w • p = p) : w = 1 := by
  have hx := congrArg (fun q : X M => q.val.1) hw
  have hy := congrArg (fun q : X M => q.val.2) hw
  change dualAction M w p.val.1 = p.val.1 at hx
  change dualAction M w p.val.2 = p.val.2 at hy
  obtain ⟨t, ht, hreg⟩ := exists_regular_pencil M p
  apply regular_point_fixed M (interior_subset ht) hreg w
  rw [map_add, map_smul, hx, hy]

instance : IsCancelSMul M.Group (X M) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr (free M)

/-- This is a precise remaining Coxeter-geometric obligation, not an axiom. -/
def InteriorTransporters : Prop :=
  ∀ (K L : Set (E (S := S))), IsCompact K → IsCompact L →
    K ⊆ interior (cone M) → L ⊆ interior (cone M) →
    Set.Finite {w : M.Group | (dualAction M w '' K ∩ L).Nonempty}

/-- Finite chamber labels on compact subsets of the interior. This is the
missing classical finite-parabolic / local-chamber-finiteness interface. -/
def CompactChambers : Prop :=
  ∀ K : Set (E (S := S)), IsCompact K → K ⊆ interior (cone M) →
    Set.Finite {w : M.Group | (dualAction M w '' chamber ∩ K).Nonempty}

lemma interiorTransporters_of_compactChambers (h : CompactChambers M) :
    InteriorTransporters M := by
  intro K L hK hL hKI hLI
  let A := {a : M.Group | (dualAction M a '' chamber ∩ K).Nonempty}
  let B := {b : M.Group | (dualAction M b '' chamber ∩ L).Nonempty}
  apply (((h L hL hLI).prod (h K hK hKI)).image
    (fun q : M.Group × M.Group => q.1 * q.2⁻¹)).subset
  rintro w ⟨_, ⟨k, hk, rfl⟩, hwk⟩
  obtain ⟨a, g, hg, rfl⟩ := interior_subset (hKI hk)
  refine ⟨(w * a, a), ⟨?_, ?_⟩, by simp [mul_assoc]⟩
  · refine ⟨dualAction M w (dualAction M a g), ⟨g, hg, ?_⟩, hwk⟩
    rw [map_mul, mul_apply_eq_comp]
  · exact ⟨dualAction M a g, ⟨g, hg, rfl⟩, hk⟩

lemma finite_stabilizer_of_interiorTransporters (h : InteriorTransporters M)
    {f : E (S := S)} (hf : f ∈ interior (cone M)) :
    Set.Finite {w : M.Group | dualAction M w f = f} := by
  apply (h {f} {f} isCompact_singleton isCompact_singleton
    (Set.singleton_subset_iff.mpr hf) (Set.singleton_subset_iff.mpr hf)).subset
  intro w hw
  exact ⟨f, ⟨f, Set.mem_singleton f, hw⟩, Set.mem_singleton f⟩

lemma properlyDiscontinuous_of_interiorTransporters (h : InteriorTransporters M) :
    ProperlyDiscontinuousSMul M.Group (X M) := by
  constructor
  intro K L hK hL
  let fst : X M → E (S := S) := fun p => p.val.1
  have hc : Continuous fst := continuous_fst.comp continuous_subtype_val
  apply (h (fst '' K) (fst '' L) (hK.image hc) (hL.image hc)
    (by rintro _ ⟨p, hp, rfl⟩; exact p.property.1)
    (by rintro _ ⟨p, hp, rfl⟩; exact p.property.1)).subset
  rintro w ⟨_, ⟨p, hp, rfl⟩, hwp⟩
  exact ⟨fst (w • p), ⟨fst p, ⟨p, hp, rfl⟩, rfl⟩, ⟨w • p, hwp, rfl⟩⟩

/-- Adapted from mathlib's
`ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self`, Apache-2.0,
revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9,
Mathlib/Topology/Algebra/ConstMulAction.lean:571.
A neighborhood with finitely many movers suffices; local compactness of T
is unnecessary when an equivariant projection supplies this neighborhood. -/
lemma nhds_stabilizer_of_finite_movers
    {G T : Type*} [Group G] [TopologicalSpace T] [T2Space T]
    [MulAction G T] [ContinuousConstSMul G T] (x : T)
    (V : Set T) (hV : V ∈ nhds x)
    (hfinite : Set.Finite {g : G | ((g • ·) '' V ∩ V).Nonempty}) :
    ∃ U ∈ nhds x, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g • x = x := by
  classical
  let F := {g : G | ((g • ·) '' V ∩ V).Nonempty ∧ g • x ≠ x}
  have : Finite F := hfinite.subset fun _ => And.left
  choose u v hu hv hd using fun g : F => t2_separation_nhds g.property.2
  refine ⟨V ∩ ⋂ g : F, (g.val • ·) ⁻¹' u g ∩ v g,
    Filter.inter_mem hV (Filter.iInter_mem.mpr fun g =>
      Filter.inter_mem ((continuous_const_smul _).continuousAt (hu g)) (hv g)), ?_⟩
  rintro g ⟨_, ⟨z, hz, rfl⟩, hgz⟩
  by_contra hn
  rw [Set.mem_inter_iff, Set.mem_iInter] at hz hgz
  let a : F := ⟨g, ⟨_, ⟨z, hz.1, rfl⟩, hgz.1⟩, hn⟩
  exact (hd a).le_bot ⟨(hz.2 a).1, (hgz.2 a).2⟩

/-- The actual quotient covering follows from properness on the interior;
there is no local-compactness assumption on X in this reduction. -/
lemma quotientCovering_of_interiorTransporters (h : InteriorTransporters M) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel M.Group (X M))) M.Group := by
  classical
  let Y := {f : E (S := S) // f ∈ interior (cone M)}
  have : LocallyCompactSpace (E (S := S)) :=
    dualCoordinatesHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : LocallyCompactSpace Y := isOpen_interior.locallyCompactSpace
  let fst : X M → Y := fun p => ⟨p.val.1, p.property.1⟩
  have hc : Continuous fst := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  refine { toIsQuotientMap := isQuotientMap_quotient_mk'
           toContinuousConstSMul := inferInstance
           apply_eq_iff_mem_orbit := Quotient.eq''
           disjoint := ?_ }
  intro p
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (fst p)
  let V := fst ⁻¹' K
  have hV : V ∈ nhds p := hc.continuousAt hKn
  have hval : Continuous (Subtype.val : Y → E (S := S)) := continuous_subtype_val
  have hF := h (Subtype.val '' K) (Subtype.val '' K) (hK.image hval) (hK.image hval)
    (by rintro _ ⟨f, hf, rfl⟩; exact f.property)
    (by rintro _ ⟨f, hf, rfl⟩; exact f.property)
  have hfin : Set.Finite {w : M.Group | ((w • ·) '' V ∩ V).Nonempty} := by
    apply hF.subset
    rintro w ⟨_, ⟨z, hz, rfl⟩, hwz⟩
    exact ⟨(w • z).val.1, ⟨z.val.1, ⟨fst z, hz, rfl⟩, rfl⟩,
      ⟨fst (w • z), hwz, rfl⟩⟩
  obtain ⟨U, hU, hfix⟩ := nhds_stabilizer_of_finite_movers p V hV hfin
  exact ⟨U, hU, fun w hw => free M w p (hfix w hw)⟩

/-- Request thistheorem as the remaining standalone boundary. No proof of
this Prop is asserted here and no axiom or sorry is introduced. -/
def RemainingGeometry : Prop := CompactChambers M ∧ PathConnectedSpace (X M)

theorem geometry_of_remaining (h : RemainingGeometry M) :
    (∀ (w : M.Group) (p : X M), w • p = p → w = 1) ∧
    ProperlyDiscontinuousSMul M.Group (X M) ∧ PathConnectedSpace (X M) ∧
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel M.Group (X M))) M.Group :=
  ⟨free M, properlyDiscontinuous_of_interiorTransporters M
      (interiorTransporters_of_compactChambers M h.1), h.2,
    quotientCovering_of_interiorTransporters M
      (interiorTransporters_of_compactChambers M h.1)⟩

theorem accepted_geometry_of_remaining (h : RemainingGeometry M) :
    ∃ act : MulAction M.Group (X M),
      letI : MulAction M.Group (X M) := act
      (∀ (w : M.Group) (p : X M),
        (w • p).val = (dualAction M w p.val.1, dualAction M w p.val.2)) ∧
      (∀ (w : M.Group) (p : X M), w • p = p → w = 1) ∧
      ProperlyDiscontinuousSMul M.Group (X M) ∧ PathConnectedSpace (X M) ∧
      IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel M.Group (X M))) M.Group := by
  refine ⟨action M, ?_⟩
  exact ⟨smul_val M, geometry_of_remaining M h⟩

#print axioms accepted_geometry_of_remaining
#print axioms free
#print axioms quotientCovering_of_interiorTransporters
#print axioms geometry_of_remaining
#print axioms RelativeLocalFiniteness

end ClassicalGeometryFragment
