import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000
namespace WhiteheadParent
set_option autoImplicit false

namespace WhiteheadInternal

/- Potential solution 01, step 11 and D-triangulation: this constructs only
   the canonical weak topology. The existence of a smooth triangulation is
   a separate construction; a topology alone supplies no triangulation. -/
@[instance_reducible] def finalTopology {ι : Type} (S : ι → Type) [∀ i, TopologicalSpace (S i)]
    (X : Type) (f : ∀ i, S i → X) : TopologicalSpace X where
  IsOpen U := ∀ i, IsOpen (f i ⁻¹' U)
  isOpen_univ := by intro i; simp
  isOpen_inter := by
    intro U W hU hW i
    exact (hU i).inter (hW i)
  isOpen_sUnion := by
    intro C hC i
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun U hU => hC U hU i

abbrev realization (V : Type) [DecidableEq V] (A : PreAbstractSimplicialComplex V) :=
  {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
    (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧ σ.sum a = 1}

abbrev simplex {V : Type} (σ : Finset V) :=
  {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧ Finset.univ.sum a = 1}

def extend {V : Type} [DecidableEq V] (σ : Finset V) (a : σ → Real) (v : V) : Real :=
  if h : v ∈ σ then a ⟨v, h⟩ else 0

lemma sum_extend {V : Type} [DecidableEq V] (σ : Finset V) (a : σ → Real) :
    σ.sum (extend σ a) = Finset.univ.sum a := by
  rw [← Finset.sum_attach σ (extend σ a)]
  apply Finset.sum_congr rfl
  intro v hv
  exact dite_eq_left v.property

def simplexMap {V : Type} [DecidableEq V] (A : PreAbstractSimplicialComplex V)
    (σ : {σ : Finset V // σ ∈ A.faces}) (a : simplex σ.val) : realization V A :=
  ⟨extend σ.val a.val, σ.val, σ.property,
    (by
      intro v
      unfold extend
      split
      · exact a.property.1 _
      · exact le_refl 0),
    (by intro v hv; simp [extend, hv]),
    (sum_extend σ.val a.val).trans a.property.2⟩

lemma exists_weakTopology (V : Type) [DecidableEq V]
    (A : PreAbstractSimplicialComplex V) :
    ∃ t : TopologicalSpace (realization V A),
      letI : TopologicalSpace (realization V A) := t
      ∀ U : Set (realization V A), IsOpen U ↔
        ∀ σ : Finset V, σ ∈ A.faces →
          IsOpen {a : simplex σ | ∃ k : realization V A,
            k.val = extend σ a.val ∧ k ∈ U} := by
  refine ⟨finalTopology (fun σ : {σ : Finset V // σ ∈ A.faces} => simplex σ.val)
    (realization V A) (simplexMap A), ?_⟩
  intro U
  change (∀ σ : {σ : Finset V // σ ∈ A.faces},
    IsOpen ((simplexMap A σ) ⁻¹' U)) ↔ _
  have hset (σ : {σ : Finset V // σ ∈ A.faces}) :
      ((simplexMap A σ) ⁻¹' U) =
        {a : simplex σ.val | ∃ k : realization V A,
          k.val = extend σ.val a.val ∧ k ∈ U} := by
    ext a
    constructor
    · intro h
      exact ⟨simplexMap A σ a, rfl, h⟩
    · rintro ⟨k, hk, hU⟩
      have he : k = simplexMap A σ a := Subtype.ext hk
      change simplexMap A σ a ∈ U
      rw [← he]
      exact hU
  simp_rw [hset]
  exact ⟨fun h σ hσ => h ⟨σ, hσ⟩, fun h σ => h σ.val σ.property⟩
end WhiteheadInternal

noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
variable {ι : Type} {V : ι → Type}
@[reducible] local instance (priority := 100000) (α : Type) : DecidableEq α := Classical.decEq α

abbrev tag (i : ι) : V i ↪ Sigma V := ⟨Sigma.mk i, sigma_mk_injective⟩
abbrev tagFace (i : ι) (s : Finset (V i)) : Finset (Sigma V) := s.map (tag i)

def sumComplex (A : ∀ i, PreAbstractSimplicialComplex (V i)) :
    PreAbstractSimplicialComplex (Sigma V) where
  faces := {s | ∃ i t, t ∈ (A i).faces ∧ s = tagFace i t}
  isRelLowerSet_faces := by
    rintro s ⟨i, t, ht, rfl⟩
    have hm : tagFace i t ∈ ((A i).map (Sigma.mk i)).faces := by
      exact ⟨t, ht, by simp [tagFace, tag, Finset.map_eq_image]⟩
    refine ⟨(Finset.map_nonempty).mpr ((A i).isRelLowerSet_faces ht).1, ?_⟩
    intro u hut hu
    obtain ⟨t', ht', he⟩ := (((A i).map (Sigma.mk i)).isRelLowerSet_faces hm).2 hut hu
    exact ⟨i, t', ht', by simpa [tagFace, tag, Finset.map_eq_image] using he.symm⟩

lemma face_component (A : ∀ i, PreAbstractSimplicialComplex (V i))
    {s : Finset (Sigma V)} (hs : s ∈ (sumComplex A).faces) :
    ∃ i, ∀ v ∈ s, v.1 = i := by
  obtain ⟨i, t, ht, rfl⟩ := hs
  refine ⟨i, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  rfl

lemma locallyFinite (A : ∀ i, PreAbstractSimplicialComplex (V i))
    (hA : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite)
    (v : Sigma V) : {s | s ∈ (sumComplex A).faces ∧ v ∈ s}.Finite := by
  classical
  apply ((hA v.1 v.2).image (tagFace v.1)).subset
  rintro s ⟨⟨i, t, ht, rfl⟩, hv⟩
  obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hv
  have hi : i = v.1 := congrArg Sigma.fst he
  subst i
  have hwv : w = v.2 := sigma_mk_injective he
  subst w
  exact ⟨t, ⟨ht, hw⟩, rfl⟩

def joinFun (i : ι) (a : V i → Real) (v : Sigma V) : Real :=
  if h : v.1 = i then a (h ▸ v.2) else 0

@[simp] lemma joinFun_tag (i : ι) (a : V i → Real) (v : V i) :
    joinFun i a ⟨i, v⟩ = a v := by simp [joinFun]
lemma joinFun_other (i : ι) (a : V i → Real) (v : Sigma V) (h : v.1 ≠ i) :
    joinFun i a v = 0 := by simp [joinFun, h]

def join (A : ∀ i, PreAbstractSimplicialComplex (V i))
    (i : ι) (k : realization (V i) (A i)) : realization (Sigma V) (sumComplex A) := by
  refine ⟨joinFun i k.val, ?_⟩
  obtain ⟨s, hs, hp, hz, hsum⟩ := k.property
  refine ⟨tagFace i s, ⟨i, s, hs, rfl⟩, ?_, ?_, ?_⟩
  · intro v
    unfold joinFun
    split
    · exact hp _
    · exact le_refl 0
  · rintro ⟨j, v⟩ hv
    by_cases h : j = i
    · subst j
      simpa using hz v (by simpa [tagFace, tag] using hv)
    · exact joinFun_other i k.val ⟨j, v⟩ h
  · simpa [tagFace, tag, Finset.sum_map] using hsum

lemma join_bijective (A : ∀ i, PreAbstractSimplicialComplex (V i)) :
    Function.Bijective (fun k : Σ i, realization (V i) (A i) => join A k.1 k.2) := by
  have hsurj : Function.Surjective
      (fun k : Σ i, realization (V i) (A i) => join A k.1 k.2) := by
    intro k
    obtain ⟨s, ⟨i, t, ht, he⟩, hp, hz, hsum⟩ := k.property
    subst s
    have ho : ∀ v : Sigma V, v.1 ≠ i → k.val v = 0 := by
      intro v hv
      apply hz
      intro hm
      obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hm
      exact hv (congrArg Sigma.fst he.symm)
    let a : realization (V i) (A i) := ⟨fun v => k.val ⟨i, v⟩,
      t, ht, (fun v => hp _), (by
        intro v hv
        apply hz
        simpa [tagFace, tag] using hv), (by
        simpa [tagFace, tag, Finset.sum_map] using hsum)⟩
    refine ⟨⟨i, a⟩, Subtype.ext (funext ?_)⟩
    rintro ⟨j, v⟩
    by_cases h : j = i
    · subst j; simp [join, a]
    · exact (joinFun_other i a.val ⟨j, v⟩ h).trans (ho ⟨j, v⟩ h).symm
  refine ⟨?_, hsurj⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have hij : i = j := by
    by_contra h
    obtain ⟨s, hs, hp, hz, hsum⟩ := a.property
    have ha : a.val = 0 := by
      funext v
      have hh := congrArg (fun k => k.val ⟨i, v⟩) he
      simpa [join, joinFun, h] using hh
    simp [ha] at hsum
  subst j
  congr 1
  apply Subtype.ext
  funext v
  have hh := congrArg (fun k => k.val ⟨i, v⟩) he
  simpa [join] using hh

def sumEquiv (A : ∀ i, PreAbstractSimplicialComplex (V i)) :
    (Σ i, realization (V i) (A i)) ≃ realization (Sigma V) (sumComplex A) :=
  Equiv.ofBijective _ (join_bijective A)
end WhiteheadAssembly

noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) canonicalDecEq0 (α : Type) : DecidableEq α := Classical.decEq α

abbrev zeroSum (α : Type) [Fintype α] := LinearMap.ker
  (Finset.sum Finset.univ (fun v : α => (LinearMap.proj v : (α → Real) →ₗ[Real] Real)))

lemma mem_zeroSum {α : Type} [Fintype α] (a : α → Real) :
    a ∈ (Finset.sum Finset.univ (fun v : α =>
      (LinearMap.proj v : (α → Real) →ₗ[Real] Real))).ker ↔ ∑ v, a v = 0 := by
  simp [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

def zeroSumEquiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    zeroSum β ≃L[Real] zeroSum α :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => ⟨fun v => x.val (e v), by
      rw [mem_zeroSum, e.sum_comp]
      exact (mem_zeroSum _).mp x.property⟩
    invFun := fun x => ⟨fun v => x.val (e.symm v), by
      rw [mem_zeroSum, e.symm.sum_comp]
      exact (mem_zeroSum _).mp x.property⟩
    left_inv := by intro x; ext v; simp
    right_inv := by intro x; ext v; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

@[simp] lemma zeroSumEquiv_apply {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : zeroSum β) (v : α) :
    (zeroSumEquiv e x).val v = x.val (e v) := rfl

abbrev T {W : Type} (s : Finset W) := zeroSum s
def bary {W : Type} (s : Finset W) (x : T s) (v : s) : Real :=
  (1 / (s.card : Real)) + x.val v

variable {ι : Type} {V : ι → Type}
lemma bary_reindex (i : ι) (s : Finset (V i)) (x : T (tagFace i s)) (v : s) :
    bary s (zeroSumEquiv (Finset.equivMap (tag i) s) x) v =
      bary (tagFace i s) x ((Finset.equivMap (tag i) s) v) := by
  simp only [bary, tagFace, Finset.card_map]
  rfl

-- This is a homeomorphism of CLOSED simplices; zero coordinates are allowed.
def simplexReindex (i : ι) (s : Finset (V i)) :
    simplex s ≃ₜ simplex (tagFace i s) := by
  let e := Finset.equivMap (tag i) s
  refine ⟨{
    toFun := fun a => ⟨fun v => a.val (e.symm v),
      (fun v => a.property.1 _), (e.symm.sum_comp a.val).trans a.property.2⟩
    invFun := fun a => ⟨fun v => a.val (e v),
      (fun v => a.property.1 _), (e.sum_comp a.val).trans a.property.2⟩
    left_inv := ?_
    right_inv := ?_ }, ?_, ?_⟩
  · intro a; apply Subtype.ext; funext v
    change a.val (e.symm (e v)) = a.val v
    rw [e.symm_apply_apply]
  · intro a; apply Subtype.ext; funext v
    change a.val (e (e.symm v)) = a.val v
    rw [e.apply_symm_apply]
  · exact (continuous_pi fun v => (continuous_apply (e.symm v)).comp
      (continuous_subtype_val : Continuous (Subtype.val : simplex s → (s → Real)))).subtype_mk _
  · exact (continuous_pi fun v => (continuous_apply (e v)).comp
      (continuous_subtype_val : Continuous (Subtype.val : simplex (tagFace i s) → (tagFace i s → Real)))).subtype_mk _

lemma extend_reindex (i : ι) (s : Finset (V i)) (a : simplex s) :
    extend (tagFace i s) (simplexReindex i s a).val = joinFun i (extend s a.val) := by
  funext v
  by_cases hv : v ∈ tagFace i s
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change extend (tagFace i s) (simplexReindex i s a).val ⟨i,w⟩ =
      joinFun i (extend s a.val) ⟨i,w⟩
    change (⟨i,w⟩ : Sigma V) ∈ tagFace i s at hv
    rw [joinFun_tag]
    simp only [extend, dite_eq_left hv, dite_eq_left hw]
    change a.val ((Finset.equivMap (tag i) s).symm ⟨⟨i,w⟩,hv⟩) = a.val ⟨w,hw⟩
    exact congrArg a.val ((Finset.equivMap (tag i) s).symm_apply_eq.mpr rfl)
  · rw [extend, dite_eq_right hv]
    rcases v with ⟨j,v⟩
    by_cases h : j = i
    · subst j
      simp only [joinFun_tag]
      symm
      apply dite_eq_right
      simpa [tagFace, tag] using hv
    · exact (joinFun_other i _ ⟨j,v⟩ h).symm

-- Inclusion of an open submanifold has injective differential.
lemma inclusion_mfderiv_injective {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (O : TopologicalSpace.Opens M) (x : O) :
    Function.Injective (mfderiv (modelWithCornersSelf Real (Fin n → Real))
      (modelWithCornersSelf Real (Fin n → Real)) (Subtype.val : O → M) x) := by
  let I := modelWithCornersSelf Real (Fin n → Real)
  let e := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hleft : ContMDiffOn I I ((⊤ : ENat) : WithTop ENat) e Set.univ :=
    (contMDiff_subtype_val (I := I) (U := O)).contMDiffOn
  have hright : ContMDiffOn I I ((⊤ : ENat) : WithTop ENat) e.symm O := by
    intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff O e.symm O z).mp
    have heq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [O.isOpen.mem_nhds hz] with y hy
      exact e.right_inv (by simpa [e] using hy)
    exact (contMDiffAt_id.congr_of_eventuallyEq heq).contMDiffWithinAt
  have he : e.MDifferentiable I I :=
    ⟨by simpa [e] using hleft.mdifferentiableOn (by simp),
      by simpa [e] using hright.mdifferentiableOn (by simp)⟩
  exact he.mfderiv_injective (by simp [e])

lemma compose_open_inclusion {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    (O : TopologicalSpace.Opens M) (F : E → O) (U : Set E) (x : E)
    (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContMDiffOn (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat) F U)
    (hinj : Function.Injective (mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) F x)) :
    ContMDiffOn (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat)
      (Subtype.val ∘ F) U ∧
    Function.Injective (mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) (Subtype.val ∘ F) x) := by
  have hc := contMDiff_subtype_val (I := modelWithCornersSelf Real (Fin n → Real))
    (U := O) (n := ((⊤ : ENat) : WithTop ENat))
  refine ⟨hc.comp_contMDiffOn hF, ?_⟩
  rw [mfderiv_comp x (hc _ |>.mdifferentiableAt (by simp))
    ((hF.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  exact (inclusion_mfderiv_injective O (F x)).comp hinj
end WhiteheadAssembly

noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) canonicalDecEq1 (α : Type) : DecidableEq α := Classical.decEq α
variable {ι : Type} {V : ι → Type}
variable (A : ∀ i, PreAbstractSimplicialComplex (V i))
variable [∀ i, TopologicalSpace (realization (V i) (A i))]

@[instance_reducible] def sumTopology : TopologicalSpace (realization (Sigma V) (sumComplex A)) :=
  TopologicalSpace.coinduced (sumEquiv A) inferInstance

def sumHomeomorph :
    letI := sumTopology A
    (Σ i, realization (V i) (A i)) ≃ₜ realization (Sigma V) (sumComplex A) := by
  letI := sumTopology A
  refine ⟨sumEquiv A, continuous_coinduced_rng, ?_⟩
  change @Continuous _ _ (TopologicalSpace.coinduced (sumEquiv A) inferInstance) _ _
  rw [continuous_coinduced_dom]
  change Continuous (fun x : (Σ i, realization (V i) (A i)) =>
    (sumEquiv A).symm ((sumEquiv A) x))
  simp only [Equiv.symm_apply_apply]
  exact continuous_id

lemma join_simplex (i : ι) (s : Finset (V i)) (hs : s ∈ (A i).faces)
    (a : simplex s) :
    simplexMap (sumComplex A) ⟨tagFace i s, ⟨i,s,hs,rfl⟩⟩ (simplexReindex i s a) =
      join A i (simplexMap (A i) ⟨s,hs⟩ a) := by
  exact Subtype.ext (extend_reindex i s a)

lemma sum_isOpen_iff
    (hweak : ∀ i (W : Set (realization (V i) (A i))), IsOpen W ↔
      ∀ s (hs : s ∈ (A i).faces), IsOpen ((simplexMap (A i) ⟨s,hs⟩) ⁻¹' W))
    (W : Set (realization (Sigma V) (sumComplex A))) :
    letI := sumTopology A
    IsOpen W ↔ ∀ s (hs : s ∈ (sumComplex A).faces),
      IsOpen ((simplexMap (sumComplex A) ⟨s,hs⟩) ⁻¹' W) := by
  letI := sumTopology A
  change IsOpen ((sumEquiv A) ⁻¹' W) ↔ _
  rw [isOpen_sigma_iff]
  change (∀ i, IsOpen ((join A i) ⁻¹' W)) ↔ _
  simp_rw [hweak]
  have htest (i : ι) (s : Finset (V i)) (hs : s ∈ (A i).faces) :
      IsOpen ((simplexMap (A i) ⟨s,hs⟩) ⁻¹' (join A i ⁻¹' W)) ↔
      IsOpen ((simplexMap (sumComplex A) ⟨tagFace i s, ⟨i,s,hs,rfl⟩⟩) ⁻¹' W) := by
    rw [← (simplexReindex i s).isOpen_preimage]
    have he : (simplexMap (A i) ⟨s,hs⟩) ⁻¹' (join A i ⁻¹' W) =
        simplexReindex i s ⁻¹'
          ((simplexMap (sumComplex A) ⟨tagFace i s, ⟨i,s,hs,rfl⟩⟩) ⁻¹' W) := by
      ext a
      simp only [Set.mem_preimage]
      rw [join_simplex A i s hs a]
    rw [he]
  constructor
  · intro h s hs
    obtain ⟨i,t,ht,rfl⟩ := hs
    exact (htest i t ht).mp (h i t ht)
  · intro h i s hs
    exact (htest i s hs).mpr (h _ ⟨i,s,hs,rfl⟩)

lemma weak_iff_preimage {W : Type} (B : PreAbstractSimplicialComplex W)
    [TopologicalSpace (realization W B)] :
    (∀ U : Set (realization W B), IsOpen U ↔
      ∀ s, s ∈ B.faces → IsOpen {a : simplex s | ∃ k : realization W B,
        k.val = extend s a.val ∧ k ∈ U}) ↔
    (∀ U : Set (realization W B), IsOpen U ↔
      ∀ s (hs : s ∈ B.faces), IsOpen ((simplexMap B ⟨s,hs⟩) ⁻¹' U)) := by
  have he (U : Set (realization W B)) (s : Finset W) (hs : s ∈ B.faces) :
      {a : simplex s | ∃ k : realization W B, k.val = extend s a.val ∧ k ∈ U} =
      (simplexMap B ⟨s,hs⟩) ⁻¹' U := by
    ext a
    constructor
    · rintro ⟨k,hk,hU⟩
      have hke : k = simplexMap B ⟨s,hs⟩ a := Subtype.ext hk
      simpa only [Set.mem_preimage, ← hke] using hU
    · intro ha
      exact ⟨simplexMap B ⟨s,hs⟩ a,rfl,ha⟩
  have hh (U : Set (realization W B)) :
      (∀ s, s ∈ B.faces → IsOpen {a : simplex s | ∃ k : realization W B,
        k.val = extend s a.val ∧ k ∈ U}) ↔
      (∀ s (hs : s ∈ B.faces), IsOpen ((simplexMap B ⟨s,hs⟩) ⁻¹' U)) := by
    constructor
    · intro h s hs
      rw [← he U s hs]
      exact h s hs
    · intro h s hs
      rw [he U s hs]
      exact h s hs
  exact ⟨fun h U => (h U).trans (hh U), fun h U => (h U).trans (hh U).symm⟩

-- A pairwise-disjoint open cover gives a topological sum, for every index type.
def coverHomeomorph {M : Type} [TopologicalSpace M]
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i) : (Σ i, O i) ≃ₜ M := by
  have hbij : Function.Bijective (fun p : Σ i, O i => p.2.val) := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
      have hij : i = j := by
        by_contra hij
        have hh : x.val = y.val := hxy
        exact Set.disjoint_left.mp (hdis i j hij) x.property (hh.symm ▸ y.property)
      subst j
      have he : x = y := Subtype.ext hxy
      subst y
      rfl
    · intro x
      obtain ⟨i,hi⟩ := hcov x
      exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
  apply (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
  · exact continuous_sigma_iff.mpr (fun i => continuous_subtype_val)
  · exact isOpenMap_sigma.mpr (fun i => (O i).isOpen.isOpenEmbedding_subtypeVal.isOpenMap)

def sigmaHomeomorph {X Y : ι → Type} [∀i, TopologicalSpace (X i)]
    [∀i, TopologicalSpace (Y i)] (e : ∀i, X i ≃ₜ Y i) : Sigma X ≃ₜ Sigma Y where
  toEquiv := Equiv.sigmaCongrRight (fun i => (e i).toEquiv)
  continuous_toFun := continuous_sigma_iff.mpr (fun i =>
    continuous_sigmaMk.comp (e i).continuous)
  continuous_invFun := continuous_sigma_iff.mpr (fun i =>
    continuous_sigmaMk.comp (e i).symm.continuous)

def assembledHomeomorph {M : Type} [TopologicalSpace M]
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i) :
    letI := sumTopology A
    realization (Sigma V) (sumComplex A) ≃ₜ M := by
  letI := sumTopology A
  exact (sumHomeomorph A).symm.trans ((sigmaHomeomorph e).trans (coverHomeomorph O hdis hcov))

lemma assembledHomeomorph_join {M : Type} [TopologicalSpace M]
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i) (i : ι)
    (k : realization (V i) (A i)) :
    assembledHomeomorph A O hdis hcov e (join A i k) = (e i k).val := by
  letI := sumTopology A
  have hh : (sumHomeomorph A) ⟨i,k⟩ = join A i k := by
    unfold sumHomeomorph
    change (sumEquiv A) ⟨i,k⟩ = join A i k
    rfl
  rw [← hh]
  simp only [assembledHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl
end WhiteheadAssembly

noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) canonicalDecEq2 (α : Type) : DecidableEq α := Classical.decEq α
variable {ι : Type} {V : ι → Type}

lemma bary_sum {W : Type} (s : Finset W) (hs : s.Nonempty) (x : T s) :
    ∑ v, bary s x v = 1 := by
  have hx := (mem_zeroSum x.val).mp x.property
  have hn : (s.card : Real) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  simp only [bary, Finset.sum_add_distrib]
  rw [hx]
  simp [hn]

lemma extend_reindex_raw (i : ι) (s : Finset (V i)) (a : s → Real) :
    extend (tagFace i s) (fun v => a ((Finset.equivMap (tag i) s).symm v)) =
      joinFun i (extend s a) := by
  funext v
  by_cases hv : v ∈ tagFace i s
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change (⟨i,w⟩ : Sigma V) ∈ tagFace i s at hv
    change extend (tagFace i s) _ ⟨i,w⟩ = joinFun i (extend s a) ⟨i,w⟩
    rw [joinFun_tag]
    simp only [extend, dite_eq_left hv, dite_eq_left hw]
    exact congrArg a ((Finset.equivMap (tag i) s).symm_apply_eq.mpr rfl)
  · rw [extend, dite_eq_right hv]
    rcases v with ⟨j,v⟩
    by_cases h : j = i
    · subst j
      simp only [joinFun_tag]
      symm
      apply dite_eq_right
      simpa [tagFace, tag] using hv
    · exact (joinFun_other i _ ⟨j,v⟩ h).symm

lemma extend_bary (i : ι) (s : Finset (V i)) (y : T (tagFace i s)) :
    extend (tagFace i s) (bary (tagFace i s) y) =
      joinFun i (extend s (bary s (zeroSumEquiv (Finset.equivMap (tag i) s) y))) := by
  rw [← extend_reindex_raw]
  congr 1
  funext v
  have hb := bary_reindex i s y ((Finset.equivMap (tag i) s).symm v)
  rw [Equiv.apply_symm_apply] at hb
  exact hb.symm

lemma supported_pullback (A : ∀ i, PreAbstractSimplicialComplex (V i))
    (i : ι) (s : Finset (V i)) (hs : s ∈ (A i).faces)
    (y : T (tagFace i s)) (k : realization (Sigma V) (sumComplex A))
    (hk : k.val = extend (tagFace i s) (bary (tagFace i s) y)) :
    ∃ a : realization (V i) (A i),
      a.val = extend s (bary s (zeroSumEquiv (Finset.equivMap (tag i) s) y)) ∧
      join A i a = k := by
  let r := zeroSumEquiv (Finset.equivMap (tag i) s)
  let b := extend s (bary s (r y))
  have he : k.val = joinFun i b := hk.trans (extend_bary i s y)
  have hpos : ∀ v, 0 ≤ b v := by
    intro v
    obtain ⟨t,ht,hp,hz,hsm⟩ := k.property
    have heq := congrFun he ⟨i,v⟩
    have hh := hp ⟨i,v⟩
    rw [heq, joinFun_tag] at hh
    exact hh
  let a : realization (V i) (A i) := ⟨b, s, hs, hpos,
    (by intro v hv; exact dite_eq_right hv),
    (sum_extend s _).trans (bary_sum s ((A i).isRelLowerSet_faces hs).1 (r y))⟩
  exact ⟨a,rfl,Subtype.ext he.symm⟩


lemma face_component_unique (A : ∀ i, PreAbstractSimplicialComplex (V i))
    {s : Finset (Sigma V)} (hs : s ∈ (sumComplex A).faces) :
    ∃! i, ∀ v ∈ s, v.1 = i := by
  obtain ⟨i,hi⟩ := face_component A hs
  refine ⟨i,hi,?_⟩
  intro j hj
  obtain ⟨v,hv⟩ := ((sumComplex A).isRelLowerSet_faces hs).1
  exact (hj v hv).symm.trans (hi v hv)

-- Exact zero-sum tangent and barycentric translate of the accepted endpoint.
def SmoothFaces {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] {W : Type}
    (A : PreAbstractSimplicialComplex W) (e : realization W A → M) : Prop :=
  ∀ (s : Finset W), s ∈ A.faces →
    ∀ x : T s, (∀ v : s, 0 ≤ bary s x v) →
    ∃ (F : T s → M) (U : Set (T s)),
      IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (modelWithCornersSelf Real (T s))
        (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat) F U ∧
      Function.Injective (mfderiv (modelWithCornersSelf Real (T s))
        (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
      ∀ y : T s, y ∈ U → ∀ k : realization W A,
        k.val = extend s (bary s y) → e k = F y

lemma smoothFaces_assembly {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) :
    SmoothFaces (n := n) (sumComplex A) (assembledHomeomorph A O hdis hcov e) := by
  intro s hs x hx
  obtain ⟨i,t,ht,rfl⟩ := hs
  let r := zeroSumEquiv (Finset.equivMap (tag i) t)
  have hx' : ∀ v : t, 0 ≤ bary t (r x) v := by
    intro v
    rw [bary_reindex]
    exact hx _
  obtain ⟨F,U,hU,hxU,hF,hinj,hagree⟩ := hsmooth i t ht (r x) hx'
  have hc := compose_open_inclusion (O i) F U (r x) hU hxU hF hinj
  let G := Subtype.val ∘ F
  have hr : ContMDiff (modelWithCornersSelf Real (T (tagFace i t)))
      (modelWithCornersSelf Real (T t)) ((⊤ : ENat) : WithTop ENat) r :=
    r.contDiff.contMDiff
  refine ⟨G ∘ r, r ⁻¹' U, hU.preimage r.continuous, hxU,
    hc.1.comp hr.contMDiffOn (fun y hy => hy), ?_, ?_⟩
  · rw [mfderiv_comp x
      ((hc.1.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
      (r.mdifferentiableAt)]
    rw [r.mfderiv_eq]
    exact hc.2.comp r.injective
  · intro y hy k hk
    obtain ⟨a,ha,hak⟩ := supported_pullback A i t ht y k hk
    rw [← hak, assembledHomeomorph_join]
    exact congrArg Subtype.val (hagree (r y) hy a ha)

-- Assembly uses local have blocks, with no parent Whitehead theorem assumption.
theorem assembly {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (hfinite : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite)
    (hweak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s, s ∈ (A i).faces → IsOpen {a : simplex s | ∃ k : realization (V i) (A i),
        k.val = extend s a.val ∧ k ∈ U})
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) :
    (∀ v : Sigma V, {s | s ∈ (sumComplex A).faces ∧ v ∈ s}.Finite) ∧
    ∃ tK : TopologicalSpace (realization (Sigma V) (sumComplex A)),
      letI := tK
      (∀ U : Set (realization (Sigma V) (sumComplex A)), IsOpen U ↔
        ∀ s, s ∈ (sumComplex A).faces →
          IsOpen {a : simplex s | ∃ k : realization (Sigma V) (sumComplex A),
            k.val = extend s a.val ∧ k ∈ U}) ∧
      ∃ eK : realization (Sigma V) (sumComplex A) ≃ₜ M,
        SmoothFaces (n := n) (sumComplex A) eK := by
  have hlocalFinite := locallyFinite A hfinite
  have hlocalWeak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s (hs : s ∈ (A i).faces), IsOpen ((simplexMap (A i) ⟨s,hs⟩) ⁻¹' U) :=
    fun i => (weak_iff_preimage (A i)).mp (hweak i)
  letI := sumTopology A
  have hglobalWeak := (weak_iff_preimage (sumComplex A)).mpr
    (sum_isOpen_iff A hlocalWeak)
  have hglobalSmooth := smoothFaces_assembly A O hdis hcov e hsmooth
  exact ⟨hlocalFinite, sumTopology A, hglobalWeak,
    assembledHomeomorph A O hdis hcov e, hglobalSmooth⟩
end WhiteheadAssembly

noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) canonicalDecEq3 (α : Type) : DecidableEq α := Classical.decEq α

-- Normalize the finite-membership decision to the literal endpoint's Prop decision.
def endpointExtend {W : Type} (s : Finset W) (a : s → Real) (v : W) : Real :=
  @dite Real (v ∈ s) (Classical.propDecidable _) (fun h => a ⟨v,h⟩) (fun _ => 0)
lemma extend_endpoint {W : Type} (s : Finset W) (a : s → Real) :
    extend s a = endpointExtend s a := by
  funext v
  by_cases h : v ∈ s <;> simp [extend, endpointExtend, h]

-- Literal accepted existential conclusion; no endpoint changes.
def WhiteheadConclusion (n : Nat) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] : Prop :=
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y)

theorem assembly_endpoint {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] {ι : Type} {V : ι → Type}
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (hfinite : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite)
    (hweak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s, s ∈ (A i).faces → IsOpen {a : simplex s | ∃ k : realization (V i) (A i),
        k.val = extend s a.val ∧ k ∈ U})
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) : WhiteheadConclusion n M := by
  obtain ⟨hf,tK,hw,eK,hs⟩ := assembly A hfinite hweak O hdis hcov e hsmooth
  refine ⟨Sigma V, sumComplex A, hf, tK, ?_, eK, ?_⟩
  · simp only [extend_endpoint] at hw
    unfold endpointExtend at hw
    exact hw
  · unfold SmoothFaces at hs
    simp only [extend_endpoint] at hs
    unfold endpointExtend at hs
    exact hs

end WhiteheadAssembly

end
end
end
end
end
/-
Topological reduction for componentwise Whitehead constructions.
New helper proofs, using mathlib at 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
Released under the Apache 2.0 license.
-/

set_option autoImplicit false

open Set Topology TopologicalSpace

namespace WhiteheadReduction

/-- Finite propagation through a relatively compact locally finite open cover. -/
theorem sigmaCompact_of_preconnected_cover
    {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i))
    (hUc : ⋃ i, U i = univ) (hUf : LocallyFinite U)
    (hUk : ∀ i, IsCompact (closure (U i))) : SigmaCompactSpace X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
      let := h
      infer_instance
  | inr h =>
      let := h
      obtain ⟨x⟩ := h
      obtain ⟨a, ha⟩ := iUnion_eq_univ_iff.mp hUc x
      let next : ι → Set ι := fun i => {j | (U j ∩ closure (U i)).Nonempty}
      have hnext : ∀ i, (next i).Finite := fun i =>
        hUf.finite_nonempty_inter_compact (hUk i)
      let stages : ℕ → Set ι := fun n => Nat.rec {a} (fun _ s => ⋃ i ∈ s, next i) n
      have hstages : ∀ n, (stages n).Finite := by
        intro n
        induction n with
        | zero => exact finite_singleton a
        | succ n ih => exact ih.biUnion fun i _ => hnext i
      let S : Set ι := ⋃ n, stages n
      have hSc : S.Countable := countable_iUnion fun n => (hstages n).countable
      have haS : a ∈ S := mem_iUnion.mpr ⟨0, mem_singleton a⟩
      have hSnext : ∀ i ∈ S, next i ⊆ S := by
        intro i hi j hj
        obtain ⟨n, hn⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨n + 1, mem_iUnion₂.mpr ⟨i, hn, hj⟩⟩
      let W : Set X := ⋃ i ∈ S, U i
      have hWo : IsOpen W := isOpen_biUnion fun i _ => hUo i
      have hWcl : IsClosed W := by
        have hclosure : closure W ⊆ W := by
          have hlf : LocallyFinite (fun i : S => U i) :=
            hUf.comp_injective Subtype.val_injective
          rw [show W = ⋃ i : S, U i by ext z; simp [W], hlf.closure_iUnion]
          intro y hy
          obtain ⟨i, hi⟩ := mem_iUnion.mp hy
          obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hUc y
          exact mem_iUnion.mpr ⟨⟨j, hSnext i i.property ⟨y, hj, hi⟩⟩, hj⟩
        exact isClosed_of_closure_subset hclosure
      have hW : W = univ := (show IsClopen W from ⟨hWcl, hWo⟩).eq_univ
        ⟨x, mem_iUnion₂.mpr ⟨a, haS, ha⟩⟩
      apply SigmaCompactSpace.of_countable ((fun i => closure (U i)) '' S)
        (hSc.image _) (by rintro K ⟨i, _, rfl⟩; exact hUk i)
      apply eq_univ_of_forall
      intro y
      have hy : y ∈ W := hW.symm ▸ mem_univ y
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      exact mem_sUnion.mpr ⟨closure (U i), mem_image_of_mem _ hi, subset_closure hyi⟩

/-- Connected locally compact Hausdorff paracompact spaces are sigma compact. -/
theorem sigmaCompact_of_preconnected_paracompact
    (X : Type*) [TopologicalSpace X] [PreconnectedSpace X]
    [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X] : SigmaCompactSpace X := by
  classical
  choose K hKc hxK using fun x : X => exists_compact_mem_nhds x
  obtain ⟨U, hUo, hUc, hUf, hUsub⟩ := precise_refinement
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (hxK x)⟩)
  apply sigmaCompact_of_preconnected_cover U hUo hUc hUf
  intro x
  exact (hKc x).of_isClosed_subset isClosed_closure
    (closure_minimal ((hUsub x).trans interior_subset) (hKc x).isClosed)

/-- A refinement whose compact closures stay inside the original chart sources. -/
theorem exists_relativelyCompact_chart_refinement
    (H X : Type*) [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] [LocallyCompactSpace H] [T2Space X] [ParacompactSpace X] :
    ∃ U : X → Set X, (∀ x, IsOpen (U x)) ∧ (⋃ x, U x = univ) ∧ LocallyFinite U ∧
      ∀ x, IsCompact (closure (U x)) ∧ closure (U x) ⊆ (chartAt H x).source := by
  classical
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  choose K hxK hKsub hKc using fun x : X =>
    local_compact_nhds (chart_source_mem_nhds H x)
  obtain ⟨U, hUo, hUc, hUf, hUsub⟩ := precise_refinement
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_interior_iff_mem_nhds.mpr (hxK x)⟩)
  refine ⟨U, hUo, hUc, hUf, fun x => ?_⟩
  have hcl : closure (U x) ⊆ K x :=
    closure_minimal ((hUsub x).trans interior_subset) (hKc x).isClosed
  exact ⟨(hKc x).of_isClosed_subset isClosed_closure hcl, hcl.trans (hKsub x)⟩

/-- The countability argument applied to a relatively compact chart refinement. -/
theorem sigmaCompact_of_preconnected_charted
    (H X : Type*) [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] [LocallyCompactSpace H] [PreconnectedSpace X]
    [T2Space X] [ParacompactSpace X] : SigmaCompactSpace X := by
  obtain ⟨U, hUo, hUc, hUf, hUk⟩ := exists_relativelyCompact_chart_refinement H X
  exact sigmaCompact_of_preconnected_cover U hUo hUc hUf (fun i => (hUk i).1)

/-- The fibre of the connected-component quotient, bundled as an open set. -/
def componentOpen {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (c : ConnectedComponents X) : Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {c},
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

@[simp] theorem componentOpen_mk {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (x : X) : (componentOpen (ConnectedComponents.mk x) : Set X) = connectedComponent x :=
  connectedComponents_preimage_singleton

theorem componentOpen_closed {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (c : ConnectedComponents X) : IsClosed (componentOpen c : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  simpa using (isClosed_connectedComponent (x := x))

theorem componentOpen_connected {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (c : ConnectedComponents X) : ConnectedSpace (componentOpen c) := by
  apply Subtype.connectedSpace
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  simpa using (isConnected_connectedComponent (x := x))

theorem componentOpen_paracompact {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [ParacompactSpace X] (c : ConnectedComponents X) : ParacompactSpace (componentOpen c) :=
  (componentOpen_closed c).isClosedEmbedding_subtypeVal.paracompactSpace

theorem componentOpen_cover {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] :
    ⋃ c : ConnectedComponents X, (componentOpen c : Set X) = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro x
  exact ⟨ConnectedComponents.mk x, rfl⟩

theorem componentOpen_pairwiseDisjoint {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] :
    Pairwise (fun c d : ConnectedComponents X =>
      Disjoint (componentOpen c : Set X) (componentOpen d : Set X)) := by
  intro c d hcd
  apply disjoint_left.mpr
  intro x hc hd
  exact hcd (hc.symm.trans hd)

/-- No countability restriction is imposed on the connected-component index type. -/
theorem disjoint_sigmaCompact_open_cover
    (X : Type*) [TopologicalSpace X] [LocallyConnectedSpace X]
    [LocallyCompactSpace X] [T2Space X] [ParacompactSpace X] :
    ∃ U : ConnectedComponents X → Opens X,
      (⋃ c, (U c : Set X) = univ) ∧
      Pairwise (fun c d => Disjoint (U c : Set X) (U d : Set X)) ∧
      ∀ c, SigmaCompactSpace (U c) := by
  refine ⟨componentOpen, componentOpen_cover, componentOpen_pairwiseDisjoint, fun c => ?_⟩
  let : ConnectedSpace (componentOpen c) := componentOpen_connected c
  let : ParacompactSpace (componentOpen c) := componentOpen_paracompact c
  let : LocallyCompactSpace (componentOpen c) := (componentOpen_closed c).locallyCompactSpace
  exact sigmaCompact_of_preconnected_paracompact (componentOpen c)

/-- Components of a paracompact charted space with locally compact, locally connected,
second-countable model are second countable and sigma compact. -/
theorem charted_disjoint_secondCountable_open_cover
    (H X : Type*) [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    [LocallyCompactSpace H] [LocallyConnectedSpace H] [SecondCountableTopology H]
    [T2Space X] [ParacompactSpace X] :
    ∃ U : ConnectedComponents X → Opens X,
      (⋃ c, (U c : Set X) = univ) ∧
      Pairwise (fun c d => Disjoint (U c : Set X) (U d : Set X)) ∧
      ∀ c, SigmaCompactSpace (U c) ∧ SecondCountableTopology (U c) ∧
        ConnectedSpace (U c) ∧ ParacompactSpace (U c) := by
  let : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace H X
  refine ⟨componentOpen, componentOpen_cover, componentOpen_pairwiseDisjoint, fun c => ?_⟩
  let : ConnectedSpace (componentOpen c) := componentOpen_connected c
  let : ParacompactSpace (componentOpen c) := componentOpen_paracompact c
  let : SigmaCompactSpace (componentOpen c) :=
    sigmaCompact_of_preconnected_charted H (componentOpen c)
  exact ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact H (componentOpen c),
    inferInstance, inferInstance⟩

/-- Specialization to the accepted smooth real finite-dimensional manifold hypotheses;
each open component carries the inherited smooth atlas. -/
theorem smooth_euclidean_disjoint_secondCountable_open_cover
    (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold (modelWithCornersSelf ℝ (Fin n → ℝ)) ((⊤ : ENat) : WithTop ENat) M]
    [T2Space M] [ParacompactSpace M] :
    ∃ U : ConnectedComponents M → Opens M,
      (⋃ c, (U c : Set M) = univ) ∧
      Pairwise (fun c d => Disjoint (U c : Set M) (U d : Set M)) ∧
      ∀ c, SigmaCompactSpace (U c) ∧ SecondCountableTopology (U c) ∧
        ConnectedSpace (U c) ∧ ParacompactSpace (U c) ∧ T2Space (U c) ∧
        IsManifold (modelWithCornersSelf ℝ (Fin n → ℝ))
          ((⊤ : ENat) : WithTop ENat) (U c) := by
  obtain ⟨U, hUc, hUd, hU⟩ := charted_disjoint_secondCountable_open_cover (Fin n → ℝ) M
  exact ⟨U, hUc, hUd, fun c =>
    ⟨(hU c).1, (hU c).2.1, (hU c).2.2.1, (hU c).2.2.2, inferInstance, inferInstance⟩⟩


end WhiteheadReduction

noncomputable section
namespace WhiteheadIntegration
open WhiteheadInternal WhiteheadAssembly
@[reducible] local instance canonicalDecEq (α : Type) : DecidableEq α := Classical.decEq α

/- Alphabeta Math, Potential solution 01, numbered step 11, D-triangulation
   and D-manifold-convention:
   https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
   The cited step invokes classical Whitehead existence. The completed
   topological reduction and component assembly below isolate its remaining
   second-countable construction. They do not infer a triangulation from a
   weak topology or from an embedding. The general manifold need not be
   second countable, and its component index need not be countable.
   Source for the remaining classical input: Lurie, Whitehead Triangulations
   (Lecture 3), p.1, Definition 1 and assertion (1),
   https://www.math.ias.edu/~lurie/937notes/937Lecture3.pdf.
   No defect correction is used for this independent input. -/

structure Package (n : Nat) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] where
  vertices : Type
  complex : PreAbstractSimplicialComplex vertices
  finite : ∀ v : vertices, {s : Finset vertices | s ∈ complex.faces ∧ v ∈ s}.Finite
  topology : TopologicalSpace (realization vertices complex)
  weak : letI := topology
    ∀ U : Set (realization vertices complex), IsOpen U ↔
      ∀ s, s ∈ complex.faces → IsOpen {a : simplex s |
        ∃ k : realization vertices complex, k.val = extend s a.val ∧ k ∈ U}
  homeo : letI := topology
    realization vertices complex ≃ₜ M
  smooth : letI := topology
    SmoothFaces (n := n) complex homeo

lemma package_nonempty {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] (h : WhiteheadConclusion n M) :
    Nonempty (Package n M) := by
  classical
  obtain ⟨V, A, hf, tK, hw, e, hs⟩ := h
  letI := tK
  refine ⟨⟨V, A, hf, tK, ?_, e, ?_⟩⟩
  · simp only [extend_endpoint]
    unfold endpointExtend
    exact hw
  · unfold SmoothFaces
    simp only [extend_endpoint]
    unfold endpointExtend
    exact hs

/-- The only remaining geometric input is the second-countable Whitehead
existence construction. This theorem has a genuine hypothesis, and does not
assert that that missing construction has already been proved. -/
theorem of_secondCountable
    (hsc : ∀ (n : Nat) (M : Type) [TopologicalSpace M]
      [ChartedSpace (Fin n → Real) M]
      [IsManifold (modelWithCornersSelf Real (Fin n → Real))
        ((⊤ : ENat) : WithTop ENat) M]
      [T2Space M] [ParacompactSpace M] [SecondCountableTopology M],
      WhiteheadConclusion n M)
    (n : Nat) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    [IsManifold (modelWithCornersSelf Real (Fin n → Real))
      ((⊤ : ENat) : WithTop ENat) M]
    [T2Space M] [ParacompactSpace M] : WhiteheadConclusion n M := by
  classical
  -- Step 11's manifold convention: apply the proved reduction, retaining all
  -- inherited smooth structures and permitting arbitrarily many components.
  obtain ⟨O, hcov, hdis, hinst⟩ :=
    WhiteheadReduction.smooth_euclidean_disjoint_secondCountable_open_cover n M
  have hlocal : ∀ i : ConnectedComponents M, Nonempty (Package n (O i)) := by
    intro i
    letI : SecondCountableTopology (O i) := (hinst i).2.1
    letI : ParacompactSpace (O i) := (hinst i).2.2.2.1
    letI : T2Space (O i) := (hinst i).2.2.2.2.1
    letI : IsManifold (modelWithCornersSelf Real (Fin n → Real))
        ((⊤ : ENat) : WithTop ENat) (O i) := (hinst i).2.2.2.2.2
    exact package_nonempty (hsc n (O i))
  let d : ∀ i : ConnectedComponents M, Package n (O i) :=
    fun i => Classical.choice (hlocal i)
  let V : ConnectedComponents M → Type := fun i => (d i).vertices
  let A : ∀ i, PreAbstractSimplicialComplex (V i) := fun i => (d i).complex
  letI : ∀ i, TopologicalSpace (realization (V i) (A i)) := fun i => (d i).topology
  have hf : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite :=
    fun i => (d i).finite
  have hw : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s, s ∈ (A i).faces → IsOpen {a : simplex s |
        ∃ k : realization (V i) (A i), k.val = extend s a.val ∧ k ∈ U} :=
    fun i => (d i).weak
  let he : ∀ i, realization (V i) (A i) ≃ₜ O i := fun i => (d i).homeo
  have hs : ∀ i, SmoothFaces (n := n) (A i) (he i) := fun i => (d i).smooth
  -- This is the proved assembly, including closed-simplex boundary extensions
  -- and injectivity of the differential after each open-component inclusion.
  exact assembly_endpoint A hf hw O hdis
    (fun x => Set.iUnion_eq_univ_iff.mp hcov x) he hs

end WhiteheadIntegration
end

end WhiteheadParent
