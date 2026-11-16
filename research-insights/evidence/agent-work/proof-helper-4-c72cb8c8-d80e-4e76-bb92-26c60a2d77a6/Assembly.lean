import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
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
