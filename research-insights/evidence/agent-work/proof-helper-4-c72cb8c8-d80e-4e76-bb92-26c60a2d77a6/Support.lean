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
