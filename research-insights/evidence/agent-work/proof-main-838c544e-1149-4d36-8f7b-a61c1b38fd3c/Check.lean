import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
/- Internal realization infrastructure for Potential solution 01, step 11,
   D-triangulation. This supplies maps into the specified realization,
   rather than replacing that space by a homotopy equivalent model.
   No Whitehead existence assertion is used in these lemmas. -/
/- Literature-defect disposition for the report's CW use:
   https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects,
   finding pdf-unrestricted-finite-cw, original Remark 3.27, PDF p.13.
   Exact evidence there: "Local finiteness does not imply the finite-CW
   assertion in Remark 3.27. Section 3 is not restricted to spherical
   type. The infinite-dihedral example has infinitely many independent
   first-homology classes."
   Exact correction: "Keep the Salvetti homotopy model in general; assert
   its finiteness for a finite relative arrangement, in particular in
   spherical type."
   Disposition: construct an actual CW structure on the specified K;
   assert no finiteness of the collection of cells. The compactness below
   concerns individual finite-dimensional closed simplices only. -/
noncomputable section
namespace LocallyFiniteWeakCWWork

variable {V : Type} [DecidableEq V]

abbrev Realization (A : PreAbstractSimplicialComplex V) :=
  {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
    (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
    Finset.sum σ a = 1}

abbrev ClosedSimplex (σ : Finset V) :=
  {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧ Finset.sum Finset.univ a = 1}

def extend (σ : Finset V) (a : σ → Real) (v : V) : Real :=
  if h : v ∈ σ then a ⟨v, h⟩ else 0

@[simp] theorem extend_at (σ : Finset V) (a : σ → Real) (v : σ) :
    extend σ a v = a v := by simp [extend]

@[simp] theorem extend_outside (σ : Finset V) (a : σ → Real) (v : V)
    (hv : v ∉ σ) : extend σ a v = 0 := by simp [extend, hv]

theorem sum_extend (σ : Finset V) (a : σ → Real) :
    Finset.sum σ (extend σ a) = Finset.sum Finset.univ a := by
  simpa only [Finset.univ_eq_attach, extend_at] using
    (Finset.sum_attach σ (extend σ a)).symm

def simplexMap (A : PreAbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ ∈ A.faces) (a : ClosedSimplex σ) : Realization A :=
  ⟨extend σ a.val, σ, hσ,
    (by intro v; unfold extend; split; exact a.property.1 _; exact le_refl 0),
    (by intro v hv; exact extend_outside σ a.val v hv),
    (sum_extend σ a.val).trans a.property.2⟩

theorem simplexMap_injective (A : PreAbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ ∈ A.faces) : Function.Injective (simplexMap A σ hσ) := by
  intro a b h
  apply Subtype.ext
  funext v
  have hv := congrArg (fun k : Realization A => k.val v.val) h
  simpa only [simplexMap, extend_at] using hv

/-- This exactly matches the accepted endpoint's weak-topology test. -/
def WeakTopology (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] : Prop :=
  ∀ U : Set (Realization A), IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
    IsOpen {a : ClosedSimplex σ | ∃ k : Realization A,
      k.val = extend σ a.val ∧ k ∈ U}

theorem simplex_preimage (A : PreAbstractSimplicialComplex V) (σ : Finset V)
    (hσ : σ ∈ A.faces) (U : Set (Realization A)) :
    {a : ClosedSimplex σ | ∃ k : Realization A,
      k.val = extend σ a.val ∧ k ∈ U} = simplexMap A σ hσ ⁻¹' U := by
  ext a
  constructor
  · rintro ⟨k, hk, hU⟩
    have he : k = simplexMap A σ hσ a := Subtype.ext hk
    simpa only [Set.mem_preimage, ← he] using hU
  · intro ha
    exact ⟨simplexMap A σ hσ a, rfl, ha⟩

/- Step 11 uses the triangulation's weak topology. The continuity test
   below follows directly from that topology; local finiteness is not
   needed for this block and will not be confused with total finiteness. -/
theorem continuous_simplexMap (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A)
    (σ : Finset V) (hσ : σ ∈ A.faces) : Continuous (simplexMap A σ hσ) := by
  apply continuous_def.mpr
  intro U hU
  rw [← simplex_preimage A σ hσ U]
  exact (hw U).mp hU σ hσ

theorem continuous_iff_simplex (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A)
    {Y : Type} [TopologicalSpace Y] (f : Realization A → Y) :
    Continuous f ↔ ∀ σ : Finset V, ∀ hσ : σ ∈ A.faces,
      Continuous (f ∘ simplexMap A σ hσ) := by
  constructor
  · intro hf σ hσ
    exact hf.comp (continuous_simplexMap A hw σ hσ)
  · intro hf
    apply continuous_def.mpr
    intro U hU
    apply (hw (f ⁻¹' U)).mpr
    intro σ hσ
    rw [simplex_preimage A σ hσ (f ⁻¹' U)]
    exact (hf σ hσ).isOpen_preimage U hU

theorem continuous_extend (σ : Finset V) : Continuous (extend σ) := by
  apply continuous_pi
  intro v
  unfold extend
  split
  · exact continuous_apply _
  · exact continuous_const

theorem continuous_coordinates (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A) :
    Continuous (fun k : Realization A => k.val) := by
  apply (continuous_iff_simplex A hw _).mpr
  intro σ hσ
  exact (continuous_extend σ).comp continuous_subtype_val

theorem realization_t2 (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A) :
    T2Space (Realization A) :=
  T2Space.of_injective_continuous Subtype.val_injective (continuous_coordinates A hw)

/- A point has a unique finite positive carrier. This is the algebraic
   ingredient of the open-cell partition in step 11. Downward closure,
   rather than the unused-vertex axiom of an abstract complex, is used. -/
theorem carrier_exists (A : PreAbstractSimplicialComplex V) (k : Realization A) :
    ∃ τ : Finset V, τ ∈ A.faces ∧
      (∀ v : V, v ∈ τ ↔ 0 < k.val v) ∧
      (∀ v : V, v ∉ τ → k.val v = 0) ∧
      Finset.sum τ k.val = 1 := by
  classical
  obtain ⟨σ, hσ, hnonneg, hout, hsum⟩ := k.property
  let τ := σ.filter (fun v => 0 < k.val v)
  have hτsub : τ ⊆ σ := Finset.filter_subset _ _
  have hτsum : Finset.sum τ k.val = 1 := by
    rw [Finset.sum_subset hτsub]
    · exact hsum
    · intro v hv hvτ
      have hn : ¬ 0 < k.val v := by
        intro hp
        exact hvτ (Finset.mem_filter.mpr ⟨hv, hp⟩)
      exact le_antisymm (le_of_not_gt hn) (hnonneg v)
  have hτne : τ.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty] at hτsum
    exact zero_ne_one hτsum
  refine ⟨τ, (A.isRelLowerSet_faces hσ).2 hτsub hτne, ?_, ?_, hτsum⟩
  · intro v
    constructor
    · intro hv
      exact (Finset.mem_filter.mp hv).2
    · intro hp
      have hv : v ∈ σ := by
        by_contra hn
        rw [hout v hn] at hp
        exact (lt_irrefl 0 hp)
      exact Finset.mem_filter.mpr ⟨hv, hp⟩
  · intro v hv
    by_cases hvσ : v ∈ σ
    · have hn : ¬ 0 < k.val v := by
        intro hp
        exact hv (Finset.mem_filter.mpr ⟨hvσ, hp⟩)
      exact le_antisymm (le_of_not_gt hn) (hnonneg v)
    · exact hout v hvσ

/- Closed simplices are compact even when the whole realization has
   infinitely many faces. Only this finite-dimensional compactness is used. -/
omit [DecidableEq V] in
theorem compact_closedSimplex (σ : Finset V) : CompactSpace (ClosedSimplex σ) := by
  change CompactSpace (stdSimplex Real σ)
  infer_instance

theorem closedEmbedding_simplexMap (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A)
    (σ : Finset V) (hσ : σ ∈ A.faces) :
    Topology.IsClosedEmbedding (simplexMap A σ hσ) := by
  haveI := realization_t2 A hw
  haveI := compact_closedSimplex σ
  exact (continuous_simplexMap A hw σ hσ).isClosedEmbedding
    (simplexMap_injective A σ hσ)

/- Step 11's weak-topology condition is stated with open preimages.
   Mathlib's classical CW constructor instead asks for a closed-cell
   intersection test; the following two lemmas perform this departure. -/
theorem isClosed_iff_simplex (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A)
    (U : Set (Realization A)) :
    IsClosed U ↔ ∀ σ : Finset V, ∀ hσ : σ ∈ A.faces,
      IsClosed (simplexMap A σ hσ ⁻¹' U) := by
  constructor
  · intro hU σ hσ
    exact hU.preimage (continuous_simplexMap A hw σ hσ)
  · intro hU
    rw [← isOpen_compl_iff]
    apply (hw Uᶜ).mpr
    intro σ hσ
    rw [simplex_preimage A σ hσ Uᶜ]
    exact (hU σ hσ).isOpen_compl

theorem isClosed_of_closed_face_intersections (A : PreAbstractSimplicialComplex V)
    [TopologicalSpace (Realization A)] (hw : WeakTopology A)
    (U : Set (Realization A))
    (hU : ∀ σ : Finset V, ∀ hσ : σ ∈ A.faces,
      IsClosed (U ∩ Set.range (simplexMap A σ hσ))) : IsClosed U := by
  apply (isClosed_iff_simplex A hw U).mpr
  intro σ hσ
  have h := (hU σ hσ).preimage (continuous_simplexMap A hw σ hσ)
  simpa only [Set.preimage_inter, Set.preimage_range, Set.inter_univ] using h

end LocallyFiniteWeakCWWork
end

#print axioms LocallyFiniteWeakCWWork.carrier_exists
#print axioms LocallyFiniteWeakCWWork.closedEmbedding_simplexMap
#print axioms LocallyFiniteWeakCWWork.isClosed_of_closed_face_intersections
#print LocallyFiniteWeakCWWork.compact_closedSimplex
