import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold

namespace WhiteheadSupport

/-- A second countable finite dimensional manifold has a compact exhaustion. -/
theorem manifold_exhaustion (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [SecondCountableTopology M] :
    Nonempty (CompactExhaustion M) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin n → ℝ) M
  have hσ : SigmaCompactSpace M := inferInstance
  letI := hσ
  exact ⟨CompactExhaustion.choice M⟩

/-- Finitely many cells per layer, avoiding the matching exhaustion term, are locally finite.
This applies to the new closed simplex images produced at each exhaustion stage. -/
theorem locallyFinite_of_layers {X ι : Type*} [TopologicalSpace X]
    (K : CompactExhaustion X) (level : ι → ℕ) (C : ι → Set X)
    (hfinite : ∀ n, {i | level i = n}.Finite)
    (havoid : ∀ i, Disjoint (C i) (K (level i))) : LocallyFinite C := by
  intro x
  obtain ⟨n, hn⟩ := K.exists_mem x
  have hx : x ∈ interior (K (n + 1)) := K.subset_interior_succ n hn
  have hprefix : {i | level i < n + 1}.Finite := by
    have h := (Set.finite_lt_nat (n + 1)).biUnion (fun j _ => hfinite j)
    apply h.subset
    intro i hi
    exact Set.mem_iUnion₂.mpr ⟨level i, hi, rfl⟩
  refine ⟨interior (K (n + 1)), isOpen_interior.mem_nhds hx, hprefix.subset ?_⟩
  intro i hi
  obtain ⟨y, hyC, hyK⟩ := hi
  by_contra hlt
  have hle : n + 1 ≤ level i := Nat.le_of_not_gt hlt
  have hy : y ∈ K (level i) := K.subset hle (interior_subset hyK)
  exact Set.disjoint_left.mp (havoid i) hyC hy

/-- A locally finite family of face images gives the exact vertex-incidence finiteness
needed in the accepted endpoint. No injectivity or topology of a realization is assumed. -/
theorem finite_incident_faces {V X : Type*} [TopologicalSpace X]
    (A : PreAbstractSimplicialComplex V) (p : V → X)
    (C : {σ : Finset V // σ ∈ A.faces} → Set X)
    (hC : LocallyFinite C)
    (hvertex : ∀ (σ : Finset V) (hσ : σ ∈ A.faces) (v : V), v ∈ σ → p v ∈ C ⟨σ, hσ⟩)
    (v : V) : {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite := by
  have h := (hC.point_finite (p v)).image (fun σ => σ.val)
  apply h.subset
  intro σ hσ
  exact ⟨⟨σ, hσ.1⟩, hvertex σ hσ.1 v hσ.2, rfl⟩

/-- Local finiteness of compact simplex images supplies continuity of the inverse
of the eventual union map, via the closed-map criterion. -/
theorem isClosedMap_of_locallyFinite_compact_cover {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (S : ι → Set X)
    (hcompact : ∀ i, IsCompact (S i)) (hcover : ⋃ i, S i = Set.univ)
    (hlf : LocallyFinite (fun i => f '' S i)) : IsClosedMap f := by
  intro Z hZ
  have hsub : LocallyFinite (fun i => f '' (S i ∩ Z)) :=
    hlf.subset (fun i => Set.image_mono Set.inter_subset_left)
  have hclosed : ∀ i, IsClosed (f '' (S i ∩ Z)) := fun i =>
    ((hcompact i).inter_right hZ).image hf |>.isClosed
  have heq : f '' Z = ⋃ i, f '' (S i ∩ Z) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxcover : x ∈ ⋃ i, S i := by rw [hcover]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxcover
      exact Set.mem_iUnion.mpr ⟨i, ⟨x, ⟨hi, hx⟩, rfl⟩⟩
    · intro hy
      obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.mp hy
      exact ⟨x, hx.2, hxy⟩
  rw [heq]
  exact hsub.isClosed_iUnion hclosed

theorem homeomorph_of_locallyFinite_compact_cover {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hbij : Bijective f) (S : ι → Set X)
    (hcompact : ∀ i, IsCompact (S i)) (hcover : ⋃ i, S i = Set.univ)
    (hlf : LocallyFinite (fun i => f '' S i)) :
    ∃ e : X ≃ₜ Y, ∀ x, e x = f x := by
  let e : X ≃ Y := Equiv.ofBijective f hbij
  have hclosed : IsClosedMap e :=
    isClosedMap_of_locallyFinite_compact_cover f hf S hcompact hcover hlf
  exact ⟨e.toHomeomorphOfContinuousClosed hf hclosed, fun _ => rfl⟩

section Smooth
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

/-- An injective affine reparametrization preserves a smooth extension and its injective
manifold derivative. In particular this applies at boundary points of a closed subsimplex. -/
theorem affine_pullback_extension (L : D →L[ℝ] E) (b : E) (hinj : Injective L)
    (F : E → M) (U : Set E) (hU : IsOpen U)
    (hF : ContMDiffOn (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ (Fin n → ℝ)) ∞ F U)
    (x : D) (hx : b + L x ∈ U)
    (hderiv : Injective (mfderiv (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ (Fin n → ℝ)) F (b + L x))) :
    ∃ W : Set D, IsOpen W ∧ x ∈ W ∧
      ContMDiffOn (modelWithCornersSelf ℝ D)
        (modelWithCornersSelf ℝ (Fin n → ℝ)) ∞ (fun y => F (b + L y)) W ∧
      Injective (mfderiv (modelWithCornersSelf ℝ D)
        (modelWithCornersSelf ℝ (Fin n → ℝ)) (fun y => F (b + L y)) x) := by
  let g : D → E := fun y => b + L y
  have hg : ContMDiff (modelWithCornersSelf ℝ D) (modelWithCornersSelf ℝ E) ∞ g :=
    contMDiff_const.add L.contMDiff
  have hgderiv : mfderiv (modelWithCornersSelf ℝ D) (modelWithCornersSelf ℝ E) g x = L := by
    exact ((L.hasFDerivAt.const_add b).hasMFDerivAt).mfderiv
  have hFx := (hF.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcomp : mfderiv (modelWithCornersSelf ℝ D)
      (modelWithCornersSelf ℝ (Fin n → ℝ)) (F ∘ g) x =
      (mfderiv (modelWithCornersSelf ℝ E)
        (modelWithCornersSelf ℝ (Fin n → ℝ)) F (g x)).comp L := by
    rw [mfderiv_comp x hFx (hg.mdifferentiableAt (by simp)), hgderiv]
    rfl
  refine ⟨g ⁻¹' U, hU.preimage hg.continuous, hx, ?_, ?_⟩
  · exact hF.comp hg.contMDiffOn (fun _ hy => hy)
  · change Injective (mfderiv (modelWithCornersSelf ℝ D)
      (modelWithCornersSelf ℝ (Fin n → ℝ)) (F ∘ g) x)
    rw [hcomp]
    exact hderiv.comp hinj
end Smooth

end WhiteheadSupport

#print axioms WhiteheadSupport.manifold_exhaustion
#print axioms WhiteheadSupport.locallyFinite_of_layers
#print axioms WhiteheadSupport.finite_incident_faces
#print axioms WhiteheadSupport.isClosedMap_of_locallyFinite_compact_cover
#print axioms WhiteheadSupport.homeomorph_of_locallyFinite_compact_cover
#print axioms WhiteheadSupport.affine_pullback_extension
