import Coordinates
noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
local instance (α : Type) : DecidableEq α := Classical.decEq α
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
  set_option pp.all true in
   simpa only [Equiv.symm_apply_apply] using
    (continuous_id : Continuous (id : (Σ i, realization (V i) (A i)) → _))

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
  set_option pp.all true in
   have hh : (sumHomeomorph A) ⟨i,k⟩ = join A i k := rfl
  rw [← hh]
  simp only [assembledHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl
end WhiteheadAssembly
