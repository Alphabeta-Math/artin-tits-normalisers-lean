/-
Topological reduction for componentwise Whitehead constructions.
New helper proofs, using mathlib at 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
Released under the Apache 2.0 license.
-/
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension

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
