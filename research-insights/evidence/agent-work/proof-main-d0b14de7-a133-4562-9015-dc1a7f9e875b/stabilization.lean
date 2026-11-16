
namespace FiniteCWCellularProof
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/- Research insight 02, steps 3, 5 and 6 need bounded finite cellular
chains. The following finite-exhaustion argument uses only the cells of c.
It does not use a separation assumption, connectedness, or a nonempty cell.
The source's Euler-characteristic arguments do not prove cellular
comparison; the attachment calculation remains a separate prerequisite. -/
lemma skeletonSet_monotone (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X)) : Monotone (skeletonSet X c) := by
  intro a b hab x hx
  obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm.trans hab,
    Set.mem_iUnion.mpr ⟨i, hi⟩⟩⟩

/-- Finite dimension gives an actual terminal skeleton, using this c. -/
theorem exists_terminal_skeleton (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X))
    (hf : letI := c; Topology.CWComplex.Finite (Set.univ : Set X)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → skeletonSet X c m = Set.univ := by
  letI := c
  letI := hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Topology.CWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set X)))
  refine ⟨N, fun m hm => Set.eq_univ_iff_forall.mpr ?_⟩
  intro x
  have hx : x ∈ ⋃ (d : ℕ) (i : Topology.RelCWComplex.cell (Set.univ : Set X) d),
      Topology.RelCWComplex.openCell (C := (Set.univ : Set X)) d i := by
    rw [Topology.CWComplex.iUnion_openCell_eq_complex]
    exact Set.mem_univ x
  obtain ⟨d, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hd : d < N := by
    by_contra h
    letI := hN d (Nat.le_of_not_gt h)
    exact isEmptyElim i
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
    ⟨(Nat.le_of_lt hd).trans hm, Set.mem_iUnion.mpr ⟨i, hi⟩⟩⟩

/-- At a terminal skeleton the actual inclusion is a homeomorphism. -/
def terminalSkeletonIso (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X)) (m : ℕ)
    (hm : skeletonSet X c m = Set.univ) : skeletonSpace X c m ≅ X :=
  TopCat.isoOfHomeo ((Homeomorph.setCongr hm).trans (Homeomorph.Set.univ X))

lemma terminalSkeletonIso_hom (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X)) (m : ℕ)
    (hm : skeletonSet X c m = Set.univ) :
    (terminalSkeletonIso X c m hm).hom = skeletonToSpace X c m := by
  apply TopCat.hom_ext
  rfl

lemma skeletonStep_toSpace (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X)) (m : ℕ) :
    skeletonStep X c m ≫ skeletonToSpace X c (m + 1) =
      skeletonToSpace X c m := by
  apply TopCat.hom_ext
  rfl

/-- The remaining geometric stability input is just the one-attachment
statement in degrees strictly below the attachment minus one.
Hatcher, Lemma 2.34 and the LES of the skeletal pair supply its classical
proof. This definition does not assert or assume that proof. -/
def AttachmentStabilityBelowTop : Prop :=
  ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI := c
    Topology.CWComplex.Finite (Set.univ : Set X) →
    ∀ k m : ℕ, k + 1 ≤ m → IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).map (skeletonStep X c m))

/-- Finite exhaustion reduces stabilization to a one-attachment result.
The induction transports the actual inclusion maps, so no arbitrary
abstract homology isomorphism is substituted. In degree k=0 it starts
at the 1-skeleton, preserving ordinary unreduced H_0. -/
theorem stabilization_of_attachment_stability
    (hA : AttachmentStabilityBelowTop) : SkeletalStabilization := by
  intro X c hf k
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
    (ModuleCat.of ℚ ℚ)
  obtain ⟨N, hN⟩ := exists_terminal_skeleton X c hf
  let M := max N (k + 1)
  have hM : skeletonSet X c M = Set.univ := hN M (le_max_left _ _)
  have hterminal : IsIso (H.map (skeletonToSpace X c M)) := by
    rw [← terminalSkeletonIso_hom X c M hM]
    infer_instance
  apply Nat.decreasingInduction' (m := k + 1) (n := M)
    (motive := fun m => IsIso (H.map (skeletonToSpace X c m)))
    (refl := hterminal) (mn := le_max_right _ _)
  intro m _ hkm ih
  letI := ih
  letI : IsIso (H.map (skeletonStep X c m)) := hA X c hf k m hkm
  rw [← skeletonStep_toSpace X c m, H.map_comp]
  infer_instance

/-- Exact conditional consumer for the two proposed geometric prerequisites.
No new global theorem or axiom supplies either argument. -/
theorem comparison_of_attachment_inputs
    (hL : SkeletalLadderExists) (hA : AttachmentStabilityBelowTop) :
    ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
      letI : Topology.CWComplex (Set.univ : Set X) := c
      Topology.CWComplex.Finite (Set.univ : Set X) →
      ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ,
        (∀ n, Nonempty (C.X n ≅ cells X c n)) ∧
        (∀ n, Nonempty (C.homology n ≅ rationalHomology n X)) := by
  exact comparison_of_skeletal_inputs hL (stabilization_of_attachment_stability hA)

end
end FiniteCWCellularProof
