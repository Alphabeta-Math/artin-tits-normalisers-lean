import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/- Literature-defect disposition: Alphabeta's
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects,
section pdf-unrestricted-finite-cw, original Remark 3.27, PDF p.13.
The report's evidence is the infinite-dihedral product complement
Q × (Complex \ Int), with infinitely many independent H_1 classes.
Its correction reads: "Keep the Salvetti homotopy model in general; assert
its finiteness for a finite relative arrangement, in particular in spherical
type." The accepted endpoint assumes finite A. The requested finite CW
suppliers will use finite vertices and cells, never local finiteness alone.
No inference from these local blocks to a finite CW model is claimed. -/
namespace FiniteArrangementComparisonWork

/- Alphabeta finite-orbit-comparison, step 1.2.  We restrict the actual
   diagonal action to the actual complement; finite dimensionality supplies
   continuity. No averaged norm or choice of Euclidean coordinates is needed
   for continuity in Lean. Finiteness and freeness are not needed for this block. -/
theorem complement_action
    (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] (G : Type) [Group G] [MulAction G E]
    (hlin : ∀ g : G, IsLinearMap Real (fun x : E => g • x))
    (A : Finset (Submodule Real E))
    (hA : ∀ (g : G) (H : {H : Submodule Real E // H ∈ A}),
      ∃ H' : {H : Submodule Real E // H ∈ A},
        (H'.val : Set E) = (fun x : E => g • x) '' (H.val : Set E)) :
    let M : Type := {z : E × E //
      ∀ H : {H : Submodule Real E // H ∈ A}, z.1 ∉ H.val ∨ z.2 ∉ H.val};
    letI : TopologicalSpace G := ⊥;
    ∃ actionM : MulAction G M,
      letI : MulAction G M := actionM;
      (∀ (g : G) (z : M), (g • z).val = (g • z.val.1, g • z.val.2)) ∧
      ContinuousSMul G M := by
  classical
  dsimp only
  let M : Type := {z : E × E //
      ∀ H : {H : Submodule Real E // H ∈ A}, z.1 ∉ H.val ∨ z.2 ∉ H.val}
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  have preserve (g : G) (z : M) :
      ∀ H : {H : Submodule Real E // H ∈ A},
        g • z.val.1 ∉ H.val ∨ g • z.val.2 ∉ H.val := by
    intro H
    obtain ⟨H', hH'⟩ := hA g⁻¹ H
    have pre (x : E) (hx : g • x ∈ H.val) : x ∈ H'.val := by
      change x ∈ (H'.val : Set E)
      rw [hH']
      exact ⟨g • x, hx, inv_smul_smul g x⟩
    rcases z.property H' with hx | hy
    · exact Or.inl (fun h => hx (pre _ h))
    · exact Or.inr (fun h => hy (pre _ h))
  let actionM : MulAction G M := {
    smul := fun g z => ⟨(g • z.val.1, g • z.val.2), preserve g z⟩
    one_smul := by intro z; apply Subtype.ext; exact Prod.ext (one_smul _ _) (one_smul _ _)
    mul_smul := by
      intro g h z
      apply Subtype.ext
      exact Prod.ext (mul_smul g h _) (mul_smul g h _) }
  refine ⟨actionM, ?_⟩
  letI : MulAction G M := actionM
  refine ⟨fun _ _ => rfl, ?_⟩
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  have hg : Continuous (fun x : E => g • x) :=
    (IsLinearMap.mk' _ (hlin g)).continuous_of_finiteDimensional
  exact ((hg.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (hg.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/- Alphabeta finite-orbit-comparison, steps 1.1 and 2.1.  A metric subtype
   is already paracompact in the pinned library; the compact-band proof is
   unnecessary in this classical Lean environment. This includes empty
   arrangements and zero-dimensional ambient spaces without a case split. -/
theorem complement_paracompact
    (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
    (A : Finset (Submodule Real E)) :
    ParacompactSpace {z : E × E //
      ∀ H : {H : Submodule Real E // H ∈ A}, z.1 ∉ H.val ∨ z.2 ∉ H.val} := by
  infer_instance

/- Alphabeta finite-orbit-comparison, step 1.2: the compact-intersection
   convention of proper discontinuity follows directly from finite G. -/
theorem finite_intersection_set (G : Type) [Finite G] (X : Type)
    [SMul G X] (C : Set X) :
    {g : G | ((fun x : X => g • x) '' C ∩ C).Nonempty}.Finite :=
  Set.toFinite _

/- Order-complex-model, step 7.1: nonempty fibers of a map to a finite
   sign-code type form a finite type. This stays local; no prerequisite item
   is requested for the counting step. -/
theorem finite_fibers {X B : Type} [Finite B] (f : X → B) :
    Finite {F : Set X // ∃ x : X, F = {y : X | f y = f x}} := by
  classical
  let representative (F : {F : Set X // ∃ x : X, F = {y : X | f y = f x}}) : X :=
    Classical.choose F.property
  apply Finite.of_injective (fun F => f (representative F))
  intro F F' h
  apply Subtype.ext
  rw [Classical.choose_spec F.property, Classical.choose_spec F'.property]
  change {y | f y = f (representative F)} = {y | f y = f (representative F')}
  change f (representative F) = f (representative F') at h
  rw [h]

/- Finite-orbit-comparison, steps 3.1 and 4.1: equivariance transfers
   freeness from the complement. A homotopy inverse is irrelevant to this
   implication, so the block is valid for an arbitrary equivariant map. -/
theorem free_of_equivariant {G K M : Type} [Group G]
    [MulAction G K] [MulAction G M] (f : K → M)
    (hequiv : ∀ (g : G) (k : K), f (g • k) = g • f k)
    (hfree : ∀ (g : G) (z : M), g • z = z → g = 1) :
    ∀ (g : G) (k : K), g • k = k → g = 1 := by
  intro g k hk
  apply hfree g (f k)
  rw [← hequiv g k, hk]

#print axioms complement_action
#print axioms complement_paracompact
#print axioms finite_intersection_set
#print axioms finite_fibers
#print axioms free_of_equivariant
end FiniteArrangementComparisonWork
