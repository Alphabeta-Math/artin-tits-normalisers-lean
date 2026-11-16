/- Copyright (c) 2026. Released under Apache 2.0.
Hatcher 2.35 algebraic construction from a single skeletal exactness package.
The package itself remains a topological theorem to prove. -/
import CellularComparison

noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option linter.style.haveILetI false
namespace FiniteCWComparison

/-- Compute homology from an injective cycle presentation and an exact quotient.
This lemma contains no topological assumptions. -/
def homologyIsoOfPresentation
    (S : ShortComplex (ModuleCat.{0} ℚ)) (A Q : ModuleCat.{0} ℚ)
    (j : A ⟶ S.X₂) (b : S.X₁ ⟶ A) (q : A ⟶ Q)
    (hj : Function.Injective j.hom) (hq : Function.Surjective q.hom)
    (hcycles : Function.Exact j.hom S.g.hom)
    (hquot : Function.Exact b.hom q.hom) (hf : b ≫ j = S.f) :
    S.homology ≅ Q := by
  let wi : j ≫ S.g = 0 := by ext x; exact hcycles.apply_apply_eq_zero x
  let hi : IsLimit (KernelFork.ofι j wi) := ModuleCat.isLimitKernelFork j S.g hcycles hj
  have lift_eq : hi.lift (KernelFork.ofι S.f S.zero) = b := by
    apply Fork.IsLimit.hom_ext hi
    simpa using (hi.fac (KernelFork.ofι S.f S.zero) WalkingParallelPair.zero).trans hf.symm
  let wq : hi.lift (KernelFork.ofι S.f S.zero) ≫ q = 0 := by
    rw [lift_eq]
    ext x
    exact hquot.apply_apply_eq_zero x
  let data : S.LeftHomologyData :=
    { K := A
      H := Q
      i := j
      π := q
      wi := wi
      hi := hi
      wπ := wq
      hπ := by
        change IsColimit (CokernelCofork.ofπ
          (f := hi.lift (KernelFork.ofι S.f S.zero)) q _)
        have hquot' : Function.Exact
            (hi.lift (KernelFork.ofι S.f S.zero)).hom q.hom := by
          rw [lift_eq]
          exact hquot
        exact ModuleCat.isColimitCokernelCofork _ q hquot' hq }
  exact data.homologyIso

section Skeleta
variable (X : TopCat.{0}) [Topology.CWComplex (Set.univ : Set X)]

abbrev CellModule (n : ℕ) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Topology.RelCWComplex.cell (Set.univ : Set X) n →₀ ℚ)

abbrev Skeleton (n : ℕ) : TopCat.{0} :=
  TopCat.of {x : X | ∃ m : ℕ, m ≤ n ∧
    ∃ i : Topology.RelCWComplex.cell (Set.univ : Set X) m,
      x ∈ Topology.RelCWComplex.openCell (C := (Set.univ : Set X)) m i}

abbrev SkeletalHomology (n : ℕ) : ModuleCat.{0} ℚ := H (Skeleton X n) n

/-- The actual inclusion of the specified skeleton in X. -/
def skeletonInclusion (n : ℕ) : Skeleton X n ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual inclusion-induced map on Mathlib rational singular homology. -/
def skeletonHomologyMap (n : ℕ) : SkeletalHomology X n ⟶ H X n :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).map (skeletonInclusion X n)

/-- One missing topological package. j is the map into relative skeletal
homology expressed in cell coordinates, and b is its connecting map.
There is no homology comparison isomorphism among these fields. -/
structure SkeletalCellData where
  j : ∀ n, SkeletalHomology X n ⟶ CellModule X n
  b : ∀ n, CellModule X (n + 1) ⟶ SkeletalHomology X n
  j_injective : ∀ n, Function.Injective (j n).hom
  j_zero_surjective : Function.Surjective (j 0).hom
  exact_next : ∀ n, Function.Exact (j (n + 1)).hom (b n).hom
  q_surjective : ∀ n, Function.Surjective (skeletonHomologyMap X n).hom
  exact_quotient : ∀ n, Function.Exact (b n).hom (skeletonHomologyMap X n).hom

variable {X}

/-- The cellular differential is the connecting map followed by relativization. -/
def SkeletalCellData.complex (p : SkeletalCellData X) :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (CellModule X) (fun n => p.b n ≫ p.j n) (by
    intro n
    have hz : p.j (n + 1) ≫ p.b n = 0 := by
      ext x
      exact (p.exact_next n).apply_apply_eq_zero x
    simp only [Category.assoc]
    rw [← Category.assoc (p.j (n + 1)), hz]
    simp)

/-- The Hatcher 2.35 comparison, conditional only on the skeletal package above. -/
def SkeletalCellData.homologyIso (p : SkeletalCellData X) (n : ℕ) :
    p.complex.homology n ≅ H X n := by
  let C := p.complex
  let S := C.sc' (n + 1) n (Nat.pred n)
  have hi : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' rfl
  have hk : (ComplexShape.down ℕ).next n = Nat.pred n := by
    cases n with
    | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; change ¬ k + 1 = 0; omega)
    | succ n => exact (ComplexShape.down ℕ).next_eq' rfl
  have hf : p.b n ≫ p.j n = S.f := by
    dsimp only [S, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
    change _ = p.complex.d (n + 1) n
    exact (ChainComplex.of_d (CellModule X) (fun k => p.b k ≫ p.j k) n).symm
  have hcycles : Function.Exact (p.j n).hom S.g.hom := by
    cases n with
    | zero =>
      have hg : S.g = 0 := by
        dsimp only [S, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        exact ChainComplex.of_d_ne (CellModule X) (fun k => p.b k ≫ p.j k)
          (i := 0) (j := 0) (by omega)
      rw [hg]
      intro x
      constructor
      · intro _; exact p.j_zero_surjective x
      · intro _; rfl
    | succ n =>
      have hg : S.g = p.b n ≫ p.j n := by
        dsimp only [S, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        dsimp only [C, SkeletalCellData.complex]
        exact ChainComplex.of_d (CellModule X) (fun k => p.b k ≫ p.j k) n
      rw [hg]
      exact (p.j_injective n).comp_exact_iff_exact.mpr (p.exact_next n)
  exact (C.homologyIsoSc' (n + 1) n (Nat.pred n) hi hk) ≪≫
    homologyIsoOfPresentation S (SkeletalHomology X n) (H X n)
      (p.j n) (p.b n) (skeletonHomologyMap X n)
      (p.j_injective n) (p.q_surjective n) hcycles (p.exact_quotient n) hf

end Skeleta

/-- Precise standalone remaining topological endpoint, keeping c as local instance. -/
def SkeletalCellConstruction : Prop :=
  ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI : Topology.CWComplex (Set.univ : Set X) := c
    Topology.CWComplex.Finite (Set.univ : Set X) → Nonempty (SkeletalCellData X)

/-- Once the skeletal construction is proved, the assigned comparison follows. -/
theorem comparison_of_skeletal_data
    (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (p : letI := c; SkeletalCellData X) : ComparisonAt X c := by
  letI : Topology.CWComplex (Set.univ : Set X) := c
  refine ⟨p.complex, fun n => ⟨LinearEquiv.refl ℚ _⟩, fun n => ⟨p.homologyIso n⟩⟩

/-- Conditional theorem; no axiom asserts SkeletalCellConstruction. -/
theorem cellular_comparison_of_skeletal_construction
    (construction : SkeletalCellConstruction) : CellularSingularComparison := by
  intro X c hfin
  obtain ⟨p⟩ := construction X c hfin
  exact comparison_of_skeletal_data X c p

#print axioms homologyIsoOfPresentation
#print axioms SkeletalCellData.complex
#print axioms SkeletalCellData.homologyIso
#print axioms comparison_of_skeletal_data
#print axioms cellular_comparison_of_skeletal_construction
end FiniteCWComparison
