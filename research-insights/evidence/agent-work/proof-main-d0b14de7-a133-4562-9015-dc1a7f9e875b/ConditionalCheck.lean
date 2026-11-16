import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
/-
Internal cellular comparison construction. Source inspiration:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions,
Research insight 02, numbered arguments 3, 5, 6. Those arguments use
finite cellular homology to control singular homology and Euler sums.
Here the algebraic passage from a skeletal exact ladder to a single
nonnegative chain complex is isolated and proved; the geometric ladder
is an explicit hypothesis, not an assumed theorem. Degree zero is ordinary
unreduced homology, so the zeroth cycle inclusion must be surjective.
No conclusion about a retract being a finite CW complex is used (step 3).
-/
namespace FiniteCWCellularProof
open CategoryTheory CategoryTheory.Limits
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- An exact ladder in the degrees needed for the cellular comparison.
For geometry: A n = H_n(X^n), D n = H_n(X^n,X^(n-1)),
and B n = H_n(X^(n+1)). No existence of such geometric data is assumed. -/
structure Ladder (D B : ℕ → ModuleCat.{0} ℚ) where
  A : ℕ → ModuleCat.{0} ℚ
  j : ∀ n, A n ⟶ D n
  p : ∀ n, A n ⟶ B n
  delta : ∀ n, D (n + 1) ⟶ A n
  j_injective : ∀ n, Function.Injective (j n)
  j_zero_surjective : Function.Surjective (j 0)
  p_surjective : ∀ n, Function.Surjective (p n)
  delta_kernel : ∀ n,
    LinearMap.range (j (n + 1)).hom = LinearMap.ker (delta n).hom
  p_kernel : ∀ n,
    LinearMap.range (delta n).hom = LinearMap.ker (p n).hom

variable {D B : ℕ → ModuleCat.{0} ℚ}

lemma Ladder.j_delta (L : Ladder D B) (n : ℕ) : L.j (n + 1) ≫ L.delta n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.range_le_ker_iff.mp
  exact (L.delta_kernel n).le

lemma Ladder.delta_p (L : Ladder D B) (n : ℕ) : L.delta n ≫ L.p n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.range_le_ker_iff.mp
  exact (L.p_kernel n).le

/-- The cellular differential is the connecting map followed by the next
relative-group inclusion. Its square is zero by exactness of the pair LES. -/
def Ladder.complex (L : Ladder D B) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of D (fun n => L.delta n ≫ L.j n) (by
    intro n
    simp only [Category.assoc]
    rw [← Category.assoc (L.j (n + 1)), L.j_delta, zero_comp, comp_zero])

@[simp] lemma Ladder.complex_X (L : Ladder D B) (n : ℕ) :
    L.complex.X n = D n := rfl

@[simp] lemma Ladder.complex_d (L : Ladder D B) (n : ℕ) :
    L.complex.d (n + 1) n = L.delta n ≫ L.j n := by
  exact ChainComplex.of_d D (fun m => L.delta m ≫ L.j m) n

/-- A reusable kernel/cokernel presentation of homology. -/
def homologyData (S : ShortComplex (ModuleCat.{0} ℚ))
    (A H : ModuleCat.{0} ℚ) (i : A ⟶ S.X₂) (b : S.X₁ ⟶ A) (p : A ⟶ H)
    (hi : Function.Injective i)
    (hker : LinearMap.range i.hom = LinearMap.ker S.g.hom)
    (hfac : b ≫ i = S.f)
    (hp : Function.Surjective p)
    (hex : LinearMap.range b.hom = LinearMap.ker p.hom) :
    S.LeftHomologyData := by
  have wi : i ≫ S.g = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.range_le_ker_iff.mp hker.le
  let T : ShortComplex (ModuleCat.{0} ℚ) := ShortComplex.mk i S.g wi
  have hT : T.Exact := T.moduleCat_exact_iff_range_eq_ker.mpr hker
  letI : Mono i := (ModuleCat.mono_iff_injective i).mpr hi
  let k : IsLimit (KernelFork.ofι i wi) := hT.fIsKernel
  have hf : k.lift (KernelFork.ofι S.f S.zero) = b := by
    apply (cancel_mono i).mp
    rw [hfac]
    exact k.fac _ WalkingParallelPair.zero
  have wp : b ≫ p = 0 := by
    apply ModuleCat.hom_ext
    exact LinearMap.range_le_ker_iff.mp hex.le
  letI : Epi p := (ModuleCat.epi_iff_surjective p).mpr hp
  exact
    { K := A, H := H, i := i, π := p
      wi := wi, hi := k
      wπ := by rw [hf]; exact wp
      hπ := by
        let b' := k.lift (KernelFork.ofι S.f S.zero)
        have hex' : LinearMap.range b'.hom = LinearMap.ker p.hom := by
          change LinearMap.range (k.lift (KernelFork.ofι S.f S.zero)).hom = _
          rw [hf]
          exact hex
        let V : ShortComplex (ModuleCat.{0} ℚ) := ShortComplex.mk b' p (by
          change k.lift (KernelFork.ofι S.f S.zero) ≫ p = 0
          rw [hf]
          exact wp)
        have hV : V.Exact := V.moduleCat_exact_iff_range_eq_ker.mpr hex'
        exact hV.gIsCokernel }


/-- The purely algebraic cellular-homology argument, including degree zero. -/
def Ladder.homologyIso (L : Ladder D B) (n : ℕ) :
    L.complex.homology n ≅ B n := by
  let S := L.complex.sc' (n + 1) n (n - 1)
  have hf : S.f = L.delta n ≫ L.j n := L.complex_d n
  have hg0 : L.complex.d 0 0 = 0 := by
    exact L.complex.shape 0 0 (by simp)
  have hker : LinearMap.range (L.j n).hom = LinearMap.ker S.g.hom := by
    cases n with
    | zero =>
      have hg : S.g = 0 := hg0
      rw [hg]
      simp only [ModuleCat.hom_zero, LinearMap.ker_zero]
      apply LinearMap.range_eq_top.mpr
      exact L.j_zero_surjective
    | succ m =>
      have hg : S.g = L.delta m ≫ L.j m := L.complex_d m
      rw [hg, L.delta_kernel m]
      ext x
      change L.delta m x = 0 ↔ L.j m (L.delta m x) = 0
      constructor
      · intro hx
        rw [hx]
        exact map_zero _
      · intro hx
        apply L.j_injective m
        simpa using hx
  let h := homologyData S (L.A n) (B n) (L.j n) (L.delta n) (L.p n)
    (L.j_injective n) hker hf.symm (L.p_surjective n) (L.p_kernel n)
  have hi : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' rfl
  have hk : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero =>
      apply ComplexShape.next_eq_self'
      intro k h
      simp only [ComplexShape.down_Rel] at h
      omega
    | succ m =>
      exact (ComplexShape.down ℕ).next_eq' rfl
  exact L.complex.homologyIsoSc' (n + 1) n (n - 1) hi hk ≪≫ h.homologyIso


abbrev rationalHomology (n : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℚ :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj X)

/-- Every cell type here belongs to the given structure c. -/
abbrev cells (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : ModuleCat.{0} ℚ := by
  letI := c
  exact ModuleCat.of ℚ (Topology.RelCWComplex.cell (Set.univ : Set X) n →₀ ℚ)

/- Mathlib's Subcomplex-valued skeleton constructor requires T2Space.
The accepted endpoint has no separation hypothesis. Use the literal union
of open cells instead; no Hausdorff assumption is inserted. This is an
internal definition, not a revision of the endpoint. -/
def skeletonSet (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : Set X := by
  letI := c
  exact ⋃ (m : ℕ) (_ : m ≤ n) (i : Topology.RelCWComplex.cell (Set.univ : Set X) m),
    Topology.RelCWComplex.openCell (C := (Set.univ : Set X)) m i

def skeletonSpace (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : TopCat.{0} := TopCat.of (skeletonSet X c n)

lemma skeletonSet_mono (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : skeletonSet X c n ⊆ skeletonSet X c (n + 1) := by
  intro x hx
  obtain ⟨m, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hm, hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm.trans (Nat.le_succ n),
    Set.mem_iUnion.mpr ⟨i, hi⟩⟩⟩

def skeletonStep (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : skeletonSpace X c n ⟶ skeletonSpace X c (n + 1) :=
  TopCat.ofHom ⟨fun x => ⟨x.1, skeletonSet_mono X c n x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

def skeletonToSpace (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (n : ℕ) : skeletonSpace X c n ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev skeletalHomologyStep (X : TopCat.{0})
    (c : Topology.CWComplex (Set.univ : Set X)) (n : ℕ) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).map (skeletonStep X c n)

/-- The missing geometric attachment input fixes the top absolute groups
and the maps between skeleta to actual singular homology and inclusions. -/
def SkeletalLadderExists : Prop :=
  ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI := c
    Topology.CWComplex.Finite (Set.univ : Set X) →
    ∃ (j : ∀ n, rationalHomology n (skeletonSpace X c n) ⟶ cells X c n)
      (delta : ∀ n, cells X c (n + 1) ⟶ rationalHomology n (skeletonSpace X c n)),
      (∀ n, Function.Injective (j n)) ∧ Function.Surjective (j 0) ∧
      (∀ n, Function.Surjective (skeletalHomologyStep X c n)) ∧
      (∀ n, LinearMap.range (j (n + 1)).hom = LinearMap.ker (delta n).hom) ∧
      (∀ n, LinearMap.range (delta n).hom = LinearMap.ker (skeletalHomologyStep X c n).hom)

/-- Inclusion of the (n+1)-skeleton induces an isomorphism on H_n. -/
def SkeletalStabilization : Prop :=
  ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI := c
    Topology.CWComplex.Finite (Set.univ : Set X) →
    ∀ n : ℕ, IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
        (ModuleCat.of ℚ ℚ)).map (skeletonToSpace X c (n + 1)))

/-- This is a conditional assembly only: no geometric supplier is assumed
as a global axiom or asserted to be already proved. It states exactly what
is still needed to finish the accepted comparison endpoint. -/
theorem comparison_of_skeletal_inputs
    (hL : SkeletalLadderExists) (hS : SkeletalStabilization) :
    ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
      letI : Topology.CWComplex (Set.univ : Set X) := c
      Topology.CWComplex.Finite (Set.univ : Set X) →
      ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ,
        (∀ n, Nonempty (C.X n ≅ cells X c n)) ∧
        (∀ n, Nonempty (C.homology n ≅ rationalHomology n X)) := by
  intro X c hfinite
  obtain ⟨j, delta, hj, hj0, hp, hdelta, hpk⟩ := hL X c hfinite
  let L : Ladder (cells X c) (fun n => rationalHomology n (skeletonSpace X c (n + 1))) :=
    { A := fun n => rationalHomology n (skeletonSpace X c n)
      j := j, p := skeletalHomologyStep X c, delta := delta
      j_injective := hj, j_zero_surjective := hj0
      p_surjective := hp, delta_kernel := hdelta, p_kernel := hpk }
  refine ⟨L.complex, fun n => ⟨Iso.refl _⟩, fun n => ?_⟩
  let f := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).map (skeletonToSpace X c (n + 1))
  let : IsIso f := hS X c hfinite n
  exact ⟨L.homologyIso n ≪≫ asIso f⟩

end
end FiniteCWCellularProof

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
      (X := X) (D := (∅ : Set X)) (C := (Set.univ : Set X)))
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

example (hL : FiniteCWCellularProof.SkeletalLadderExists)
    (hA : FiniteCWCellularProof.AttachmentStabilityBelowTop) :
∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
    ∃ C : ChainComplex (ModuleCat.{0} Rat) Nat,
      (∀ n : Nat, Nonempty (CategoryTheory.Iso
        (HomologicalComplex.X C n)
        (ModuleCat.of Rat
          (Finsupp (Topology.RelCWComplex.cell (Set.univ : Set X) n) Rat)))) ∧
      (∀ n : Nat, Nonempty (CategoryTheory.Iso
        (HomologicalComplex.homology C n)
        (CategoryTheory.Functor.obj
          (CategoryTheory.Functor.obj
            (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n)
            (ModuleCat.of Rat Rat)) X))) := by
  exact FiniteCWCellularProof.comparison_of_attachment_inputs hL hA

example : FiniteCWCellularProof.SkeletalLadderExists ↔
  (∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI := c;
    Topology.CWComplex.Finite (Set.univ : Set X) →
    ∃ (j : ∀ n, FiniteCWCellularProof.rationalHomology n
          (FiniteCWCellularProof.skeletonSpace X c n) ⟶ FiniteCWCellularProof.cells X c n)
      (delta : ∀ n, FiniteCWCellularProof.cells X c (n + 1) ⟶
          FiniteCWCellularProof.rationalHomology n (FiniteCWCellularProof.skeletonSpace X c n)),
      (∀ n, Function.Injective (j n)) ∧ Function.Surjective (j 0) ∧
      (∀ n, Function.Surjective (FiniteCWCellularProof.skeletalHomologyStep X c n)) ∧
      (∀ n, LinearMap.range (j (n + 1)).hom = LinearMap.ker (delta n).hom) ∧
      (∀ n, LinearMap.range (delta n).hom =
        LinearMap.ker (FiniteCWCellularProof.skeletalHomologyStep X c n).hom)) := Iff.rfl

example : FiniteCWCellularProof.AttachmentStabilityBelowTop ↔
  (∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI := c;
    Topology.CWComplex.Finite (Set.univ : Set X) →
    ∀ k m : ℕ, k + 1 ≤ m → CategoryTheory.IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).map (FiniteCWCellularProof.skeletonStep X c m))) := Iff.rfl

#print axioms FiniteCWCellularProof.exists_terminal_skeleton
#print axioms FiniteCWCellularProof.stabilization_of_attachment_stability
#print axioms FiniteCWCellularProof.comparison_of_attachment_inputs
