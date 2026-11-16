import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.CWComplex.Classical.Finite

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace FiniteCWSingularHomologyEuler

abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
abbrev H (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj Q

-- An actual subspace inclusion and its singular simplicial pair.
def inclusion {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    TopCat.of A ⟶ TopCat.of B := TopCat.ofHom (ContinuousMap.inclusion h)

instance inclusion_mono {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    Mono (inclusion h) := by
  rw [TopCat.mono_iff_injective]
  intro x y hxy
  exact Subtype.ext (congrArg (fun z : B => (z : X)) hxy)

abbrev singularPair {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) : SSetPair.{0} :=
  SSetPair.of (TopCat.toSSet.map (inclusion h))

abbrev relativeChains {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :=
  (singularPair h).chainComplex Q

abbrev RH {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) (n : ℕ) : ModuleCat.{0} ℚ :=
  (singularPair h).homology Q n

-- Definitional link to the accepted absolute singular homology, not a replacement theory.
example (X : TopCat.{0}) (n : ℕ) :
    (TopCat.toSSet.obj X).homology Q n = (H n).obj X := rfl

lemma relativeChains_shortExact {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) :
    ((singularPair h).chainComplexShortComplex Q).ShortExact :=
  (singularPair h).shortExact_chainComplexShortComplex Q

lemma relative_exact_at_absolute {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (ShortComplex.mk
      ((H n).map (inclusion h))
      ((singularPair h).homologyπ Q n)
      ((singularPair h).homologyMap_hom_homologyπ Q n)).Exact :=
  (singularPair h).homology_exact₂ Q n

lemma relative_exact_at_relative {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (ShortComplex.mk
      ((singularPair h).homologyπ Q (n+1))
      ((singularPair h).homologyδ Q (n+1) n rfl)
      ((singularPair h).comp_homologyδ Q (n+1) n rfl)).Exact :=
  (singularPair h).homology_exact₃ Q (n+1) n rfl

lemma relative_exact_at_subspace {X : TopCat.{0}} {A B : Set X} (h : A ⊆ B) (n : ℕ) :
    (ShortComplex.mk
      ((singularPair h).homologyδ Q (n+1) n rfl)
      ((H n).map (inclusion h))
      ((singularPair h).homologyδ_comp Q (n+1) n rfl)).Exact :=
  (singularPair h).homology_exact₁ Q (n+1) n rfl

open Topology
abbrev sk (X : TopCat.{0}) [CWComplex (Set.univ : Set X)] (n : ℕ) : Set X :=
  ⋃ (m : ℕ) (_ : m < n) (j : RelCWComplex.cell (Set.univ : Set X) m),
    RelCWComplex.closedCell m j

lemma sk_mono (X : TopCat.{0}) [CWComplex (Set.univ : Set X)] (n : ℕ) :
    sk X n ⊆ sk X (n+1) :=
by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨hm, hj⟩
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨Nat.lt_succ_of_lt hm, hj⟩⟩

abbrev skeletonPair (X : TopCat.{0}) [CWComplex (Set.univ : Set X)] (n : ℕ) :=
  singularPair (sk_mono X n)

#print axioms relativeChains_shortExact
#print axioms relative_exact_at_absolute
#print axioms relative_exact_at_relative
#print axioms relative_exact_at_subspace
end FiniteCWSingularHomologyEuler
