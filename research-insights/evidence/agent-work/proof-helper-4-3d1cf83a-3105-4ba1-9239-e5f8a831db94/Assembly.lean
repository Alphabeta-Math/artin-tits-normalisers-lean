import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory

noncomputable def rationalHomologyIso
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y) (n : Nat) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
      (ModuleCat.of Rat Rat)).obj X) ≅
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
      (ModuleCat.of Rat Rat)).obj Y) := by
  -- Research insight 02, step 3: transport actual singular homology along
  -- the supplied homotopy equivalence. This alone makes no CW finiteness claim.
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)
  let f : X ⟶ Y := TopCat.ofHom e.toFun
  let g : Y ⟶ X := TopCat.ofHom e.invFun
  have hleft : H.map (f ≫ g) = H.map (𝟙 X) := by
    obtain ⟨h⟩ := e.left_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h
      (ModuleCat.of Rat Rat) n
  have hright : H.map (g ≫ f) = H.map (𝟙 Y) := by
    obtain ⟨h⟩ := e.right_inv
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor h
      (ModuleCat.of Rat Rat) n
  exact ⟨H.map f, H.map g,
    by rw [← H.map_comp, hleft, H.map_id],
    by rw [← H.map_comp, hright, H.map_id]⟩



open CategoryTheory.Limits

-- These algebraic facts require no cellular comparison theorem.
theorem homology_finite_of_finite_chain
    (C : ChainComplex (ModuleCat.{0} Rat) Nat) (n : Nat)
    [Module.Finite Rat (C.X n)] : Module.Finite Rat (C.homology n) := by
  haveI : Module.Finite Rat (C.cycles n) :=
    Module.Finite.of_injective (C.iCycles n).hom
      ((ModuleCat.mono_iff_injective (C.iCycles n)).mp inferInstance)
  exact Module.Finite.of_surjective (C.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance)


theorem homology_isZero_of_isZero_chain
    (C : ChainComplex (ModuleCat.{0} Rat) Nat) (n : Nat)
    (h : IsZero (C.X n)) : IsZero (C.homology n) :=
  (C.sc n).isZero_homology_of_isZero_X₂ h

-- The cell types are selected by the CW instance bound to K here.
theorem cellular_homology_finite_bounded
    (K : TopCat.{0}) [c : Topology.CWComplex (Set.univ : Set K)]
    [Topology.CWComplex.Finite (Set.univ : Set K)]
    (C : ChainComplex (ModuleCat.{0} Rat) Nat)
    (termIso : ∀ n : Nat, C.X n ≅ ModuleCat.of Rat
      (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat)) :
    (∀ n : Nat, Module.Finite Rat (C.homology n)) ∧
    ∃ N : Nat, ∀ n : Nat, N < n → IsZero (C.homology n) := by
  classical
  have hfinite (n : Nat) : Module.Finite Rat (C.X n) := by
    haveI : Finite (Topology.RelCWComplex.cell (Set.univ : Set K) n) :=
      Topology.RelCWComplex.FiniteType.finite_cell n
    exact Module.Finite.equiv (termIso n).symm.toLinearEquiv
  refine ⟨fun n => @homology_finite_of_finite_chain C n (hfinite n), ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
      (X := K) (C := (Set.univ : Set K)) (D := ∅))
  refine ⟨N, fun n hn => ?_⟩
  haveI : IsEmpty (Topology.RelCWComplex.cell (Set.univ : Set K) n) :=
    hN n (Nat.le_of_lt hn)
  have hz : IsZero (ModuleCat.of Rat
      (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat)) :=
    ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  exact homology_isZero_of_isZero_chain C n (hz.of_iso (termIso n))

noncomputable abbrev rationalHomology (n : Nat) : TopCat.{0} ⥤ ModuleCat.{0} Rat :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)

-- Research insight 02, numbered argument 3: finiteness and boundedness
-- are carried by singular homology along an actual homotopy equivalence.
theorem rational_finite_bounded_transport
    {X Y : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : (∀ n : Nat, Module.Finite Rat ((rationalHomology n).obj Y)) ∧
      ∃ N : Nat, ∀ n : Nat, N < n → IsZero ((rationalHomology n).obj Y)) :
    (∀ n : Nat, Module.Finite Rat ((rationalHomology n).obj X)) ∧
      ∃ N : Nat, ∀ n : Nat, N < n → IsZero ((rationalHomology n).obj X) := by
  refine ⟨fun n => ?_, ?_⟩
  · haveI := hY.1 n
    exact Module.Finite.equiv (rationalHomologyIso e n).symm.toLinearEquiv
  · obtain ⟨N, hN⟩ := hY.2
    exact ⟨N, fun n hn => (hN n hn).of_iso (rationalHomologyIso e n)⟩

-- This is conditional assembly, with the comparison exposed as an argument.
theorem singular_finite_bounded_of_cellular_comparison
    (K : TopCat.{0}) [c : Topology.CWComplex (Set.univ : Set K)]
    [Topology.CWComplex.Finite (Set.univ : Set K)]
    (C : ChainComplex (ModuleCat.{0} Rat) Nat)
    (termIso : ∀ n : Nat, C.X n ≅ ModuleCat.of Rat
      (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat))
    (comparison : ∀ n : Nat, C.homology n ≅ (rationalHomology n).obj K) :
    (∀ n : Nat, Module.Finite Rat ((rationalHomology n).obj K)) ∧
    ∃ N : Nat, ∀ n : Nat, N < n → IsZero ((rationalHomology n).obj K) := by
  obtain ⟨hf, N, hN⟩ := cellular_homology_finite_bounded K C termIso
  refine ⟨fun n => ?_, N, fun n hn => ?_⟩
  · haveI := hf n
    exact Module.Finite.equiv (comparison n).toLinearEquiv
  · exact (hN n hn).of_iso (comparison n).symm

-- One explicitly typed input suffices for the finite-homotopy-model half
-- of FiniteCWSingularHomologyEuler. It is not proved or postulated as an axiom here.
theorem finite_model_finite_bounded_of_comparison
    (cellularComparison :
      ∀ (K : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set K)),
        letI : Topology.CWComplex (Set.univ : Set K) := c;
        Topology.CWComplex.Finite (Set.univ : Set K) →
        ∃ C : ChainComplex (ModuleCat.{0} Rat) Nat,
          (∀ n : Nat, Nonempty (C.X n ≅ ModuleCat.of Rat
            (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat))) ∧
          (∀ n : Nat, Nonempty (C.homology n ≅ (rationalHomology n).obj K))) :
    ∀ X : TopCat.{0},
      (∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
        letI : Topology.CWComplex (Set.univ : Set K) := c;
        Topology.CWComplex.Finite (Set.univ : Set K) ∧
          Nonempty (ContinuousMap.HomotopyEquiv X K)) →
      (∀ n : Nat, Module.Finite Rat ((rationalHomology n).obj X)) ∧
        ∃ N : Nat, ∀ n : Nat, N < n → IsZero ((rationalHomology n).obj X) := by
  intro X hX
  obtain ⟨K, c, hc, ⟨e⟩⟩ := hX
  letI : Topology.CWComplex (Set.univ : Set K) := c
  haveI : Topology.CWComplex.Finite (Set.univ : Set K) := hc
  obtain ⟨C, ht, hh⟩ := cellularComparison K c hc
  exact rational_finite_bounded_transport e
    (singular_finite_bounded_of_cellular_comparison K C
      (fun n => Classical.choice (ht n)) (fun n => Classical.choice (hh n)))

#print axioms rationalHomologyIso
#print axioms homology_finite_of_finite_chain
#print axioms homology_isZero_of_isZero_chain
#print axioms cellular_homology_finite_bounded
#print axioms rational_finite_bounded_transport
#print axioms singular_finite_bounded_of_cellular_comparison
#print axioms finite_model_finite_bounded_of_comparison
