import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

open CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem exactStoredExpression :
  (
    ∀ (K : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set K)),
      letI : Topology.CWComplex (Set.univ : Set K) := c;
      Topology.CWComplex.Finite (Set.univ : Set K) →
      ∃ C : ChainComplex (ModuleCat.{0} Rat) Nat,
        (∀ n : Nat, Nonempty (C.X n ≅ ModuleCat.of Rat
          (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat))) ∧
        (∀ n : Nat, Nonempty (C.homology n ≅
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
            (ModuleCat.of Rat Rat)).obj K)))
  ) →
  (
    let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
      fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
        (ModuleCat.of Rat Rat);
    (∀ X : TopCat.{0},
      (∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
        letI : Topology.CWComplex (Set.univ : Set K) := c;
        Topology.CWComplex.Finite (Set.univ : Set K) ∧
          Nonempty (ContinuousMap.HomotopyEquiv X K)) →
      (∀ n : Nat, Module.Finite Rat ((H n).obj X)) ∧
        ∃ N : Nat, ∀ n : Nat, N < n →
          CategoryTheory.Limits.IsZero ((H n).obj X)) ∧
    (∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
      letI : Topology.CWComplex (Set.univ : Set X) := c;
      Topology.CWComplex.Finite (Set.univ : Set X) →
        finsum (fun n : Nat =>
          (-1 : Int) ^ n * Int.ofNat (Module.finrank Rat ((H n).obj X))) =
        finsum (fun n : Nat =>
          (-1 : Int) ^ n * Int.ofNat
            (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set X) n))))
  ) :=
  fun (cellularComparison :
    ∀ (K : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set K)),
      letI : Topology.CWComplex (Set.univ : Set K) := c;
      Topology.CWComplex.Finite (Set.univ : Set K) →
      ∃ C : ChainComplex (ModuleCat.{0} Rat) Nat,
        (∀ n : Nat, Nonempty (C.X n ≅ ModuleCat.of Rat
          (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat))) ∧
        (∀ n : Nat, Nonempty (C.homology n ≅
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
            (ModuleCat.of Rat Rat)).obj K)))
  ) => by
    classical
    -- Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
    -- Research insight 02, numbered arguments 3, 5, 6. The step-6 quotient cell
    -- count is not needed for this generic CW comparison; prove the algebraic
    -- Euler identity directly and retain the same specified CW structure.
    -- Literature defect: the linked prerequisite-omissions-and-potential-defects
    -- entry pdf-unrestricted-finite-cw quotes original Remark 3.27 (PDF p.13),
    -- "has a finite CW-model". Its stated correction is: "Keep the Salvetti
    -- homotopy model in general; assert its finiteness for a finite relative
    -- arrangement, in particular in spherical type." We use only the actual
    -- finite CW model supplied in this endpoint, never local finiteness.
    -- Alphabeta, Research insight 02, steps 5 and 6: supply the algebraic
    -- Euler identity by rank-nullity and telescoping, including degree zero.
    have algebraicEuler
        (C : ChainComplex (ModuleCat.{0} Rat) Nat)
        (hfinite : ∀ n, Module.Finite Rat (C.X n))
        (N : Nat) (hzero : ∀ n, N < n → IsZero (C.X n)) :
        (∀ n, Module.Finite Rat (C.homology n)) ∧
        (∀ n, N < n → IsZero (C.homology n)) ∧
        finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) =
          finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) := by
      classical
      let (n : Nat) : Module.Finite Rat (C.X n) := hfinite n
      have finiteH (n : Nat) : Module.Finite Rat (C.homology n) := by
        let S := C.sc n
        have : Module.Finite Rat S.X₂ := hfinite n
        let e := S.moduleCatHomologyIso.toLinearEquiv
        have : Module.Finite Rat S.moduleCatLeftHomologyData.H :=
          inferInstanceAs (Module.Finite Rat
            ((LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles))
        exact Module.Finite.equiv e.symm
      have zeroH (n : Nat) (hn : N < n) : IsZero (C.homology n) :=
        (C.sc n).isZero_homology_of_isZero_X₂ (hzero n hn)
      refine ⟨finiteH, zeroH, ?_⟩
      let r (i j : Nat) : Nat := Module.finrank Rat (LinearMap.range (C.d i j).hom)
      let b (n : Nat) : Nat := Module.finrank Rat (LinearMap.range (C.sc n).g.hom)
      have local_rank (n : Nat) :
          Module.finrank Rat (C.homology n) + b (n+1) + b n =
            Module.finrank Rat (C.X n) := by
        let S := C.sc n
        have : Module.Finite Rat S.X₂ := hfinite n
        have : Module.Finite Rat S.X₁ := hfinite _
        have hq := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
        have hg := S.g.hom.finrank_range_add_finrank_ker
        have hf := S.f.hom.finrank_range_add_finrank_ker
        have ht := S.moduleCatToCycles.finrank_range_add_finrank_ker
        have hk : LinearMap.ker S.moduleCatToCycles = LinearMap.ker S.f.hom :=
          LinearMap.ker_codRestrict _ _ _
        have he := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
        have hb : b (n+1) = Module.finrank Rat (LinearMap.range S.f.hom) := by
          change r (n+1) ((ComplexShape.down Nat).next (n+1)) =
            r ((ComplexShape.down Nat).prev n) n
          rw [ChainComplex.next_nat_succ, ChainComplex.prev]
        change Module.finrank Rat S.homology + b (n+1) + b n = Module.finrank Rat S.X₂
        change Module.finrank Rat (LinearMap.range S.g.hom) +
          Module.finrank Rat (LinearMap.ker S.g.hom) = Module.finrank Rat S.X₂ at hg
        change Module.finrank Rat S.homology =
          Module.finrank Rat ((LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) at he
        rw [hk] at ht
        have hb' : b n = Module.finrank Rat (LinearMap.range S.g.hom) := rfl
        omega
      have bzero : b 0 = 0 := by
        have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp [ComplexShape.down])
        change r 0 ((ComplexShape.down Nat).next 0) = 0
        rw [ChainComplex.next_nat_zero]
        change Module.finrank Rat (LinearMap.range (C.d 0 0).hom) = 0
        rw [hd]
        simp
      have btop : b (N+1) = 0 := by
        have : Subsingleton (C.X (N+1)) :=
          ModuleCat.isZero_iff_subsingleton.mp (hzero (N+1) (by omega))
        have hd : (C.sc (N+1)).g.hom = 0 := by
          change (C.d (N+1) ((ComplexShape.down Nat).next (N+1))).hom = 0
          ext x
          have hx : x = 0 := Subsingleton.elim _ _
          simp [hx]
        change Module.finrank Rat (LinearMap.range (C.sc (N+1)).g.hom) = 0
        rw [hd]
        simp
      have telescope (m : Nat) :
          (∑ n ∈ Finset.range m, (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) =
          (∑ n ∈ Finset.range m, (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) +
            (-1 : Int)^(m+1) * Int.ofNat (b m) := by
        induction m with
        | zero => simp [bzero]
        | succ m ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
          have hr : Int.ofNat (Module.finrank Rat (C.X m)) =
              Int.ofNat (Module.finrank Rat (C.homology m)) + Int.ofNat (b (m+1)) + Int.ofNat (b m) := by
            simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (local_rank m).symm
          rw [hr]
          simp only [pow_succ]
          ring
      have rank_zero_X (n : Nat) (hn : N < n) : Module.finrank Rat (C.X n) = 0 := by
        have := ModuleCat.isZero_iff_subsingleton.mp (hzero n hn)
        exact Module.finrank_zero_of_subsingleton
      have rank_zero_H (n : Nat) (hn : N < n) : Module.finrank Rat (C.homology n) = 0 := by
        have := ModuleCat.isZero_iff_subsingleton.mp (zeroH n hn)
        exact Module.finrank_zero_of_subsingleton
      have sumX : finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) =
          ∑ n ∈ Finset.range (N+1), (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n)) := by
        apply finsum_eq_sum_of_support_subset
        intro n hn
        by_contra h
        have hz := rank_zero_X n (by simpa using h)
        simp [Function.mem_support, hz] at hn
      have sumH : finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) =
          ∑ n ∈ Finset.range (N+1), (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n)) := by
        apply finsum_eq_sum_of_support_subset
        intro n hn
        by_contra h
        have hz := rank_zero_H n (by simpa using h)
        simp [Function.mem_support, hz] at hn
      rw [sumH, sumX]
      simpa [btop] using (telescope (N+1)).symm
  
    let rationalHomologyIso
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
  
    let H : Nat → TopCat.{0} ⥤ ModuleCat.{0} Rat := fun n =>
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
        (ModuleCat.of Rat Rat)
    -- This packages only algebra from the explicit comparison hypothesis.
    -- The characteristic-map and relative-homology construction is still missing.
    have finiteCWCalculation
        (K : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set K))
        (hc : letI := c; Topology.CWComplex.Finite (Set.univ : Set K)) :
        letI := c;
        (∀ n, Module.Finite Rat ((H n).obj K)) ∧
        (∃ N : Nat, ∀ n : Nat, N < n → IsZero ((H n).obj K)) ∧
        finsum (fun n : Nat => (-1 : Int)^n *
          Int.ofNat (Module.finrank Rat ((H n).obj K))) =
        finsum (fun n : Nat => (-1 : Int)^n *
          Int.ofNat (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set K) n))) := by
      letI : Topology.CWComplex (Set.univ : Set K) := c
      letI : Topology.CWComplex.Finite (Set.univ : Set K) := hc
      obtain ⟨C, terms, homologies⟩ := cellularComparison K c hc
      let termIso (n : Nat) := Classical.choice (terms n)
      let homologyIso (n : Nat) := Classical.choice (homologies n)
      have finiteTerms (n : Nat) : Module.Finite Rat (C.X n) := by
        letI := Topology.RelCWComplex.FiniteType.finite_cell
          (C := (Set.univ : Set K)) (D := (∅ : Set K)) n
        exact Module.Finite.equiv (termIso n).symm.toLinearEquiv
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
          (X := K) (C := (Set.univ : Set K)) (D := ∅))
      have zeroTerms (n : Nat) (hn : N < n) : IsZero (C.X n) := by
        letI := hN n (Nat.le_of_lt hn)
        have hz : IsZero (ModuleCat.of Rat
            (Topology.RelCWComplex.cell (Set.univ : Set K) n →₀ Rat)) :=
          ModuleCat.isZero_iff_subsingleton.mpr inferInstance
        exact hz.of_iso (termIso n)
      obtain ⟨finiteHomology, zeroHomology, euler⟩ :=
        algebraicEuler C finiteTerms N zeroTerms
      have rankH (n : Nat) :
          Module.finrank Rat (C.homology n) = Module.finrank Rat ((H n).obj K) :=
        (homologyIso n).toLinearEquiv.finrank_eq
      have rankC (n : Nat) : Module.finrank Rat (C.X n) =
          Nat.card (Topology.RelCWComplex.cell (Set.univ : Set K) n) := by
        letI := Topology.RelCWComplex.FiniteType.finite_cell
          (C := (Set.univ : Set K)) (D := (∅ : Set K)) n
        letI := Fintype.ofFinite (Topology.RelCWComplex.cell (Set.univ : Set K) n)
        rw [(termIso n).toLinearEquiv.finrank_eq, Module.finrank_finsupp]
        simp [Nat.card_eq_fintype_card]
      refine ⟨?_, ⟨N, ?_⟩, ?_⟩
      · intro n
        haveI := finiteHomology n
        exact Module.Finite.equiv (homologyIso n).toLinearEquiv
      · intro n hn
        exact (zeroHomology n hn).of_iso (homologyIso n).symm
      · simpa only [rankH, rankC] using euler
    constructor
    · -- Research insight 02, step 3: use the supplied finite homotopy model.
      -- The finite model is essential; retractions do not supply this premise.
      intro X hX
      obtain ⟨K, c, hc, ⟨e⟩⟩ := hX
      obtain ⟨finiteK, ⟨N, zeroK⟩, _⟩ := finiteCWCalculation K c hc
      refine ⟨?_, N, ?_⟩
      · intro n
        haveI := finiteK n
        exact Module.Finite.equiv (rationalHomologyIso e n).symm.toLinearEquiv
      · intro n hn
        exact (zeroK n hn).of_iso (rationalHomologyIso e n)
    · -- Steps 5 and 6: compute Euler characteristic using c's own cells.
      intro X c hc
      exact (finiteCWCalculation X c hc).2.2

#print axioms exactStoredExpression
