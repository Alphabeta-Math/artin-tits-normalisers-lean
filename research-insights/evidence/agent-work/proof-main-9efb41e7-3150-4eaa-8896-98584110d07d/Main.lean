import Adapter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial

theorem endpoint :
  let C : CategoryTheory.Functor TopCat.{0} (ChainComplex (ModuleCat.{0} Rat) Nat) :=
      (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
        (ModuleCat.of Rat Rat)
    ∀ (X : TopCat.{0}) (A B : Set X),
      IsOpen A → IsOpen B → A ∪ B = Set.univ →
      let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B}
      let TA : TopCat.{0} := TopCat.of A
      let TB : TopCat.{0} := TopCat.of B
      let i : TopCat.Hom I TA := TopCat.ofHom
        (ContinuousMap.inclusion Set.inter_subset_left)
      let j : TopCat.Hom I TB := TopCat.ofHom
        (ContinuousMap.inclusion Set.inter_subset_right)
      let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      let f := CategoryTheory.Limits.biprod.lift (C.map i) (-(C.map j))
      ∃ e : CategoryTheory.Limits.cokernel f ⟶ C.obj X,
        CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π f) e =
          CategoryTheory.Limits.biprod.desc (C.map a) (C.map b) ∧
        ∀ n : Nat, CategoryTheory.IsIso (HomologicalComplex.homologyMap e n) :=
by
  classical
  -- Research insight 02, numbered step 4: supply its chain-level open-cover
  -- input before using the long exact sequence.  The report cites classical
  -- Mayer--Vietoris; here subdivision proves the needed small-chain comparison
  -- directly.  No Mayer--Vietoris conclusion is assumed.
  change ∀ (X : TopCat.{0}) (A B : Set X), IsOpen A → IsOpen B → A ∪ B = Set.univ → _
  intro X A B hA hB hAB
  dsimp only
  let SA := TopCat.toSSet.subcomplexOfSet A
  let SB := TopCat.toSSet.subcomplexOfSet B
  let S := SA ⊔ SB
  let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let f := biprod.lift (BinarySingularDescent.C.map i) (-(BinarySingularDescent.C.map j))
  -- The algebraic pushout is the actual cokernel of (i_*,-j_*).
  -- Passing through subcomplex ranges respects the actual subspace maps.
  have hp := (BinarySingularDescent.singularPushout X A B).map BinarySingularDescent.F
  let q := biprod.desc
    (BinarySingularDescent.F.map (BinarySingularDescent.leftMap A B))
    (BinarySingularDescent.F.map (BinarySingularDescent.rightMap A B))
  have hq : IsColimit (CokernelCofork.ofπ q (by
      exact hp.cokernelCofork.condition)) := hp.isColimitCokernelCofork
  let E : cokernel f ≅ S.toSSet.chainComplex BinarySingularDescent.Q :=
    (cokernelIsCokernel f).coconePointUniqueUpToIso hq
  have hE : cokernel.π f ≫ E.hom = q :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel f) hq WalkingParallelPair.one
  -- Openness and the cover hypothesis are used precisely in the small-simplices
  -- theorem.  Its chain homotopy equivalence includes ordinary degree zero;
  -- neither connectedness nor a nonempty intersection is needed.
  have hU : TopCat.SmallSimplicesCondition (Bool.rec A B) := by
    apply TopCat.SmallSimplicesCondition.of_isOpen
    · intro b; cases b <;> assumption
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ A ∪ B := by rw [hAB]; trivial
      rcases hx with hx | hx
      · exact ⟨false, hx⟩
      · exact ⟨true, hx⟩
  have hS : TopCat.toSSet.subcomplexOfSets (Bool.rec A B) = S :=
    TopCat.toSSet.subcomplexOfSets_bool _
  let t : S.toSSet.chainComplex BinarySingularDescent.Q ⟶ BinarySingularDescent.C.obj X :=
    SSet.chainComplexMap S.ι BinarySingularDescent.Q
  have ht : ∀ n : Nat, IsIso (HomologicalComplex.homologyMap t n) := by
    intro n
    obtain ⟨h, hh⟩ := hU.homotopyEquivalences BinarySingularDescent.Q
    have hi : IsIso (HomologicalComplex.homologyMap h.hom n) :=
      (h.toHomologyIso n).isIso_hom
    rw [hh] at hi
    have hi' : IsIso (HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.subcomplexOfSets (Bool.rec A B)).ι
          BinarySingularDescent.Q) n) := hi
    rw [hS] at hi'
    exact hi' 
  refine ⟨E.hom ≫ t, ?_, ?_⟩
  · change cokernel.π f ≫ (E.hom ≫ t) = _
    rw [← Category.assoc, hE]
    apply biprod.hom_ext'
    · simp only [q, biprod.inl_desc_assoc, biprod.inl_desc]
      change BinarySingularDescent.F.map (BinarySingularDescent.leftMap A B) ≫
          BinarySingularDescent.F.map S.ι =
        BinarySingularDescent.F.map (TopCat.toSSet.map (BinarySingularDescent.inclusion A))
      rw [← Functor.map_comp]
      congr 1

    · simp only [q, biprod.inr_desc_assoc, biprod.inr_desc]
      change BinarySingularDescent.F.map (BinarySingularDescent.rightMap A B) ≫
          BinarySingularDescent.F.map S.ι =
        BinarySingularDescent.F.map (TopCat.toSSet.map (BinarySingularDescent.inclusion B))
      rw [← Functor.map_comp]
      congr 1

  · intro n
    rw [HomologicalComplex.homologyMap_comp]
    letI := ht n
    infer_instance

#print axioms endpoint
