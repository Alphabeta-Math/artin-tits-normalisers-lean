import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- The remaining standalone subdivision/excision theorem. This is a proposition,
not an axiom or a proof of its contents. The cokernel is the complex of chains
subordinate to the cover; its homology comparison requires subdivision. -/
def SingularOpenCoverCokernelDescentStatement : Prop :=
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
      ∀ n : Nat, CategoryTheory.IsIso (HomologicalComplex.homologyMap e n)

open CategoryTheory CategoryTheory.Limits

/-- The algebraic short exact sequence does not require openness or a cover.
Alphabeta Research insight 02, numbered step 4, uses its homology sequence.
Departure: first separate the purely algebraic cokernel sequence from the
subdivision theorem that compares the cokernel to chains on the union. -/
theorem signedInclusionShortExact (X : TopCat.{0}) (A B : Set X) :
  let C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
    (ModuleCat.of Rat Rat)
  let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B}
  let TA : TopCat.{0} := TopCat.of A
  let TB : TopCat.{0} := TopCat.of B
  let i : TopCat.Hom I TA := TopCat.ofHom
    (ContinuousMap.inclusion Set.inter_subset_left)
  let j : TopCat.Hom I TB := TopCat.ofHom
    (ContinuousMap.inclusion Set.inter_subset_right)
  let f := biprod.lift (C.map i) (-(C.map j))
  (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := by
  dsimp only
  let C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
    (ModuleCat.of Rat Rat)
  let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let f := biprod.lift (C.map i) (-(C.map j))
  change (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact
  have hi : Function.Injective i := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : A => z.val) h)
  have : Mono i := (TopCat.mono_iff_injective i).mpr hi
  have : Mono (C.map i) := by dsimp [C]; infer_instance
  have : Mono f := mono_of_mono_fac (biprod.lift_fst (C.map i) (-(C.map j)))
  exact { exact := ShortComplex.exact_cokernel f }

#print axioms signedInclusionShortExact

/-- The remaining integration uses this library homology sequence, without any
connectedness or CW hypothesis. The geometric comparison still must be proved. -/
theorem chainSequenceAvailable
    (S : ShortComplex (ChainComplex (ModuleCat.{0} Rat) Nat))
    (hS : S.ShortExact) :
    Epi (HomologicalComplex.homologyMap S.g 0) ∧
    ∀ n : Nat,
      (ShortComplex.mk (HomologicalComplex.homologyMap S.f n)
        (HomologicalComplex.homologyMap S.g n)
        (by rw [← HomologicalComplex.homologyMap_comp, S.zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
      (ShortComplex.mk (HomologicalComplex.homologyMap S.g (n + 1))
        (hS.δ (n + 1) n (by simp)) (hS.comp_δ (n + 1) n (by simp))).Exact ∧
      (ShortComplex.mk (hS.δ (n + 1) n (by simp))
        (HomologicalComplex.homologyMap S.f n)
        (hS.δ_comp (n + 1) n (by simp))).Exact := by
  have := hS.epi_g
  refine ⟨HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 ?_, ?_⟩
  · intro j
    simp
  · intro n
    exact ⟨hS.homology_exact₂ n,
      hS.homology_exact₃ (n + 1) n (by simp),
      hS.homology_exact₁ (n + 1) n (by simp)⟩

#print axioms chainSequenceAvailable

/-- The signed chain map is well-defined for arbitrary A and B; openness is
needed only for the missing subdivision comparison. RI 02, numbered step 4. -/
theorem signedAugmentationExists :
let C : CategoryTheory.Functor TopCat.{0} (ChainComplex (ModuleCat.{0} Rat) Nat) :=
    (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
      (ModuleCat.of Rat Rat)
  ∀ (X : TopCat.{0}) (A B : Set X),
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
        CategoryTheory.Limits.biprod.desc (C.map a) (C.map b) := by
  dsimp only
  intro X A B
  let C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
    (ModuleCat.of Rat Rat)
  let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
  let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
    TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
  let a : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let b : TopCat.of B ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f := biprod.lift (C.map i) (-(C.map j))
  let g := biprod.desc (C.map a) (C.map b)
  change ∃ e : cokernel f ⟶ C.obj X, cokernel.π f ≫ e = g
  have hij : i ≫ a = j ≫ b := rfl
  have hfg : f ≫ g = 0 := by
    dsimp [f, g]
    simp only [biprod.lift_desc, Preadditive.neg_comp, ← C.map_comp, hij,
      add_neg_cancel]
  exact ⟨cokernel.desc f g hfg, cokernel.π_desc f g hfg⟩

#print axioms signedAugmentationExists

/-- Unchanged accepted endpoint, retained for conditional integration. -/
def MayerVietorisTarget : Prop :=
let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj (ModuleCat.of Rat Rat);
∀ (X : TopCat.{0}) (A B : Set X),
  IsOpen A → IsOpen B → A ∪ B = Set.univ →
  let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B};
  let TA : TopCat.{0} := TopCat.of A;
  let TB : TopCat.{0} := TopCat.of B;
  let i : TopCat.Hom I TA := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left);
  let j : TopCat.Hom I TB := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right);
  let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let alpha := fun n : Nat =>
    LinearMap.prod (ModuleCat.Hom.hom ((H n).map i)) (-(ModuleCat.Hom.hom ((H n).map j)));
  let beta := fun n : Nat =>
    LinearMap.coprod (ModuleCat.Hom.hom ((H n).map a)) (ModuleCat.Hom.hom ((H n).map b));
  ∃ delta : (n : Nat) → ((H (n + 1)).obj X) →ₗ[Rat] ((H n).obj I),
    Function.Surjective (beta 0) ∧
    ∀ n : Nat,
      LinearMap.range (alpha n) = LinearMap.ker (beta n) ∧
      LinearMap.range (beta (n + 1)) = LinearMap.ker (delta n) ∧
      LinearMap.range (delta n) = LinearMap.ker (alpha n)
