import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

noncomputable section
namespace AsphericalEta

abbrev singular (B : TopCat.{0}) : SSet.{0} := TopCat.toSSet.obj B

abbrev piNerve (B : TopCat.{0}) : SSet.{0} := nerve (FundamentalGroupoid B)

/-- The affine edge with barycentric coordinates `(1-t,t)`. -/
def affineEdge (B : TopCat.{0}) (s : (singular B).obj (op ⦋1⦌)) :
    Path ((B.toSSetObjEquiv (op ⦋1⦌) s) (.single 0))
      ((B.toSSetObjEquiv (op ⦋1⦌) s) (.single 1)) where
  toFun t := B.toSSetObjEquiv (op ⦋1⦌) s (Convexity.StdSimplex.homeomorphI.symm t)
  continuous_toFun := (B.toSSetObjEquiv (op ⦋1⦌) s).continuous.comp
    Convexity.StdSimplex.homeomorphI.symm.continuous
  source' := by simp
  target' := by simp

/-- Exact degree-zero and affine-edge characterization of the eta supplied by helper 1. -/
def CharacterizesEta (B : TopCat.{0}) (eta : singular B ⟶ piNerve B) : Prop :=
  (∀ s : (singular B).obj (op ⦋0⦌),
    eta.app (op ⦋0⦌) s = ComposableArrows.mk₀
      (FundamentalGroupoid.mk (B.toSSetObjEquiv (op ⦋0⦌) s (.single 0)))) ∧
  (∀ s : (singular B).obj (op ⦋1⦌),
    eta.app (op ⦋1⦌) s = ComposableArrows.mk₁
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (affineEdge B s))))

/- Alphabeta Math, Research insight 01, Argument and next steps,
   numbered step 1 and D-group-cohomology:
   https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
   The resolution shorthand is replaced here by a map-specific boundary-lifting
   problem. The following proposition is a missing supplier, not an assertion.
   No Kan instance, weak equivalence, or model-category instance is assumed. -/
def AsphericalEtaBoundaryLifting : Prop :=
  ∀ (B : TopCat.{0}) (b : B), TauCeti.IsAspherical B b →
    Topology.CWComplex (Set.univ : Set B) →
    ∀ (eta : singular B ⟶ piNerve B), CharacterizesEta B eta →
      ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι eta

/-- Two copies of a simplicial set, with the explicit sum model. -/
private def double (X : SSet.{0}) : SSet.{0} where
  obj n := X.obj n ⊕ X.obj n
  map a := TypeCat.ofHom (Sum.map (X.map a) (X.map a))
  map_id n := by ext x; cases x <;> simp
  map_comp a b := by ext x; cases x <;> simp

private def doubleDesc {X Y : SSet.{0}} (f g : X ⟶ Y) : double X ⟶ Y where
  app n := TypeCat.ofHom (Sum.elim (f.app n) (g.app n))
  naturality a b k := by
    ext x
    cases x with
    | inl x => exact congr($(f.naturality k) x)
    | inr x => exact congr($(g.naturality k) x)

private def cylinderEnds (X : SSet.{0}) : double X ⟶ X ⊗ Δ[1] :=
  doubleDesc SSet.ι₀ SSet.ι₁

private theorem cylinderEnds_mono (X : SSet.{0}) : Mono (cylinderEnds X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (congrArg Prod.fst hab)
    | inr b =>
      have hh := congrArg (fun z => SSet.stdSimplex.objEquiv z.2 (0 : Fin (n.unop.len + 1))) hab
      change (0 : Fin 2) = 1 at hh
      exact (Fin.zero_ne_one hh).elim
  | inr a =>
    cases b with
    | inl b =>
      have hh := congrArg (fun z => SSet.stdSimplex.objEquiv z.2 (0 : Fin (n.unop.len + 1))) hab
      change (1 : Fin 2) = 0 at hh
      exact (Fin.zero_ne_one hh.symm).elim
    | inr b => exact congrArg Sum.inr (congrArg Prod.fst hab)

/-- Boundary lifting gives actual simplicial homotopies between lifts of the same map. -/
theorem homotopy_of_boundary_lifting {X E Y : SSet.{0}} (p : E ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p)
    (f g : X ⟶ E) (heq : f ≫ p = g ≫ p) : Nonempty (SSet.Homotopy f g) := by
  have hI : SSet.modelCategoryQuillen.I.rlp p := by
    rintro _ _ _ ⟨n⟩
    exact hp n
  have hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    exact hI
  have : Mono (cylinderEnds X) := cylinderEnds_mono X
  have : HasLiftingProperty (cylinderEnds X) p :=
    hrlp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (doubleDesc f g) (cylinderEnds X) p (fst X Δ[1] ≫ f ≫ p) := by
    constructor
    ext n x
    cases x with
    | inl x => rfl
    | inr x => exact congrFun (congrArg (fun k => k.app n) heq.symm) x
  refine ⟨{ h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · ext n x
    exact congrFun (congrArg (fun k => k.app n) sq.fac_left) (Sum.inl x)
  · ext n x
    exact congrFun (congrArg (fun k => k.app n) sq.fac_left) (Sum.inr x)
  · ext n x
    exact x.1.property.elim

/-- Boundary lifting supplies a strict section and an actual simplicial homotopy. -/
theorem section_of_boundary_lifting {E Y : SSet.{0}} (p : E ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p) :
    ∃ r : Y ⟶ E, r ≫ p = 𝟙 Y ∧ Nonempty (SSet.Homotopy (p ≫ r) (𝟙 E)) := by
  have hI : SSet.modelCategoryQuillen.I.rlp p := by
    rintro _ _ _ ⟨n⟩
    exact hp n
  have hrlp : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    exact hI
  let i := (⊥ : Y.Subcomplex).ι
  let t : (⊥ : Y.Subcomplex).toSSet ⟶ E := SSet.Subcomplex.isInitialBot.to E
  have : HasLiftingProperty i p :=
    hrlp _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq t i p (𝟙 Y) := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  apply homotopy_of_boundary_lifting p hp
  simp [sq.fac_right]

/-- Once the topological boundary-extension supplier is proved, the forward map
    of this rational chain homotopy equivalence is literally `chainComplexMap eta`. -/
def chainEquivOfBoundaryLifting {E Y : SSet.{0}} (eta : E ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι eta) :
    HomotopyEquiv (E.chainComplex (ModuleCat.of Rat Rat))
      (Y.chainComplex (ModuleCat.of Rat Rat)) := by
  let r := (section_of_boundary_lifting eta hp).choose
  have hr := (section_of_boundary_lifting eta hp).choose_spec.1
  let H := Classical.choice (section_of_boundary_lifting eta hp).choose_spec.2
  refine { hom := SSet.chainComplexMap eta (ModuleCat.of Rat Rat)
           inv := SSet.chainComplexMap r (ModuleCat.of Rat Rat)
           homotopyHomInvId := ?_
           homotopyInvHomId := ?_ }
  · have HH := H.chainComplexMap (ModuleCat.of Rat Rat)
    change Homotopy
      (((SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)).map (eta ≫ r))
      (((SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)).map (𝟙 E)) at HH
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at HH
    exact HH
  · apply Homotopy.ofEq
    change ((SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)).map r ≫
      ((SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)).map eta = _
    rw [← CategoryTheory.Functor.map_comp, hr, CategoryTheory.Functor.map_id]

/-- The selected forward map is fixed, rather than chosen via an unrelated isomorphism. -/
theorem chainEquivOfBoundaryLifting_hom {E Y : SSet.{0}} (eta : E ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι eta) :
    (chainEquivOfBoundaryLifting eta hp).hom =
      SSet.chainComplexMap eta (ModuleCat.of Rat Rat) := rfl

/-- This is conditional on the explicitly named missing supplier. -/
theorem inverse_of_supplier (supply : AsphericalEtaBoundaryLifting)
    (B : TopCat.{0}) (b : B) (h : TauCeti.IsAspherical B b)
    (cw : Topology.CWComplex (Set.univ : Set B))
    (eta : singular B ⟶ piNerve B) (hc : CharacterizesEta B eta) :
    ∃ r : piNerve B ⟶ singular B,
      Nonempty (SSet.Homotopy (eta ≫ r) (𝟙 (singular B))) ∧
      Nonempty (SSet.Homotopy (r ≫ eta) (𝟙 (piNerve B))) := by
  obtain ⟨r, hr, H⟩ := section_of_boundary_lifting eta (supply B b h cw eta hc)
  refine ⟨r, H, ?_⟩
  exact ⟨SSet.RelativeMorphism.Homotopy.ofEq
    (congrArg SSet.RelativeMorphism.botEquiv.symm hr)⟩

def rationalComparisonOfSupplier (supply : AsphericalEtaBoundaryLifting)
    (B : TopCat.{0}) (b : B) (h : TauCeti.IsAspherical B b)
    (cw : Topology.CWComplex (Set.univ : Set B))
    (eta : singular B ⟶ piNerve B) (hc : CharacterizesEta B eta) :
    HomotopyEquiv ((singular B).chainComplex (ModuleCat.of Rat Rat))
      ((piNerve B).chainComplex (ModuleCat.of Rat Rat)) :=
  chainEquivOfBoundaryLifting eta (supply B b h cw eta hc)

theorem rationalComparisonOfSupplier_hom (supply : AsphericalEtaBoundaryLifting)
    (B : TopCat.{0}) (b : B) (h : TauCeti.IsAspherical B b)
    (cw : Topology.CWComplex (Set.univ : Set B))
    (eta : singular B ⟶ piNerve B) (hc : CharacterizesEta B eta) :
    (rationalComparisonOfSupplier supply B b h cw eta hc).hom =
      SSet.chainComplexMap eta (ModuleCat.of Rat Rat) := rfl

#print AsphericalEtaBoundaryLifting
#print CharacterizesEta
#check section_of_boundary_lifting
#check chainEquivOfBoundaryLifting
#check inverse_of_supplier
#check rationalComparisonOfSupplier
#check rationalComparisonOfSupplier_hom
#print axioms affineEdge
#print axioms CharacterizesEta
#print axioms AsphericalEtaBoundaryLifting
#print axioms homotopy_of_boundary_lifting
#print axioms section_of_boundary_lifting
#print axioms chainEquivOfBoundaryLifting
#print axioms chainEquivOfBoundaryLifting_hom
#print axioms inverse_of_supplier
#print axioms rationalComparisonOfSupplier
#print axioms rationalComparisonOfSupplier_hom

end AsphericalEta
