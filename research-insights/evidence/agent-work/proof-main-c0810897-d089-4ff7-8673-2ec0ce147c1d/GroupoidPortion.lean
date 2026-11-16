/-
Released under the Apache 2.0 license; see LICENSE.TauCeti.
Local construction for AsphericalSingularNerveComparison.
-/
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ConnectedFunctor
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace ClassifyingGroupoid
/- Inspired by Alphabeta Math, Research insight 01, Argument and next steps,
step 1 and D-group-cohomology:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
This constructs the vertex-group part of the classifying map. Unlike the
resolution shorthand there, it keeps actual functors and natural isomorphisms.
-/
section General
variable {C : Type} [Category C] [IsGroupoid C] (x₀ : C)
  (hconn : ∀ x : C, Nonempty (x₀ ⟶ x))
def tau (x : C) : x₀ ⟶ x := by
  classical
  exact if h : x = x₀ then eqToHom h.symm else (hconn x).some
omit [IsGroupoid C] in
@[simp] lemma tau_self : tau x₀ hconn x₀ = 𝟙 x₀ := by simp [tau]
variable {M : Type} [Group M]
def vertexFunctor (k : End x₀ ≃* M) : C ⥤ SingleObj M :=
  TauCeti.Groupoid.functorOfEndHom x₀ (tau x₀ hconn) k.toMonoidHom
@[simp] lemma vertexFunctor_map_end (k : End x₀ ≃* M) (g : x₀ ⟶ x₀) :
    (vertexFunctor x₀ hconn k).map g = k (.of g) := by
  simp [vertexFunctor]
lemma vertexFunctor_restrict (k : End x₀ ≃* M) :
    TauCeti.Groupoid.singleObjFunctor x₀ ⋙ vertexFunctor x₀ hconn k =
      k.toSingleObjEquiv.functor := by
  refine CategoryTheory.Functor.ext
    (F := TauCeti.Groupoid.singleObjFunctor x₀ ⋙ vertexFunctor x₀ hconn k)
    (G := k.toSingleObjEquiv.functor) (fun _ => rfl) ?_
  intro a b g
  simp [vertexFunctor, TauCeti.Groupoid.singleObjFunctor, SingleObj.functor]
  rfl
instance vertexFunctor_isEquivalence (k : End x₀ ≃* M) :
    (vertexFunctor x₀ hconn k).IsEquivalence := by
  let E := TauCeti.Groupoid.singleObjEquivalence x₀ hconn
  have : (TauCeti.Groupoid.singleObjFunctor x₀).IsEquivalence := E.isEquivalence_functor
  have : (TauCeti.Groupoid.singleObjFunctor x₀ ⋙ vertexFunctor x₀ hconn k).IsEquivalence := by
    rw [vertexFunctor_restrict]
    infer_instance
  exact CategoryTheory.Functor.isEquivalence_of_comp_left
    (TauCeti.Groupoid.singleObjFunctor x₀) (vertexFunctor x₀ hconn k)
def vertexEquivalence (k : End x₀ ≃* M) : C ≌ SingleObj M :=
  (vertexFunctor x₀ hconn k).asEquivalence
end General

theorem connected (B : TopCat.{0}) [PathConnectedSpace B] (b : B)
    (x : FundamentalGroupoid B) : Nonempty (FundamentalGroupoid.mk b ⟶ x) :=
  FundamentalGroupoid.nonempty_hom _ _
def oppositeIdentification {G : Type} [Group G] (B : TopCat.{0}) (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    FundamentalGroup B b ≃* MulOpposite G :=
  (MulEquiv.opOp _).trans (MulEquiv.op e)
lemma oppositeIdentification_natural {G H : Type} [Group G] [Group H]
    (B C : TopCat.{0}) (b : B) (c : C)
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    (oppositeIdentification C c eC).toMonoidHom.comp (FundamentalGroup.mapOfEq f hf) =
      (MonoidHom.op a).comp (oppositeIdentification B b eB).toMonoidHom := by
  ext x
  exact congrArg MulOpposite.op (DFunLike.congr_fun h (MulOpposite.op x))
def F {G : Type} [Group G] (B : TopCat.{0}) [PathConnectedSpace B] (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    FundamentalGroupoid B ⥤ SingleObj (MulOpposite G) :=
  vertexFunctor (FundamentalGroupoid.mk b) (connected B b) (oppositeIdentification B b e)
instance F_isEquivalence {G : Type} [Group G] (B : TopCat.{0}) [PathConnectedSpace B] (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) : (F B b e).IsEquivalence := by
  unfold F; infer_instance
def equivalence {G : Type} [Group G] (B : TopCat.{0}) [PathConnectedSpace B] (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    FundamentalGroupoid B ≌ SingleObj (MulOpposite G) := (F B b e).asEquivalence

def naturalIso {G H : Type} [Group G] [Group H]
    (B C : TopCat.{0}) [PathConnectedSpace B] [PathConnectedSpace C] (b : B) (c : C)
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    F B b eB ⋙ SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a) ≅
      FundamentalGroupoid.map f ⋙ F C c eC := by
  subst c
  refine TauCeti.Groupoid.natIsoOfEnd (connected B b) (Iso.refl _) ?_
  intro g
  change MonoidHom.op a ((F B b eB).map g) ≫ 𝟙 _ =
    𝟙 _ ≫ (F C (f b) eC).map ((FundamentalGroupoid.map f).map g)
  simp only [Category.comp_id, Category.id_comp]
  change MonoidHom.op a ((F B b eB).map g) = (F C (f b) eC).map ((FundamentalGroupoid.map f).map g)
  change MonoidHom.op a ((vertexFunctor (FundamentalGroupoid.mk b) (connected B b)
    (oppositeIdentification B b eB)).map g) =
    (vertexFunctor (FundamentalGroupoid.mk (f b)) (connected C (f b))
      (oppositeIdentification C (f b) eC)).map ((FundamentalGroupoid.map f).map g)
  rw [vertexFunctor_map_end]
  refine Eq.trans ?_ (vertexFunctor_map_end (FundamentalGroupoid.mk (f b)) (connected C (f b))
    (oppositeIdentification C (f b) eC) ((FundamentalGroupoid.map f).map g)).symm
  have hn := oppositeIdentification_natural B C b (f b) eB eC f rfl a h
  have hm : FundamentalGroup.mapOfEq f rfl (CategoryTheory.End.of g) =
      CategoryTheory.End.of ((FundamentalGroupoid.map f).map g) := by
    rw [FundamentalGroup.mapOfEq_apply]
    ext
    simp
  have hh := DFunLike.congr_fun hn (CategoryTheory.End.of g)
  change oppositeIdentification C (f b) eC
    (FundamentalGroup.mapOfEq f rfl (CategoryTheory.End.of g)) = _ at hh
  rw [hm] at hh
  exact hh.symm
end ClassifyingGroupoid
