/-
Released under the Apache 2.0 license; see LICENSE.TauCeti.
Local construction for AsphericalSingularNerveComparison.
-/
import GroupoidPortion
import NerveHomotopy
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace ClassifyingGroupoid
lemma nerveMap_comp_eq {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (F : C ⥤ D) (A : D ⥤ E) : nerveMap (F ⋙ A) = nerveMap F ≫ nerveMap A := rfl

def precomposeHomotopy {S T U : SSet.{0}} {f g : T ⟶ U}
    (H : SSet.Homotopy f g) (p : S ⟶ T) : SSet.Homotopy (p ≫ f) (p ≫ g) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm p)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

def naturalNerveHomotopy {G H : Type} [Group G] [Group H]
    (B C : TopCat.{0}) [PathConnectedSpace B] [PathConnectedSpace C] (b : B) (c : C)
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    SSet.Homotopy
      (nerveMap (F B b eB) ≫ nerveMap
        (SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a)))
      (nerveMap (FundamentalGroupoid.map f) ≫ nerveMap (F C c eC)) := by
  simpa only [nerveMap_comp_eq] using
    nerveNatTransHomotopy (naturalIso B C b c eB eC f hf a h).hom

/-- An adapter for helper 1's actual strictly natural singular-to-groupoid map.
The argument is data, not an axiom or an assertion that this helper is proved here. -/
def kappaConnected
    (η : ∀ B : TopCat.{0}, TopCat.toSSet.obj B ⟶ nerve (FundamentalGroupoid B))
    {G : Type} [Group G] (B : TopCat.{0}) [PathConnectedSpace B] (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    TopCat.toSSet.obj B ⟶ nerve (SingleObj (MulOpposite G)) :=
  η B ≫ nerveMap (F B b e)

def kappaNaturalityHomotopy
    (η : ∀ B : TopCat.{0}, TopCat.toSSet.obj B ⟶ nerve (FundamentalGroupoid B))
    (ηnatural : ∀ (B C : TopCat.{0}) (f : ContinuousMap B C),
      η B ≫ nerveMap (FundamentalGroupoid.map f) =
        TopCat.toSSet.map (TopCat.ofHom f) ≫ η C)
    {G H : Type} [Group G] [Group H]
    (B C : TopCat.{0}) [PathConnectedSpace B] [PathConnectedSpace C] (b : B) (c : C)
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    SSet.Homotopy
      (kappaConnected η B b eB ≫ nerveMap
        (SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a)))
      (TopCat.toSSet.map (TopCat.ofHom f) ≫ kappaConnected η C c eC) := by
  have q := precomposeHomotopy (naturalNerveHomotopy B C b c eB eC f hf a h) (η B)
  have hr : η B ≫ (nerveMap (FundamentalGroupoid.map f) ≫ nerveMap (F C c eC)) =
      TopCat.toSSet.map (TopCat.ofHom f) ≫ kappaConnected η C c eC := by
    rw [← Category.assoc, ηnatural, Category.assoc]
    rfl
  rw [hr] at q
  simpa only [kappaConnected, Category.assoc] using q

/-- The same family, with the accepted endpoint's aspherical and CW arguments. -/
def kappa
    (η : ∀ B : TopCat.{0}, TopCat.toSSet.obj B ⟶ nerve (FundamentalGroupoid B))
    (G : Type) [Group G] (B : TopCat.{0}) (b : B)
    (h : TauCeti.IsAspherical B b) (_cw : Topology.CWComplex (Set.univ : Set B))
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    TopCat.toSSet.obj B ⟶ nerve (SingleObj (MulOpposite G)) := by
  letI : PathConnectedSpace B := h.pathConnectedSpace
  exact kappaConnected η B b e

/-- Naturality for the exact argument list of the accepted family. -/
def kappaHomotopy
    (η : ∀ B : TopCat.{0}, TopCat.toSSet.obj B ⟶ nerve (FundamentalGroupoid B))
    (ηnatural : ∀ (B C : TopCat.{0}) (f : ContinuousMap B C),
      η B ≫ nerveMap (FundamentalGroupoid.map f) =
        TopCat.toSSet.map (TopCat.ofHom f) ≫ η C)
    (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
    (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
    (cwB : Topology.CWComplex (Set.univ : Set B))
    (cwC : Topology.CWComplex (Set.univ : Set C))
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    SSet.Homotopy
      (kappa η G B b hB cwB eB ≫ nerveMap
        (SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a)))
      (TopCat.toSSet.map (TopCat.ofHom f) ≫ kappa η H C c hC cwC eC) := by
  letI : PathConnectedSpace B := hB.pathConnectedSpace
  letI : PathConnectedSpace C := hC.pathConnectedSpace
  exact kappaNaturalityHomotopy η ηnatural B C b c eB eC f hf a h
end ClassifyingGroupoid
