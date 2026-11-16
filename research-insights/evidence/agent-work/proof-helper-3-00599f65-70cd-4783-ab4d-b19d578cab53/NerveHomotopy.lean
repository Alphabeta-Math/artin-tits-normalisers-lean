/-
Released under the Apache 2.0 license; see LICENSE.TauCeti.
Local construction for AsphericalSingularNerveComparison.
-/
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
namespace ClassifyingGroupoid
variable {C D : Type} [Category.{0} C] [Category.{0} D]
/- Alphabeta Math, Research insight 01, Argument and next steps, step 1,
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
The classifying comparison is implemented with simplicial precomposition.
This explicit prism supplies the homotopy omitted by the resolution shorthand. -/
/-- The actual prism of a natural transformation, evaluated on each simplex. -/
def nervePrism {F G : C ⥤ D} (α : F ⟶ G) : nerve C ⊗ SSet.stdSimplex.obj (SimplexCategory.mk 1) ⟶ nerve D where
  app _n := ↾fun p => p.1.prod'
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor ⋙
      ComposableArrows.mk₁ α) ⋙ evaluationUncurried C D
  naturality _ _ _ := rfl

def nerveNatTransHomotopy {F G : C ⥤ D} (α : F ⟶ G) :
    SSet.Homotopy (nerveMap F) (nerveMap G) where
  h := nervePrism α
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply CategoryTheory.Functor.ext
    case h_obj => intro i; rfl
    case h_map =>
      intro i j f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change F.map (s.map f) ≫ 𝟙 _ = F.map (s.map f)
      simp
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    apply CategoryTheory.Functor.ext
    case h_obj => intro i; rfl
    case h_map =>
      intro i j f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change G.map (s.map f) ≫ 𝟙 _ = G.map (s.map f)
      simp
end ClassifyingGroupoid
