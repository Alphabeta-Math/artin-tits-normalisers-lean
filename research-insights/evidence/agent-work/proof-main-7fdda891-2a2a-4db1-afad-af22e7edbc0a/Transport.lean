import Mathlib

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

#print axioms rationalHomologyIso
