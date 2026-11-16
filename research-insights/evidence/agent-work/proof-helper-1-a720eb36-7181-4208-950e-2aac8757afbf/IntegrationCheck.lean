import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import TauCeti.Topology.Homotopy.Path
import Obligations

-- This reuses an actual proved moving-basepoint comparison; it does not
-- supply the missing geometric free homotopy between meridian loops.
example {X : Type*} [TopologicalSpace X] {x y : X}
    {γ₀ : Path x x} {γ₁ : Path y y}
    (h : (γ₀ : C(unitInterval, X)).HomotopicWith (γ₁ : C(unitInterval, X))
      (fun p => p 0 = p 1)) :
    ∃ δ : Path x y, (γ₀.trans δ).Homotopic (δ.trans γ₁) :=
  Path.exists_trans_homotopic_trans_of_homotopicWith h

#check Planar.verticalEquiv
#check Planar.exists_lineStraightening
#check Planar.zeroPlaneComparison
#check Planar.lowerTreeFacts
#check Planar.standardLoop
#check Path.exists_trans_homotopic_trans_of_homotopicWith
#print axioms Planar.verticalEquiv
#print axioms Planar.exists_lineStraightening
#print axioms Path.exists_trans_homotopic_trans_of_homotopicWith
