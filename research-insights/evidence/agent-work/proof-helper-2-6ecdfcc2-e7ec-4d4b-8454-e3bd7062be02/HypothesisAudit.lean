import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

open CategoryTheory
open SSet.modelCategoryQuillen
variable (B : TopCat.{0})
#synth SSet.KanComplex (TopCat.toSSet.obj B)
#synth SSet.KanComplex (nerve (FundamentalGroupoid B))
#synth HomotopicalAlgebra.ModelCategory SSet.{0}
#check ContinuousMap.IsWeakHomotopyEquivalence.homotopyEquiv
#check TauCeti.IsAspherical.isWeakHomotopyEquivalence_iff
#check TauCeti.cellularClassifyingSpaceHomotopyEquiv
#check TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology
#check TauCeti.universalGSpaceCellularChainComplexIso
#check TauCeti.universalGSpaceResolution
