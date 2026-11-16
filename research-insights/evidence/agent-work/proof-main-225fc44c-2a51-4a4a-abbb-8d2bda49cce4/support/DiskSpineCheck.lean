import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import DiskSpine

-- Integration check only: no new assumptions and no endpoint changes.
example : Planar.MissingDiskSpineComparison := Planar.missingDiskSpineComparison
#print axioms Planar.missingDiskSpineComparison
#check Planar.missingDiskSpineComparison
