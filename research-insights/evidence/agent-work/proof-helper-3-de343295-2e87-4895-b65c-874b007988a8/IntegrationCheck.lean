import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import CayleyWedge

example (w : PuncturedDiskCayley.W 0) (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (HomotopyGroup.Pi j (PuncturedDiskCayley.W 0) w) :=
  PuncturedDiskCayley.zero_higher w j

example (k : ℕ)
    (hc : PuncturedDiskCayley.CoveringObligation k)
    (hH : PuncturedDiskCayley.ContractionObligation k)
    (w : PuncturedDiskCayley.W k) (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (HomotopyGroup.Pi j (PuncturedDiskCayley.W k) w) :=
  PuncturedDiskCayley.higher_from_geometric_inputs k hc hH w j hj
