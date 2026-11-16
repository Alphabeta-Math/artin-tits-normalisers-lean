import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ExactWedge

noncomputable section

example (k : ℕ) : FreeGroup (Fin k) ≃*
    FundamentalGroup (ExactWedge.W k) (ExactWedge.w0 k) := ExactWedge.e k

example (k : ℕ) (i : Fin k) : ExactWedge.e k (FreeGroup.of i) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ExactWedge.sigma i)) :=
  ExactWedge.e_of i

example : ExactWedge.W 0 ≃ₜ Unit := ExactWedge.zeroHomeo

#print axioms ExactWedge.exactQuotientF2
#print axioms PresentationComplex.freeGroupEquiv
#print axioms FiniteGraphFreeGroup.graphCombinatorialToTopologicalEquiv
