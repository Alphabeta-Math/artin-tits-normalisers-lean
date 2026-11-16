import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import TopologicalReduction

set_option autoImplicit false

#print axioms WhiteheadReduction.sigmaCompact_of_preconnected_cover
#print axioms WhiteheadReduction.sigmaCompact_of_preconnected_paracompact
#print axioms WhiteheadReduction.exists_relativelyCompact_chart_refinement
#print axioms WhiteheadReduction.sigmaCompact_of_preconnected_charted
#print axioms WhiteheadReduction.disjoint_sigmaCompact_open_cover
#print axioms WhiteheadReduction.charted_disjoint_secondCountable_open_cover
#print axioms WhiteheadReduction.smooth_euclidean_disjoint_secondCountable_open_cover

#print WhiteheadReduction.smooth_euclidean_disjoint_secondCountable_open_cover

-- The actual canonical open-submanifold instance names used by Lean.
set_option pp.universes false in
#synth ChartedSpace (Fin 0 → Real) (⊤ : TopologicalSpace.Opens (Fin 0 → Real))
set_option pp.universes false in
#synth IsManifold (modelWithCornersSelf Real (Fin 0 → Real))
  ((⊤ : ENat) : WithTop ENat) (⊤ : TopologicalSpace.Opens (Fin 0 → Real))
