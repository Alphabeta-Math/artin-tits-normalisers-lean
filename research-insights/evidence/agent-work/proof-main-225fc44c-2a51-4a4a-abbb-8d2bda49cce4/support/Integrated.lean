import DiskSpine
import SpineCollapse
import RoundTransport
import Composition

/- Alphabeta steps 1.2, 1.3, 2.1, 3.1, 4.1, 5.1.
The checked inputs retain arbitrary finite families and arbitrary supplied bounds.
Departures: finite-slope polynomial straightening; explicit finite-graph collapse
instead of an unproved CW collapse; moving-basepoint cylinders for exact round
meridians. Each input is a proved internal theorem, not an extra hypothesis. -/
theorem finitePlanarRoundMeridianBouquetComparison : Planar.AcceptedEndpoint := by
  have D : Planar.MissingDiskSpineComparison := Planar.missingDiskSpineComparison
  have C : Planar.MissingSpineCollapse := Planar.missingSpineCollapse
  have T : Planar.MissingRoundMeridianTransport := Planar.roundMeridianTransport
  exact Planar.export_comparison (Planar.comparison_of_inputs D C T)

#print axioms finitePlanarRoundMeridianBouquetComparison
