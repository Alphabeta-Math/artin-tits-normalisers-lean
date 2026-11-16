import Composition

-- Check the exact conditional endpoint and the existing export bridge.
example (D : Planar.MissingDiskSpineComparison)
    (C : Planar.MissingSpineCollapse)
    (T : Planar.MissingRoundMeridianTransport) : Planar.AcceptedEndpoint :=
  Planar.export_comparison (Planar.comparison_of_inputs D C T)

#check Planar.comparison_of_inputs
#print axioms Planar.comparison_of_inputs
#print axioms Planar.export_comparison
