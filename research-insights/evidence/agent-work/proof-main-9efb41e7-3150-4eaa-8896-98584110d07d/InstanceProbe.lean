import Port
open CategoryTheory Limits
#check SSet.Subcomplex.instIsIsoToRange
#print SSet.Subcomplex.instIsIsoToRange
#check Subfunctor.toRange
set_option trace.Meta.synthInstance true in
example {X : TopCat.{0}} (V : Set X)
    (f : TopCat.of V ⟶ X) (hf : Mono (TopCat.toSSet.map f)) :
    IsIso (SSet.Subcomplex.toRange (TopCat.toSSet.map f)) := by
  letI := hf
  infer_instance
