import PreservedAcceptedEndpoint

-- Successful elaboration check only; no target theorem is asserted.
def writtenLT (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] : A → A → Prop :=
  fun H K : A => H < K

example (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] :
    writtenLT V A = (fun H K : A => H.val < K.val) := by
  rfl
