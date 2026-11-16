import AcceptedEndpoint
import NBCSupport

-- Extract only the written comparison used by the unchanged endpoint.
def acceptedWrittenLT (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] : A → A → Prop :=
  fun H K : A => H < K

-- The failed definitional conversion is the concrete integration blocker.
example (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] :
    acceptedWrittenLT V A = (fun H K : A => @LT.lt A ord.toLT H K) := by
  rfl

set_option pp.explicit true in
#print acceptedWrittenLT
