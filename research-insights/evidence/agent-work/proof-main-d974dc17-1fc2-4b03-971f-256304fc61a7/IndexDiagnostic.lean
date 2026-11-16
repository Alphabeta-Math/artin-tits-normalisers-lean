import PreservedAcceptedEndpoint

-- Extract the interface used in the retained integration without changing
-- the accepted endpoint or adding/reordering any instances.
def writtenNBC (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] (n : Nat) :=
  {hs : List A // hs.length = n ∧
    hs.Pairwise (fun H K : A => H < K)}

def helperNBC (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] (n : Nat) :=
  {hs : List A // hs.length = n ∧
    hs.Pairwise (fun H K : A => @LT.lt A ord.toLT H K)}

-- This is the definitional conversion required by Integration.lean:23,33.
example (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    (A : Set (Submodule Complex V)) [ord : LinearOrder A] (n : Nat)
    (b : writtenNBC V A n) : helperNBC V A n := by
  exact b
