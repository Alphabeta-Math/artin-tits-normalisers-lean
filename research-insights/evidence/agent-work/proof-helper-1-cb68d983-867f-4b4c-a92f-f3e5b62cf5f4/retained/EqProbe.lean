import FlagTorusGeometry
example (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
  [FiniteDimensional Complex V] (A : Set (Submodule Complex V))
  [Finite A] [LinearOrder A] (n : Nat) :
  {hs : List A // List.length hs = n ∧
    List.Pairwise (fun H K : A => H < K) hs ∧
    ∀ (c : Finset A) (hc : Finset.Nonempty c),
      (Module.finrank Complex
        (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < Finset.card c ∧
      ∀ t : Finset A, t ⊂ c → ¬(Module.finrank Complex
        (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ t => H.val)))) < Finset.card t)) →
      ¬ (Finset.erase c (Finset.min' c hc) ⊆ List.toFinset hs)} = NBCSupport.NBC A n := by
  congr 1
  funext hs
  apply propext
  dsimp [NBCSupport.NBC, NBCSupport.circuit, NBCSupport.dependentSet]
  congr 3
  all_goals trace_state
