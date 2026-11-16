import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

theorem lastThreeChecked :
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i),
  ∃ e : MulEquiv (FundamentalGroup (∀ i : ι, Z i) z)
      (∀ i : ι, FundamentalGroup (Z i) (z i)),
    ∀ (a : FundamentalGroup (∀ i : ι, Z i) z) (i : ι),
      e a i = FundamentalGroup.map (ContinuousMap.eval i) z a) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i) (n : Nat),
  ∃ e : MulEquiv (HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z)
      (∀ i : ι, HomotopyGroup.Pi (n + 2) (Z i) (z i)),
    ∀ (a : HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z) (i : ι),
      e a i = HomotopyGroup.map (N := Fin (n + 2))
        (ContinuousMap.eval i) rfl a) ∧
(∀ (G X : Type) [Group G] [TopologicalSpace X] (x : X),
  TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔
    PathConnectedSpace X ∧
    (∀ n : Nat, Subsingleton (HomotopyGroup.Pi (n + 2) X x)) ∧
    Nonempty (MulEquiv (FundamentalGroup X x) G)) := by
  have hPi1 : (∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i),
    ∃ e : MulEquiv (FundamentalGroup (∀ i : ι, Z i) z)
        (∀ i : ι, FundamentalGroup (Z i) (z i)),
      ∀ (a : FundamentalGroup (∀ i : ι, Z i) z) (i : ι),
        e a i = FundamentalGroup.map (ContinuousMap.eval i) z a) := by
      -- Alphabeta Math, Potential solution 01, step 9 (product fundamental groups).
      -- Keep the imported multiplication convention and the actual coordinate maps.
      intro ι _ Z _ z
      refine ⟨FundamentalGroup.piMulEquiv (X := Z) z, ?_⟩
      intro a i
      rfl
  have hPiHigher : (∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i) (n : Nat),
    ∃ e : MulEquiv (HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z)
        (∀ i : ι, HomotopyGroup.Pi (n + 2) (Z i) (z i)),
      ∀ (a : HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z) (i : ι),
        e a i = HomotopyGroup.map (N := Fin (n + 2))
          (ContinuousMap.eval i) rfl a) := by
      -- Alphabeta Math, Potential solution 01, step 10 (product higher homotopy groups).
      intro ι _ Z _ z n
      refine ⟨HomotopyGroup.piMulEquiv (N := Fin (n + 2)) (Z := Z) z, ?_⟩
      intro a i
      rfl
  have hK : (∀ (G X : Type) [Group G] [TopologicalSpace X] (x : X),
    TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔
      PathConnectedSpace X ∧
      (∀ n : Nat, Subsingleton (HomotopyGroup.Pi (n + 2) X x)) ∧
      Nonempty (MulEquiv (FundamentalGroup X x) G)) := by
      -- Alphabeta Math, Potential solution 01, step 11 and dependency D-K.
      -- D-K additionally requires a CW homotopy model; that is a separate obligation,
      -- not a consequence asserted by this expansion of the TauCeti predicate.
      intro G X _ _ x
      unfold TauCeti.IsEilenbergMacLaneSpaceOne TauCeti.IsAspherical
      exact and_assoc
  exact ⟨hPi1, hPiHigher, hK⟩

#print axioms lastThreeChecked
