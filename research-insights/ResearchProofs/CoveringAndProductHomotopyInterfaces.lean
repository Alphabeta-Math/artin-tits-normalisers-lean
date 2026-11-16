import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

theorem CoveringAndProductHomotopyInterfaces : ((∀ (E B Y : Type) [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] (p : E → B),
  IsCoveringMap p →
  ∀ (H : ContinuousMap (Y × unitInterval) B) (h₀ : ContinuousMap Y E),
    (∀ y : Y, p (h₀ y) = H (y, 0)) →
    ∃! L : ContinuousMap (Y × unitInterval) E,
      (∀ q : Y × unitInterval, p (L q) = H q) ∧
      (∀ y : Y, L (y, 0) = h₀ y)) ∧
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → PathConnectedSpace E →
  TauCeti.IsAspherical B (p e) → TauCeti.IsAspherical E e) ∧
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → Function.Surjective p →
  TauCeti.IsAspherical E e → TauCeti.IsAspherical B (p e)) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z w : ∀ i : ι, Z i),
  ∃ paths : Equiv (Path z w) (∀ i : ι, Path (z i) (w i)),
    (∀ (γ : Path z w) (t : unitInterval) (i : ι),
      paths γ i t = γ t i) ∧
    (∀ γ δ : Path z w,
      ∃ homotopies : Equiv (Path.Homotopy γ δ)
          (∀ i : ι, Path.Homotopy (paths γ i) (paths δ i)),
        ∀ (H : Path.Homotopy γ δ) (q : unitInterval × unitInterval) (i : ι),
          homotopies H i q = H q i)) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (A : Type) [TopologicalSpace A]
    (f g : ContinuousMap A (∀ i : ι, Z i)),
  ∃ homotopies : Equiv (ContinuousMap.Homotopy f g)
      (∀ i : ι, ContinuousMap.Homotopy
        (ContinuousMap.comp (ContinuousMap.eval i) f)
        (ContinuousMap.comp (ContinuousMap.eval i) g)),
    ∀ (H : ContinuousMap.Homotopy f g) (q : unitInterval × A) (i : ι),
      homotopies H i q = H q i) ∧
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
    Nonempty (MulEquiv (FundamentalGroup X x) G))) :=
(by
  classical
  -- Inspiration: Alphabeta Math, Potential solution 01, steps 5 and 9-11,
  -- Immediate dependencies D-homotopy-lifting, D-topology and D-K:
  -- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  -- Potential solution 01, step 5 and D-homotopy-lifting: apply the actual
  -- covering homotopy theorem. Mathlib puts time first, so swap coordinates.
  have hLift : ∀ (E B Y : Type) [TopologicalSpace E] [TopologicalSpace B]
      [TopologicalSpace Y] (p : E → B),
    IsCoveringMap p →
    ∀ (H : ContinuousMap (Y × unitInterval) B) (h₀ : ContinuousMap Y E),
      (∀ y : Y, p (h₀ y) = H (y, 0)) →
      ∃! L : ContinuousMap (Y × unitInterval) E,
        (∀ q : Y × unitInterval, p (L q) = H q) ∧
        (∀ y : Y, L (y, 0) = h₀ y) := by
    classical
    intro E B Y _ _ _ p hp H h₀ hzero
    -- Alphabeta Math, Potential solution 01, step 5; D-homotopy-lifting.
    -- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
    let swapIY : ContinuousMap (unitInterval × Y) (Y × unitInterval) :=
      ⟨Prod.swap, continuous_swap⟩
    let swapYI : ContinuousMap (Y × unitInterval) (unitInterval × Y) :=
      ⟨Prod.swap, continuous_swap⟩
    let H' : ContinuousMap (unitInterval × Y) B := H.comp swapIY
    have hzero' : ∀ y : Y, H' (0, y) = p (h₀ y) :=
      fun y => (hzero y).symm
    let L' := hp.liftHomotopy H' h₀ hzero'
    refine ⟨L'.comp swapYI, ⟨?_, ?_⟩, ?_⟩
    · intro q
      exact congr_fun (hp.liftHomotopy_lifts H' h₀ hzero') (q.2, q.1)
    · intro y
      exact hp.liftHomotopy_zero H' h₀ hzero' y
    · intro M hM
      have hM' : M.comp swapIY = L' := by
        apply (hp.eq_liftHomotopy_iff' hzero' (M.comp swapIY)).mpr
        constructor
        · funext q
          exact hM.1 (q.2, q.1)
        · intro y
          exact hM.2 y
      apply ContinuousMap.ext
      intro q
      exact congrArg (fun f : ContinuousMap (unitInterval × Y) E => f (q.2, q.1)) hM'
  -- Step 5 and step 10: the imported transfer theorem uses an actual covering
  -- and requires path connectedness upstairs, exactly as assumed here.
  have hUp : ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
      (p : E → B) (e : E), IsCoveringMap p → PathConnectedSpace E →
      TauCeti.IsAspherical B (p e) → TauCeti.IsAspherical E e := by
    intro E B _ _ p e hp hconn h
    let := hconn
    exact hp.isAspherical_totalSpace (e := e) rfl h
  -- Additional accepted downward clause beyond the upward use in step 10:
  -- the covering isomorphism on higher groups transfers vanishing downstairs;
  -- surjectivity supplies path connectedness of the base.
  have hDown : ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
      (p : E → B) (e : E), IsCoveringMap p → Function.Surjective p →
      TauCeti.IsAspherical E e → TauCeti.IsAspherical B (p e) := by
    intro E B _ _ p e hp hsurj h
    exact hp.isAspherical (e := e) hsurj rfl h
  -- Step 9: project paths and assemble them by the product topology. These
  -- pointwise constructions also apply to an empty indexing type.
  -- The inverse relative homotopy fixes both endpoints via its prop' field;
  -- function extensionality verifies both inverse equations pointwise.
  have hPaths : ∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i, TopologicalSpace (Z i)] (z w : ∀ i, Z i),
      ∃ paths : Equiv (Path z w) (∀ i, Path (z i) (w i)),
        (∀ γ t i, paths γ i t = γ t i) ∧
        (∀ γ δ, ∃ homotopies : Equiv (Path.Homotopy γ δ)
          (∀ i, Path.Homotopy (paths γ i) (paths δ i)),
          ∀ H q i, homotopies H i q = H q i) := by
    intro ι _ Z _ z w
    let paths : Equiv (Path z w) (∀ i, Path (z i) (w i)) :=
      { toFun := fun γ i => γ.map (continuous_apply i)
        invFun := Path.pi
        left_inv := fun γ => DFunLike.ext _ _ (fun t => rfl)
        right_inv := fun γ => funext (fun i => DFunLike.ext _ _ (fun t => rfl)) }
    refine ⟨paths, (fun _ _ _ => rfl), ?_⟩
    intro γ δ
    let homotopies : Equiv (Path.Homotopy γ δ)
        (∀ i, Path.Homotopy (paths γ i) (paths δ i)) :=
      { toFun := fun H i => H.map (ContinuousMap.eval i)
        invFun := fun H =>
          { toFun := fun q i => H i q
            continuous_toFun := continuous_pi (fun i => (H i).continuous)
            map_zero_left := fun t => funext (fun i => (H i).map_zero_left t)
            map_one_left := fun t => funext (fun i => (H i).map_one_left t)
            prop' := fun t s hs => funext (fun i => (H i).prop t s hs) }
        left_inv := fun H => DFunLike.ext _ _ (fun q => rfl)
        right_inv := fun H => funext (fun i => DFunLike.ext _ _ (fun q => rfl)) }
    exact ⟨homotopies, fun _ _ _ => rfl⟩
  -- Step 10: homotopies into a product are precisely their coordinates.
  -- The coordinate construction works for any domain A, so the sphere-map
  -- case motivating step 10 follows from this more general local construction.
  have hHomotopies : ∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i, TopologicalSpace (Z i)] (A : Type) [TopologicalSpace A]
      (f g : ContinuousMap A (∀ i, Z i)),
      ∃ homotopies : Equiv (ContinuousMap.Homotopy f g)
        (∀ i, ContinuousMap.Homotopy
          (ContinuousMap.comp (ContinuousMap.eval i) f)
          (ContinuousMap.comp (ContinuousMap.eval i) g)),
        ∀ H q i, homotopies H i q = H q i := by
    intro ι _ Z _ A _ f g
    let homotopies : Equiv (ContinuousMap.Homotopy f g)
        (∀ i, ContinuousMap.Homotopy
          (ContinuousMap.comp (ContinuousMap.eval i) f)
          (ContinuousMap.comp (ContinuousMap.eval i) g)) :=
      { toFun := fun H i =>
          { toFun := fun q => H q i
            continuous_toFun := (continuous_apply i).comp H.continuous
            map_zero_left := fun a => congrFun (H.map_zero_left a) i
            map_one_left := fun a => congrFun (H.map_one_left a) i }
        invFun := fun H =>
          { toFun := fun q i => H i q
            continuous_toFun := continuous_pi (fun i => (H i).continuous)
            map_zero_left := fun a => funext (fun i => (H i).map_zero_left a)
            map_one_left := fun a => funext (fun i => (H i).map_one_left a) }
        left_inv := fun H => DFunLike.ext _ _ (fun q => rfl)
        right_inv := fun H => funext (fun i => DFunLike.ext _ _ (fun q => rfl)) }
    exact ⟨homotopies, fun _ _ _ => rfl⟩
  -- Step 9: reuse the proved multiplicative product equivalence. Its forward
  -- map is definitionally the family of actual projection-induced maps.
  have hPi1 : ∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i),
      ∃ e : MulEquiv (FundamentalGroup (∀ i, Z i) z)
        (∀ i, FundamentalGroup (Z i) (z i)),
        ∀ a i, e a i = FundamentalGroup.map (ContinuousMap.eval i) z a := by
    intro ι _ Z _ z
    exact ⟨FundamentalGroup.piMulEquiv (X := Z) z, fun _ _ => rfl⟩
  -- Step 10: Fin (n+2) is nonempty, so the imported higher product
  -- equivalence respects multiplication in every required degree.
  have hPiHigher : ∀ (ι : Type) [Finite ι] (Z : ι → Type)
      [∀ i, TopologicalSpace (Z i)] (z : ∀ i, Z i) (n : Nat),
      ∃ e : MulEquiv (HomotopyGroup.Pi (n + 2) (∀ i, Z i) z)
        (∀ i, HomotopyGroup.Pi (n + 2) (Z i) (z i)),
        ∀ a i, e a i = HomotopyGroup.map (N := Fin (n + 2))
          (ContinuousMap.eval i) rfl a := by
    intro ι _ Z _ z n
    exact ⟨HomotopyGroup.piMulEquiv (N := Fin (n + 2)) (Z := Z) z, fun _ _ => rfl⟩
  -- D-K and step 11: this last clause expands only the inherited TauCeti
  -- predicate. The report's additional CW-model obligation remains separate.
  have hK : ∀ (G X : Type) [Group G] [TopologicalSpace X] (x : X),
      TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔
        PathConnectedSpace X ∧
        (∀ n : Nat, Subsingleton (HomotopyGroup.Pi (n + 2) X x)) ∧
        Nonempty (MulEquiv (FundamentalGroup X x) G) := by
    intro G X _ _ x
    change ((PathConnectedSpace X ∧
      (∀ n : Nat, Subsingleton (HomotopyGroup.Pi (n + 2) X x))) ∧
      Nonempty (MulEquiv (FundamentalGroup X x) G)) ↔ _
    exact and_assoc
  exact ⟨hLift, hUp, hDown, hPaths, hHomotopies, hPi1, hPiHigher, hK⟩)
