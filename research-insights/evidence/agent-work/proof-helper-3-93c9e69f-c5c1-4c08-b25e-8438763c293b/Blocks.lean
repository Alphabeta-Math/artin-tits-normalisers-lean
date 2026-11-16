import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

theorem pathsProof : (∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z w : ∀ i : ι, Z i),
  ∃ paths : Equiv (Path z w) (∀ i : ι, Path (z i) (w i)),
    (∀ (γ : Path z w) (t : unitInterval) (i : ι),
      paths γ i t = γ t i) ∧
    (∀ γ δ : Path z w,
      ∃ homotopies : Equiv (Path.Homotopy γ δ)
          (∀ i : ι, Path.Homotopy (paths γ i) (paths δ i)),
        ∀ (H : Path.Homotopy γ δ) (q : unitInterval × unitInterval) (i : ι),
          homotopies H i q = H q i)) := by
  -- Potential solution 01, steps 9 and 10: coordinate paths and their relative homotopies.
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
  exact hPaths

theorem homotopiesProof : (∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (A : Type) [TopologicalSpace A]
    (f g : ContinuousMap A (∀ i : ι, Z i)),
  ∃ homotopies : Equiv (ContinuousMap.Homotopy f g)
      (∀ i : ι, ContinuousMap.Homotopy
        (ContinuousMap.comp (ContinuousMap.eval i) f)
        (ContinuousMap.comp (ContinuousMap.eval i) g)),
    ∀ (H : ContinuousMap.Homotopy f g) (q : unitInterval × A) (i : ι),
      homotopies H i q = H q i) := by
  -- Potential solution 01, step 10: assemble homotopies coordinatewise.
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
  exact hHomotopies

#check pathsProof Empty
#check homotopiesProof Empty
#print axioms pathsProof
#print axioms homotopiesProof
