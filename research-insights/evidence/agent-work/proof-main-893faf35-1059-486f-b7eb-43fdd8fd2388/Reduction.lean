import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

-- This is a conditional assembly only. The explicit global criterion is still
-- an obligation, and is not asserted as a theorem or an axiom.
theorem parabolic_of_global_criterion
    (criterion : ∀ (I : Type) [Finite I] (N : CoxeterMatrix I),
      (∀ v : I →₀ ℝ, v ≠ 0 → 0 < N.geometricForm v v) → Finite N.Group) :
    (S : Type) → [Finite S] → (M : CoxeterMatrix S) → (T : Set S) →
    let V := Finsupp S Real
    let B := CoxeterMatrix.geometricForm M
    (∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) →
    Finite (ArtinNormalisers.Artin.coxeterParabolic M T) := by
  intro S _ M T
  dsimp only
  intro hpos
  classical
  -- The parabolic application of Proof 4.1 applies the finite-type criterion
  -- to the restricted matrix. We only need a surjective presentation map;
  -- an injective parabolic presentation theorem would be unnecessary here.
  let N : CoxeterMatrix T := {
    M := fun i j => M i.val j.val
    isSymm := M.isSymm.submatrix Subtype.val
    diagonal := fun i => M.diagonal i.val
    off_diagonal := fun i j hij => M.off_diagonal i.val j.val
      (fun h => hij (Subtype.ext h)) }
  have restricted_positive : ∀ v : T →₀ ℝ, v ≠ 0 → 0 < N.geometricForm v v := by
    intro v hv
    have emb : v.mapDomain (Subtype.val : T → S) ≠ 0 := by
      intro hz
      apply hv
      apply Finsupp.mapDomain_injective Subtype.val_injective
      simpa using hz
    have supported : ∀ s : S, s ∉ T → v.mapDomain (Subtype.val : T → S) s = 0 := by
      intro s hs
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, rfl⟩
      exact hs i.property
    have form := CoxeterMatrix.geometricForm_mapDomain_mapDomain
      (M := N) (M' := M) (f := (Subtype.val : T → S)) (fun _ _ => rfl) v v
    rw [← form]
    exact hpos _ emb supported
  have finite_restricted : Finite N.Group := criterion T N restricted_positive
  letI : Finite N.Group := finite_restricted
  let P := ArtinNormalisers.Artin.coxeterParabolic M T
  let f : T → P := fun i => ⟨M.simple i.val,
    Subgroup.subset_closure ⟨i.val, i.property, rfl⟩⟩
  have relations : N.IsLiftable f := by
    intro i j
    apply Subtype.ext
    change (M.simple i.val * M.simple j.val) ^ M i.val j.val = 1
    exact M.toCoxeterSystem.simple_mul_simple_pow i.val j.val
  let q : N.Group →* P := N.toCoxeterSystem.lift ⟨f, relations⟩
  have q_simple (i : T) : q (N.simple i) = f i := by
    exact N.toCoxeterSystem.lift_apply_simple relations i
  have onto : Function.Surjective q := by
    intro p
    have hp : (p : M.Group) ∈ M.toCoxeterSystem.parabolic T := p.property
    obtain ⟨w, hw, he⟩ := M.toCoxeterSystem.exists_wordProd_eq_of_mem_parabolic hp
    have word_lift : ∀ (w : List S) (hw : ∀ i ∈ w, i ∈ T),
        ∃ u : N.Group, (q u : M.Group) = M.toCoxeterSystem.wordProd w := by
      intro w
      induction w with
      | nil =>
        intro _
        exact ⟨1, by simp⟩
      | cons i w ih =>
        intro hw
        obtain ⟨u, hu⟩ := ih (fun j hj => hw j (by simp [hj]))
        refine ⟨N.simple ⟨i, hw i (by simp)⟩ * u, ?_⟩
        rw [map_mul, CoxeterSystem.wordProd_cons]
        change (q (N.simple ⟨i, hw i (by simp)⟩) : M.Group) * (q u : M.Group) = _
        rw [q_simple, hu]
        rfl
    obtain ⟨u, hu⟩ := word_lift w hw
    exact ⟨u, Subtype.ext (hu.trans he)⟩
  -- Proof 4.1 concludes finiteness of the restricted presented group; its
  -- surjective image is exactly the accepted generated parabolic, even for
  -- T = ∅ and T = univ. No ambient finiteness is used.
  exact Finite.of_surjective q onto

#print axioms parabolic_of_global_criterion
