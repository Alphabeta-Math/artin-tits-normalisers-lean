import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem PositiveDefiniteCoxeterParabolicFinite : (S : Type) → [Finite S] → (M : CoxeterMatrix S) → (T : Set S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
(∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) →
Finite (ArtinNormalisers.Artin.coxeterParabolic M T) :=
by
  classical
  /- Source: https://alphabetamath.cc/item/thm-cg-finite-type-positive-definite-criterion, Proof 1.1, 1.2, 2.1--3.1 and 4.1; parabolic application: https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions, F9--F10 and Proof 4.1. The positive-definite direction alone is used. The local orbit-packing argument below replaces compactness of the full orthogonal group with compactness of a ball. It works in dimension zero without a separate case. No literature defect is invoked. -/
  have criterion : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
      (∀ v : S →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v) → Finite M.Group := by
    intro S _ M hpos
    classical
    letI : Fintype S := Fintype.ofFinite S
    let V := S →₀ ℝ
    let B := M.geometricForm
    -- Alphabeta Proof 1.1: positive definiteness supplies an inner product.
    -- We work in the primal space and pack an orbit in a compact ball instead
    -- of constructing the compact orthogonal group from Proof 2.1--3.1.
    let core : InnerProductSpace.Core ℝ V := {
      inner := fun u v => B u v
      conj_inner_symm := fun u v => by simpa [B] using M.geometricForm_comm v u
      re_inner_nonneg := fun v => by
        change 0 ≤ B v v
        by_cases hv : v = 0
        · simp [hv]
        · exact (hpos v hv).le
      add_left := fun u v w => by simp
      smul_left := fun u v r => by simp
      definite := fun v hv => by
        by_contra hn
        exact (ne_of_gt (hpos v hn)) hv }
    letI : InnerProductSpace.Core ℝ V := core
    letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
    letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (𝕜 := ℝ) (inferInstance)
    have innerB (u v : V) : inner ℝ u v = B u v := rfl
    have b_inj : Function.Injective B := by
      apply (LinearMap.ker_eq_bot).mp
      apply le_antisymm
      · intro v hv
        change v = 0
        by_contra hn
        have hz : B v v = 0 := congrArg (fun f : Module.Dual ℝ V => f v) hv
        exact (ne_of_gt (hpos v hn)) hz
      · exact bot_le
    have b_surj : Function.Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V))).mp b_inj
    let f := ArtinNormalisers.Landmark1.canonicalDominant (∅ : Set S)
    obtain ⟨x, hx⟩ := b_surj f
    let A := M.toCoxeterSystem.geometricRepresentation
    have norm_A (g : M.Group) (v : V) : ‖A g v‖ = ‖v‖ := by
      rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, innerB, innerB]
      exact congrArg Real.sqrt (M.toCoxeterSystem.geometricForm_geometricRepresentation g v v)
    have root_norm (i : S) : ‖(ArtinNormalisers.Theorem18.simpleRoot i : V)‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, innerB]
      change Real.sqrt (M.geometricForm (Finsupp.single i 1) (Finsupp.single i 1)) = 1
      rw [M.geometricForm_single_self]
      norm_num
    -- Proof 1.2: a nonidentity element has a left descent, so an orbit point
    -- lies on the nonpositive side of a simple wall, whereas f has value one.
    -- Cauchy--Schwarz (F11) strengthens isolation to a distance bound of one.
    have away (g : M.Group) (hg : g ≠ 1) : 1 ≤ ‖x - A g x‖ := by
      obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hg
      have hn : A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i) < 0 :=
        (M.toCoxeterSystem.geometricRepresentation_single_neg_iff g⁻¹ i).mpr
          (M.toCoxeterSystem.isRightDescent_inv_iff.mpr hi)
      have he : B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) = f (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) := by
        have hinv : A g (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) = ArtinNormalisers.Theorem18.simpleRoot i := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        calc
          B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) = B (A g x) (A g (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i))) :=
            congrArg (fun v => B (A g x) v) hinv.symm
          _ = B x (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) :=
            M.toCoxeterSystem.geometricForm_geometricRepresentation _ _ _
          _ = f (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) :=
            congrArg (fun q : Module.Dual ℝ V => q (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i))) hx
      have hle : B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) ≤ 0 := by
        rw [he]
        exact ArtinNormalisers.Landmark1.evaluation_nonpos_of_nonpos (ArtinNormalisers.Landmark1.canonicalDominant_isDominant _) hn.le
      have hone : B x (ArtinNormalisers.Theorem18.simpleRoot i) = 1 := by
        rw [show B x = f from hx]
        simp [f]
      have hc := real_inner_le_norm (x - A g x) (ArtinNormalisers.Theorem18.simpleRoot i)
      rw [innerB, map_sub, LinearMap.sub_apply, root_norm, mul_one] at hc
      linarith
    have sep (g h : M.Group) (hne : g ≠ h) : 1 ≤ dist (A g x) (A h x) := by
      have hn : g⁻¹ * h ≠ 1 := by
        intro he
        apply hne
        have hp := congrArg (fun u : M.Group => g * u) he
        simpa only [mul_inv_cancel_left, mul_one] using hp.symm
      have hd := away (g⁻¹ * h) hn
      have heq : A g (x - A (g⁻¹ * h) x) = A g x - A h x := by
        rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      rw [dist_eq_norm]
      rw [← heq, norm_A]
      exact hd
    -- Proof 4.1: the compact ball has a finite cover by radius-1/3 balls;
    -- separation makes the chosen cover index an injection on the group.
    have hc : IsCompact (Metric.closedBall (0 : V) ‖x‖) := isCompact_closedBall _ _
    obtain ⟨t, _, ht, hcover⟩ := hc.finite_cover_balls (by norm_num : 0 < (1 / 3 : ℝ))
    have covered (g : M.Group) : ∃ y : t, dist (A g x) y.val < (1 / 3 : ℝ) := by
      have hm : A g x ∈ Metric.closedBall (0 : V) ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, norm_A] using le_refl ‖x‖
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop, Subtype.exists] using hcover hm
    let c : M.Group → t := fun g => (covered g).choose
    have c_bound (g : M.Group) : dist (A g x) (c g).val < (1 / 3 : ℝ) := (covered g).choose_spec
    have c_inj : Function.Injective c := by
      intro g h heq
      by_contra hne
      have hs := sep g h hne
      have hg := c_bound g
      have hh := c_bound h
      rw [← heq] at hh
      have hd := dist_triangle (A g x) (c g).val (A h x)
      rw [dist_comm (c g).val (A h x)] at hd
      linarith
    letI : Finite t := ht.to_subtype
    exact Finite.of_injective c c_inj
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


#print axioms PositiveDefiniteCoxeterParabolicFinite
