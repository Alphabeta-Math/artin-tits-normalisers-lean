import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000

/- Source: https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions,
   Proof steps 1.1, 1.2, 1.3, 2.1, 3.1, 3.2 and 4.1, supplying the
   stated clauses (1)-(2). Step 3.3 (diagram domination) and step 5.1
   (exclusions) are outside this accepted endpoint. No literature defect
   is invoked for clauses (1)-(2). The unresolved affine Artin normaliser
   assertion is not used. The proof below preserves the accepted endpoint
   verbatim; its extra binder explicitly records the only remaining input. -/

-- Conditional assembly only: the positive-definite finiteness criterion is an
-- explicit argument, never an axiom or a claimed proved supplier.
theorem assemble
    (finiteCriterion : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (T : Set S),
      (∀ v : S →₀ ℝ, v ≠ 0 → (∀ s, s ∉ T → v s = 0) →
        0 < M.geometricForm v v) →
      Finite (ArtinNormalisers.Artin.coxeterParabolic M T)) :
((S : Type) → [Finite S] → (M : CoxeterMatrix S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
let R : Submodule Real V := LinearMap.ker B;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ s t : S, s ≠ t → B (Finsupp.single s 1) (Finsupp.single t 1) ≤ 0) →
(∀ v : V, 0 ≤ B v v) →
R ≠ ⊥ →
(∀ x : V, x ∈ R → x ≠ 0 → ∀ s : S, x s ≠ 0) ∧
(∃ δ : V,
  (∀ s : S, 0 < δ s) ∧
  δ ∈ R ∧
  R = Submodule.span Real ({δ} : Set V) ∧
  Module.finrank Real R = 1 ∧
  (∀ x : V,
    (x ∈ R ∧ ∀ s : S, 0 < x s) ↔
    ∃ a : Real, 0 < a ∧ x = a • δ)) ∧
(∀ T : Set S, T ⊂ (Set.univ : Set S) →
  (∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) ∧
  Finite (ArtinNormalisers.Artin.coxeterParabolic M T))) := by
  intro S _ M
  dsimp only
  intro hconn hoff hpsd hrad
  classical
  let : Fintype S := Fintype.ofFinite S
  let B := M.geometricForm
  let R := LinearMap.ker B
  have hsymm : LinearMap.IsSymm B := ⟨M.geometricForm_comm⟩
  -- Alphabeta positive-radical lemma, step 1.2: use the proved
  -- Cauchy-Schwarz equality criterion instead of the report's quadratic cases.
  have hnull (v : S →₀ ℝ) : B v v = 0 ↔ v ∈ R :=
    B.apply_apply_same_eq_zero_iff hpsd hsymm
  have hdecomp (v : S →₀ ℝ) : (∑ s, v s • Finsupp.single s (1 : ℝ)) = v := by
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
      (Finsupp.sum_fintype v Finsupp.single (by simp)).symm.trans (Finsupp.sum_single v)
  have hexpand (u v : S →₀ ℝ) :
      B u v = ∑ s, ∑ t, (u s * v t) * B (Finsupp.single s 1) (Finsupp.single t 1) := by
    conv_lhs => rw [← hdecomp u, ← hdecomp v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  let absv : (S →₀ ℝ) → (S →₀ ℝ) := fun v =>
    Finsupp.equivFunOnFinite.symm (fun s => |v s|)
  have habsv (v : S →₀ ℝ) (s : S) : absv v s = |v s| := by
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun s => |v s|)) s
  -- Step 1.1: sum over ordered pairs. Diagonal terms agree, and all
  -- off-diagonal terms obey the report's absolute-value inequality.
  have habs_le (v : S →₀ ℝ) : B (absv v) (absv v) ≤ B v v := by
    rw [hexpand, hexpand]
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro t _
    rw [habsv, habsv]
    by_cases hst : s = t
    · subst t
      simp
    · exact mul_le_mul_of_nonpos_right
        (by simpa only [abs_mul] using le_abs_self (v s * v t)) (hoff s t hst)
  have habs_rad (v : S →₀ ℝ) (hv : v ∈ R) : absv v ∈ R := by
    apply (hnull _).mp
    exact le_antisymm ((habs_le v).trans_eq ((hnull v).mpr hv)) (hpsd _)
  have hedge (i j : S) (hij : i ≠ j ∧ M i j ≠ 2) :
      B (Finsupp.single i 1) (Finsupp.single j 1) < 0 := by
    change M.geometricForm _ _ < 0
    rw [M.geometricForm_single_single]
    simp only [one_mul]
    apply neg_neg_of_pos
    by_cases hz : M i j = 0
    · simp [hz]
    · apply TauCeti.cos_pi_div_pos
      have hne := M.off_diagonal i j hij.1
      have hn : 2 < M i j := by omega
      exact_mod_cast hn
  -- Step 1.3: a zero coordinate of a nonnegative radical vector propagates
  -- over every diagram edge; finite connected paths then force the vector zero.
  have hprop (y : S →₀ ℝ) (hy : y ∈ R) (hyn : ∀ s, 0 ≤ y s)
      (i : S) (hi : y i = 0) : y = 0 := by
    have hstep (a b : S) (hab : a ≠ b ∧ M a b ≠ 2) (ha : y a = 0) : y b = 0 := by
      have hz : ∑ t, y t * B (Finsupp.single a 1) (Finsupp.single t 1) = 0 := by
        have he : B (Finsupp.single a 1) y = 0 := by
          rw [M.geometricForm_comm]
          exact congrArg (fun f : (S →₀ ℝ) →ₗ[ℝ] ℝ => f (Finsupp.single a 1))
            ((LinearMap.mem_ker).mp hy)
        rw [← hdecomp y] at he
        simpa only [map_sum, map_smul, smul_eq_mul] using he
      have hnonpos (t : S) (_ : t ∈ Finset.univ) :
          y t * B (Finsupp.single a 1) (Finsupp.single t 1) ≤ 0 := by
        by_cases hat : a = t
        · subst t; simp [ha]
        · exact mul_nonpos_of_nonneg_of_nonpos (hyn t) (hoff a t hat)
      have hb := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hz b (Finset.mem_univ b)
      exact (mul_eq_zero.mp hb).resolve_right (ne_of_lt (hedge a b hab))
    have hall (s : S) : y s = 0 := by
      have path := hconn.2 i s
      induction path with
      | refl => exact hi
      | tail p h ih => exact hstep _ _ h ih
    ext s
    exact hall s
  -- Step 2.1: absolute values preserve radical membership, so any zero
  -- coordinate would make the absolute-value vector, and hence x, vanish.
  have hsupport (x : S →₀ ℝ) (hx : x ∈ R) (hx0 : x ≠ 0) (s : S) : x s ≠ 0 := by
    intro hxs
    have ha0 := hprop (absv x) (habs_rad x hx)
      (fun t => by rw [habsv]; exact abs_nonneg _) s (by rw [habsv, hxs, abs_zero])
    apply hx0
    ext t
    have ht := congrArg (fun z : S →₀ ℝ => z t) ha0
    simpa only [habsv, Finsupp.zero_apply, abs_eq_zero] using ht
  obtain ⟨x, hx, hx0⟩ := Submodule.ne_bot_iff R |>.mp hrad
  let δ := absv x
  have hδR : δ ∈ R := habs_rad x hx
  have hδpos (s : S) : 0 < δ s := by
    rw [habsv]
    exact abs_pos.mpr (hsupport x hx hx0 s)
  let s₀ : S := hconn.1.some
  have hδ0 : δ ≠ 0 := by
    intro he
    have := hδpos s₀
    simp [he] at this
  -- Step 3.1, shorter justification: subtract the scalar multiple matching
  -- one fixed coordinate. Full support forces that difference to be zero.
  -- This avoids both the minimum-ratio and epsilon perturbation constructions.
  have hline (z : S →₀ ℝ) (hz : z ∈ R) : z = (z s₀ / δ s₀) • δ := by
    have hw : z - (z s₀ / δ s₀) • δ ∈ R := R.sub_mem hz (R.smul_mem _ hδR)
    have hwcoord : (z - (z s₀ / δ s₀) • δ) s₀ = 0 := by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ (ne_of_gt (hδpos s₀)), sub_self]
    exact sub_eq_zero.mp (by
      by_contra hn
      exact hsupport _ hw hn s₀ hwcoord)
  have hspan : R = Submodule.span ℝ ({δ} : Set (S →₀ ℝ)) := by
    apply le_antisymm
    · intro z hz
      exact Submodule.mem_span_singleton.mpr ⟨z s₀ / δ s₀, (hline z hz).symm⟩
    · apply Submodule.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact hδR
  refine ⟨hsupport, ⟨δ, hδpos, hδR, hspan, ?_, ?_⟩, ?_⟩
  · change Module.finrank ℝ R = 1
    rw [hspan]
    exact finrank_span_singleton hδ0
  · intro z
    constructor
    · rintro ⟨hz, hzpos⟩
      exact ⟨z s₀ / δ s₀, div_pos (hzpos s₀) (hδpos s₀), hline z hz⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨R.smul_mem a hδR, fun s => by
        simpa only [Finsupp.smul_apply, smul_eq_mul] using mul_pos ha (hδpos s)⟩
  · intro T hT
    -- Step 3.2: a nonzero zero-extended vector has a zero coordinate
    -- outside T, and hence cannot lie in the radical.
    have hpos : ∀ v : S →₀ ℝ, v ≠ 0 → (∀ s, s ∉ T → v s = 0) → 0 < B v v := by
      intro v hv hsupp
      apply lt_of_le_of_ne (hpsd v)
      intro he
      have hvR := (hnull v).mp he.symm
      obtain ⟨s, _, hs⟩ := Set.exists_of_ssubset hT
      exact hsupport v hvR hv s (hsupp s hs)
    -- Step 4.1: the genuinely separate positive-definite finite-type input
    -- is supplied as an explicit argument to this conditional assembly.
    exact ⟨hpos, finiteCriterion S M T hpos⟩
