import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000

theorem integratePullback : (X : Type) → [TopologicalSpace X] →
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) X;
let C := fun n : Nat => simplex n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (n : Nat) → C n →ₗ[Complex] C (n + 1) := fun n =>
  { toFun := fun c σ => Finset.sum Finset.univ
      (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * c (ContinuousMap.comp σ (face n i)))
    map_add' := by
      intro c b
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (σ.comp (face n i)) + b (σ.comp (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (σ.comp (face n i))))) = a * _
      simp only [Finset.mul_sum, mul_left_comm] };
let Z : (n : Nat) → Submodule Complex (C n) := fun n => LinearMap.ker (d n);
let boundaries : (n : Nat) → Submodule Complex (Z n) := fun n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z (k + 1)).subtype (LinearMap.range (d k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (p q : Nat) (c : C p) (b : C q) (σ : simplex (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
∀ (B : Type) [Ring B] [Algebra ℂ B]
  (cl : (n : ℕ) → Z n →ₗ[ℂ] B),
  (∀ n, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : ℕ) (c : Z p) (b : Z q),
    ∃ r : Z (p+q), r.val = cup p q c.val b.val ∧
      cl (p+q) r = cl p c * cl q b) →
  ∀ h : Homeomorph X X, ∃ T : AlgEquiv ℂ B B,
    (∀ (n : ℕ) (c : Z n), ∃ c' : Z n,
      (∀ σ : simplex n, c'.val σ =
        c.val (ContinuousMap.comp (⟨h, h.continuous⟩ : ContinuousMap X X) σ)) ∧
      T (cl n c) = cl n c') ∧
    (∀ n : ℕ, Submodule.map T.toLinearMap (LinearMap.range (cl n)) =
      LinearMap.range (cl n)) := by
  classical
  intro X _ Δ simplex C face d Z boundaries front back cup
  /- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  Alphabeta Research insight 01, numbered arguments 1 and 2,
  D-cohomology-basics. The report imports the singular cup construction.
  Expanding the general singular cup construction is a necessary departure
  from the report, which imports that construction. We reuse the proved
  quotientPullbackCoordinates local blocks verbatim below. -/
  have one_cycle : ∃ u : Z 0, ∀ σ : simplex 0, u.val σ = 1 := by
    refine ⟨⟨fun _ => 1, ?_⟩, fun _ => rfl⟩
    change (fun σ => ∑ i : Fin 2, (-1 : ℂ) ^ i.val * (1 : ℂ)) = 0
    funext σ
    simp [Fin.sum_univ_two]
  let pull (f : ContinuousMap X X) (n : ℕ) : C n →ₗ[ℂ] C n :=
    { toFun := fun c σ => c (f.comp σ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have pull_d (f : ContinuousMap X X) (n : ℕ) (c : C n) :
      d n (pull f n c) = pull f (n+1) (d n c) := by
    ext σ
    simp only [pull, d, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  let pullZ (f : ContinuousMap X X) (n : ℕ) : Z n →ₗ[ℂ] Z n :=
    { toFun := fun c => ⟨pull f n c, by
        rw [LinearMap.mem_ker, pull_d]
        rw [show d n c.val = 0 from c.property, map_zero]⟩
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
  have pull_boundary (f : ContinuousMap X X) (n : ℕ) :
      boundaries n ≤ Submodule.comap (pullZ f n) (boundaries n) := by
    intro c hc
    cases n with
    | zero =>
      change c = 0 at hc
      rw [hc]
      exact (boundaries 0).zero_mem
    | succ k =>
      change c.val ∈ LinearMap.range (d k) at hc
      obtain ⟨b, hb⟩ := hc
      change pull f (k+1) c.val ∈ LinearMap.range (d k)
      exact ⟨pull f k b, by rw [pull_d, hb]⟩
  have pull_cup (f : ContinuousMap X X) (p q : ℕ) (c : C p) (b : C q) :
      pull f (p+q) (cup p q c b) =
        cup p q (pull f p c) (pull f q b) := by
    rfl
  let H := fun n => (Z n) ⧸ boundaries n
  let pullH (f : ContinuousMap X X) (n : ℕ) : H n →ₗ[ℂ] H n :=
    (boundaries n).mapQ (boundaries n) (pullZ f n) (pull_boundary f n)
  have pullZ_id (n : ℕ) (c : Z n) :
      pullZ (ContinuousMap.id X) n c = c := by rfl
  have pullZ_comp (f g : ContinuousMap X X) (n : ℕ) (c : Z n) :
      pullZ f n (pullZ g n c) = pullZ (g.comp f) n c := by rfl
  have pullZ_inverse (h : Homeomorph X X) (n : ℕ) (c : Z n) :
      pullZ (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c) = c := by
    apply Subtype.ext
    funext σ
    change c.val ((⟨h, h.continuous⟩ : ContinuousMap X X).comp
      ((⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X).comp σ)) = c.val σ
    apply congrArg c.val
    apply ContinuousMap.ext
    intro t
    exact h.apply_symm_apply (σ t)
  have pullH_inverse (h : Homeomorph X X) (n : ℕ) (x : H n) :
      pullH (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullH (⟨h, h.continuous⟩ : ContinuousMap X X) n x) = x := by
    obtain ⟨c, rfl⟩ := (boundaries n).mkQ_surjective x
    change (boundaries n).mkQ
      (pullZ (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c)) = _
    rw [pullZ_inverse]
  let pullHEquiv (h : Homeomorph X X) (n : ℕ) : H n ≃ₗ[ℂ] H n :=
    { pullH (⟨h, h.continuous⟩ : ContinuousMap X X) n with
      invFun := pullH (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
      left_inv := pullH_inverse h n
      right_inv := pullH_inverse h.symm n }
  have pullHEquiv_class (h : Homeomorph X X) (n : ℕ) (c : Z n) :
      pullHEquiv h n ((boundaries n).mkQ c) =
        (boundaries n).mkQ (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c) := by
    rfl
  intro B _ _ cl hker hinternal hunit hcup
  let A := fun n => LinearMap.range (cl n)
  let rangeEquiv (n : ℕ) : H n ≃ₗ[ℂ] A n :=
    (Submodule.quotEquivOfEq (boundaries n) (LinearMap.ker (cl n)) (hker n).symm).trans
      (cl n).quotKerEquivRange
  have rangeEquiv_class (n : ℕ) (c : Z n) :
      (rangeEquiv n ((boundaries n).mkQ c) : B) = cl n c := by
    rfl
  let totalEquiv : (DirectSum ℕ H) ≃ₗ[ℂ] B :=
    (DirectSum.congrLinearEquiv rangeEquiv).trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hinternal)
  have total_class (n : ℕ) (c : Z n) :
      totalEquiv (DirectSum.of H n ((boundaries n).mkQ c)) = cl n c := by
    change DirectSum.coeLinearMap A
      (DirectSum.lmap (fun n => (rangeEquiv n).toLinearMap)
        (DirectSum.of H n ((boundaries n).mkQ c))) = _
    rw [DirectSum.lmap_of, DirectSum.coeLinearMap_of]
    exact rangeEquiv_class n c
  have induction_B (P : B → Prop) (hz : P 0)
      (hc : ∀ n c, P (cl n c))
      (ha : ∀ x y, P x → P y → P (x+y)) : ∀ x, P x := by
    intro x
    obtain ⟨v, rfl⟩ := totalEquiv.surjective x
    induction v using DirectSum.induction_on with
    | zero => simpa using hz
    | of n a =>
      obtain ⟨c, rfl⟩ := (boundaries n).mkQ_surjective a
      rw [total_class]
      exact hc n c
    | add a b h₁ h₂ =>
      rw [map_add]
      exact ha _ _ h₁ h₂
  let L (h : Homeomorph X X) : B ≃ₗ[ℂ] B :=
    (totalEquiv.symm.trans (DirectSum.congrLinearEquiv (pullHEquiv h))).trans totalEquiv
  have L_class (h : Homeomorph X X) (n : ℕ) (c : Z n) :
      L h (cl n c) = cl n (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c) := by
    rw [← total_class n c]
    change totalEquiv ((DirectSum.congrLinearEquiv (pullHEquiv h))
      (totalEquiv.symm (totalEquiv (DirectSum.of H n ((boundaries n).mkQ c))))) = _
    rw [totalEquiv.symm_apply_apply]
    change totalEquiv (DirectSum.lmap (fun n => (pullHEquiv h n).toLinearMap)
      (DirectSum.of H n ((boundaries n).mkQ c))) = _
    rw [DirectSum.lmap_of]
    change totalEquiv (DirectSum.of H n (pullHEquiv h n ((boundaries n).mkQ c))) = _
    rw [pullHEquiv_class]
    exact total_class n _
  have L_inverse (h : Homeomorph X X) (x : B) : L h (L h.symm x) = x := by
    apply induction_B (fun x => L h (L h.symm x) = x)
    · simp only [map_zero]
    · intro n c
      rw [L_class, L_class]
      simpa only [Homeomorph.symm_symm] using
        congrArg (cl n) (pullZ_inverse h.symm n c)
    · intro a b ha hb
      simp only [map_add, ha, hb]
  intro h
  have L_one : L h 1 = 1 := by
    obtain ⟨u, hu, hclu⟩ := hunit
    have pu : pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) 0 u = u := by
      apply Subtype.ext
      funext σ
      change u.val ((⟨h, h.continuous⟩ : ContinuousMap X X).comp σ) = u.val σ
      rw [hu, hu]
    rw [← hclu, L_class, pu]
  have L_mul_class (p q : ℕ) (c : Z p) (b : Z q) :
      L h (cl p c * cl q b) = L h (cl p c) * L h (cl q b) := by
    obtain ⟨r, hr, hcr⟩ := hcup p q c b
    obtain ⟨s, hs, hcs⟩ := hcup p q
      (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) p c)
      (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) q b)
    rw [← hcr, L_class, L_class, L_class, ← hcs]
    congr 1
    apply Subtype.ext
    change pull (⟨h, h.continuous⟩ : ContinuousMap X X) (p+q) r.val = s.val
    rw [hr, pull_cup, hs]
    rfl
  have L_mul : ∀ x y : B, L h (x*y) = L h x * L h y := by
    apply induction_B (fun x => ∀ y, L h (x*y) = L h x * L h y)
    · intro y
      simp only [zero_mul, map_zero]
    · intro p c
      apply induction_B (fun y => L h (cl p c * y) = L h (cl p c) * L h y)
      · simp only [mul_zero, map_zero]
      · exact fun q b => L_mul_class p q c b
      · intro a b ha hb
        simp only [mul_add, map_add, ha, hb]
    · intro a b ha hb y
      simp only [add_mul, map_add, ha y, hb y]
  -- Linearity and constant-one preservation give scalar compatibility.
  have L_scalar (a : ℂ) : L h (algebraMap ℂ B a) = algebraMap ℂ B a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, L_one]
  let T : AlgEquiv ℂ B B := AlgEquiv.ofLinearEquiv (L h) L_one L_mul
  refine ⟨T, ?_, ?_⟩
  · intro n c
    exact ⟨pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c,
      fun _ => rfl, L_class h n c⟩
  · intro n
    apply le_antisymm
    · rintro _ ⟨x, ⟨c, rfl⟩, rfl⟩
      exact ⟨pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c, (L_class h n c).symm⟩
    · rintro x ⟨c, rfl⟩
      refine ⟨L h.symm (cl n c), ?_, ?_⟩
      · rw [L_class h.symm]
        exact ⟨pullZ (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n c, rfl⟩
      · exact L_inverse h (cl n c)

#print axioms integratePullback

-- Conditional final assembly; the model is supplied by task 3.
-- The conclusion is the unchanged accepted endpoint. No model-existence proof is asserted.
theorem assembleOnSameModel : (X : Type) → [TopologicalSpace X] →
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) X;
let C := fun n : Nat => simplex n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (n : Nat) → C n →ₗ[Complex] C (n + 1) := fun n =>
  { toFun := fun c σ => Finset.sum Finset.univ
      (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * c (ContinuousMap.comp σ (face n i)))
    map_add' := by
      intro c b
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (σ.comp (face n i)) + b (σ.comp (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (σ.comp (face n i))))) = a * _
      simp only [Finset.mul_sum, mul_left_comm] };
let Z : (n : Nat) → Submodule Complex (C n) := fun n => LinearMap.ker (d n);
let boundaries : (n : Nat) → Submodule Complex (Z n) := fun n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z (k + 1)).subtype (LinearMap.range (d k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (p q : Nat) (c : C p) (b : C q) (σ : simplex (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
(∃ (B : Type) (_ : Ring B) (_ : Algebra Complex B)
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) ∧
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) ∧
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) ∧
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) ∧
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n)))) →
∃ (B : Type) (_ : Ring B) (_ : Algebra Complex B)
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) ∧
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) ∧
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) ∧
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) ∧
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) ∧
  ∀ h : Homeomorph X X, ∃ T : AlgEquiv Complex B B,
    (∀ (n : Nat) (c : Z n), ∃ c' : Z n,
      (∀ σ : simplex n,
        c'.val σ = c.val (ContinuousMap.comp (⟨h, Homeomorph.continuous h⟩ : ContinuousMap X X) σ)) ∧
      T (cl n c) = cl n c') ∧
    (∀ n : Nat,
      Submodule.map T.toLinearMap (LinearMap.range (cl n)) = LinearMap.range (cl n)) := by
  classical
  intro X _ Δ simplex C face d Z boundaries front back cup model
  obtain ⟨B, ringB, algB, cl, hker, hinternal, hunit, hcup, hgraded⟩ := model
  let : Ring B := ringB
  let : Algebra ℂ B := algB
  refine ⟨B, ringB, algB, cl, hker, hinternal, hunit, hcup, hgraded, ?_⟩
  exact integratePullback X B cl hker hinternal hunit hcup

#print axioms assembleOnSameModel
