import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000

theorem singularCupHomogeneousAssembly : (X : Type) → [TopologicalSpace X] →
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
(∀ (p q r : ℕ) (a : C p) (b : C q) (c : C r),
  cast (congrArg C (Nat.add_assoc p q r)) (cup (p+q) r (cup p q a b) c) =
    cup p (q+r) a (cup q r b c)) ∧
(∀ (n : ℕ) (c : C n),
  cast (congrArg C (Nat.zero_add n)) (cup 0 n (fun _ => 1) c) = c) ∧
(∀ (n : ℕ) (c : C n),
  cast (congrArg C (Nat.add_zero n)) (cup n 0 c (fun _ => 1)) = c) ∧
∀ (cycles : ∀ (p q : ℕ) (a : Z p) (b : Z q),
    cup p q a.val b.val ∈ Z (p+q)),
let cupZ := fun (p q : ℕ) (a : Z p) (b : Z q) =>
  (⟨cup p q a.val b.val, cycles p q a b⟩ : Z (p+q));
(∀ (p q : ℕ) (a : Z p) (b : Z q),
  a ∈ boundaries p → cupZ p q a b ∈ boundaries (p+q)) →
(∀ (p q : ℕ) (a : Z p) (b : Z q),
  b ∈ boundaries q → cupZ p q a b ∈ boundaries (p+q)) →
let H := fun n => (Z n) ⧸ boundaries n;
∃ (m : (p q : ℕ) → H p →ₗ[ℂ] H q →ₗ[ℂ] H (p+q))
  (u : Z 0) (one : H 0),
  (∀ σ : simplex 0, u.val σ = 1) ∧
  one = (boundaries 0).mkQ u ∧
  (∀ (p q : ℕ) (a : Z p) (b : Z q),
    m p q ((boundaries p).mkQ a) ((boundaries q).mkQ b) =
      (boundaries (p+q)).mkQ (cupZ p q a b)) ∧
  (∀ (p q r : ℕ) (a : H p) (b : H q) (c : H r),
    cast (congrArg H (Nat.add_assoc p q r)) (m (p+q) r (m p q a b) c) =
      m p (q+r) a (m q r b c)) ∧
  (∀ (n : ℕ) (a : H n), cast (congrArg H (Nat.zero_add n)) (m 0 n one a) = a) ∧
  (∀ (n : ℕ) (a : H n), cast (congrArg H (Nat.add_zero n)) (m n 0 a one) = a) ∧
  (∀ (p q : ℕ) (z : ℂ) (a : H p) (b : H q),
    m p q (z • a) b = z • m p q a b) ∧
  (∀ (p q : ℕ) (z : ℂ) (a : H p) (b : H q),
    m p q a (z • b) = z • m p q a b) ∧
  (∀ (n : ℕ) (z : ℂ) (a : H n),
    cast (congrArg H (Nat.zero_add n)) (m 0 n (z • one) a) = z • a) ∧
  (∀ (n : ℕ) (z : ℂ) (a : H n),
    cast (congrArg H (Nat.add_zero n)) (m n 0 a (z • one)) = z • a) ∧
  (∀ z w : ℂ, m 0 0 (z • one) (w • one) = (z*w) • one) := by
  classical
  intro X _ Δ simplex C face d Z boundaries front back cup
  /- Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  Research insight 01, numbered arguments 1 and 2, D-cohomology-basics.
  These arguments import the general singular cup construction. Expanding
  its strict cochain laws and literal quotient descent is a necessary departure
  from the report, which does not prove that construction. No CW, finiteness,
  separation, or nonemptiness hypothesis is used here. -/
  let smap {n m : ℕ} (f : Fin (n+1) → Fin (m+1)) :
      ContinuousMap (Δ n) (Δ m) :=
    ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩
  let tr {n m : ℕ} (h : n = m) : ContinuousMap (Δ n) (Δ m) :=
    smap (fun i => ⟨i.val, by omega⟩)
  have tr_id (n : ℕ) : tr (rfl : n = n) = ContinuousMap.id (Δ n) := by
    apply ContinuousMap.ext
    intro t
    change Convexity.StdSimplex.map (fun i : Fin (n+1) =>
      (⟨i.val, by omega⟩ : Fin (n+1))) t = t
    exact Convexity.StdSimplex.map_id t
  have cast_eval {n m : ℕ} (h : n = m) (c : C n) (σ : simplex m) :
      (cast (congrArg C h) c) σ = c (σ.comp (tr h)) := by
    subst m
    rw [tr_id]
    rfl
  have faces₁ (p q r : ℕ) :
      (tr (Nat.add_assoc p q r)).comp
          ((front (p+q) r).comp (front p q)) = front p (q+r) := by
    apply ContinuousMap.ext
    intro t
    simp only [tr, smap, front, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← Convexity.StdSimplex.map_comp]
    congr 1
  have faces₂ (p q r : ℕ) :
      (tr (Nat.add_assoc p q r)).comp
          ((front (p+q) r).comp (back p q)) =
        (back p (q+r)).comp (front q r) := by
    apply ContinuousMap.ext
    intro t
    simp only [tr, smap, front, back, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← Convexity.StdSimplex.map_comp]
    congr 1
  have faces₃ (p q r : ℕ) :
      (tr (Nat.add_assoc p q r)).comp (back (p+q) r) =
        (back p (q+r)).comp (back q r) := by
    apply ContinuousMap.ext
    intro t
    simp only [tr, smap, back, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← Convexity.StdSimplex.map_comp]
    congr 1
    funext i
    apply Fin.ext
    simp only [Function.comp_apply]
    omega
  have cup_assoc (p q r : ℕ) (a : C p) (b : C q) (c : C r) :
      cast (congrArg C (Nat.add_assoc p q r)) (cup (p+q) r (cup p q a b) c) =
        cup p (q+r) a (cup q r b c) := by
    funext σ
    rw [cast_eval (Nat.add_assoc p q r)]
    change
      (a (((σ.comp (tr (Nat.add_assoc p q r))).comp (front (p+q) r)).comp
          (front p q)) *
       b (((σ.comp (tr (Nat.add_assoc p q r))).comp (front (p+q) r)).comp
          (back p q))) *
       c ((σ.comp (tr (Nat.add_assoc p q r))).comp (back (p+q) r)) =
      a (σ.comp (front p (q+r))) *
        (b ((σ.comp (back p (q+r))).comp (front q r)) *
         c ((σ.comp (back p (q+r))).comp (back q r)))
    simp only [ContinuousMap.comp_assoc, faces₁, faces₂, faces₃]
    exact mul_assoc _ _ _
  have unit_faceL (n : ℕ) :
      (tr (Nat.zero_add n)).comp (back 0 n) = ContinuousMap.id (Δ n) := by
    apply ContinuousMap.ext
    intro t
    simp only [tr, smap, back, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← Convexity.StdSimplex.map_comp, ContinuousMap.id_apply]
    have hi : ((fun i : Fin (0+n+1) => (⟨i.val, by omega⟩ : Fin (n+1))) ∘
        (fun i : Fin (n+1) => (⟨0+i.val, by omega⟩ : Fin (0+n+1)))) = id := by
      funext i
      apply Fin.ext
      simp
    rw [hi, Convexity.StdSimplex.map_id]
  have unit_faceR (n : ℕ) :
      (tr (Nat.add_zero n)).comp (front n 0) = ContinuousMap.id (Δ n) := by
    apply ContinuousMap.ext
    intro t
    simp only [tr, smap, front, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ← Convexity.StdSimplex.map_comp, ContinuousMap.id_apply]
    exact Convexity.StdSimplex.map_id t
  have cup_oneL (n : ℕ) (c : C n) :
      cast (congrArg C (Nat.zero_add n)) (cup 0 n (fun _ => 1) c) = c := by
    funext σ
    rw [cast_eval (Nat.zero_add n)]
    change 1 * c ((σ.comp (tr (Nat.zero_add n))).comp (back 0 n)) = c σ
    rw [one_mul, ContinuousMap.comp_assoc, unit_faceL]
    rfl
  have cup_oneR (n : ℕ) (c : C n) :
      cast (congrArg C (Nat.add_zero n)) (cup n 0 c (fun _ => 1)) = c := by
    funext σ
    rw [cast_eval (Nat.add_zero n)]
    change c ((σ.comp (tr (Nat.add_zero n))).comp (front n 0)) * 1 = c σ
    rw [mul_one, ContinuousMap.comp_assoc, unit_faceR]
    rfl
  refine ⟨cup_assoc, cup_oneL, cup_oneR, ?_⟩
  intro cycles cupZ boundaryL boundaryR H
  let cupZLin (p q : ℕ) : Z p →ₗ[ℂ] Z q →ₗ[ℂ] Z (p+q) :=
    { toFun := fun a =>
        { toFun := cupZ p q a
          map_add' := by
            intro b c
            apply Subtype.ext
            funext σ
            exact mul_add _ _ _
          map_smul' := by
            intro z b
            apply Subtype.ext
            funext σ
            exact mul_left_comm _ _ _ }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro c
        apply Subtype.ext
        funext σ
        exact add_mul _ _ _
      map_smul' := by
        intro z a
        apply LinearMap.ext
        intro b
        apply Subtype.ext
        funext σ
        exact mul_assoc _ _ _ }
  let raw (p q : ℕ) : Z p →ₗ[ℂ] Z q →ₗ[ℂ] H (p+q) :=
    (cupZLin p q).compr₂ (boundaries (p+q)).mkQ
  have rawL (p q : ℕ) : boundaries p ≤ (raw p q).ker := by
    intro a ha
    apply LinearMap.ext
    intro b
    exact (Submodule.Quotient.mk_eq_zero (boundaries (p+q))).mpr
      (boundaryL p q a b ha)
  have rawR (p q : ℕ) : boundaries q ≤ (raw p q).flip.ker := by
    intro b hb
    apply LinearMap.ext
    intro a
    exact (Submodule.Quotient.mk_eq_zero (boundaries (p+q))).mpr
      (boundaryR p q a b hb)
  let m (p q : ℕ) : H p →ₗ[ℂ] H q →ₗ[ℂ] H (p+q) :=
    (raw p q).liftQ₂ (boundaries p) (boundaries q) (rawL p q) (rawR p q)
  have m_class (p q : ℕ) (a : Z p) (b : Z q) :
      m p q ((boundaries p).mkQ a) ((boundaries q).mkQ b) =
        (boundaries (p+q)).mkQ (cupZ p q a b) := by rfl
  have cast_mkQ {n k : ℕ} (h : n = k) (a : Z n) :
      cast (congrArg H h) ((boundaries n).mkQ a) =
        (boundaries k).mkQ (cast (congrArg (fun j => ↥(Z j)) h) a) := by
    subst k
    rfl
  have cast_val {n k : ℕ} (h : n = k) (a : Z n) :
      (cast (congrArg (fun j => ↥(Z j)) h) a).val = cast (congrArg C h) a.val := by
    subst k
    rfl
  have m_assoc (p q r : ℕ) (a : H p) (b : H q) (c : H r) :
      cast (congrArg H (Nat.add_assoc p q r)) (m (p+q) r (m p q a b) c) =
        m p (q+r) a (m q r b c) := by
    obtain ⟨a, rfl⟩ := (boundaries p).mkQ_surjective a
    obtain ⟨b, rfl⟩ := (boundaries q).mkQ_surjective b
    obtain ⟨c, rfl⟩ := (boundaries r).mkQ_surjective c
    rw [m_class p q a b, m_class (p+q) r (cupZ p q a b) c,
      m_class q r b c, m_class p (q+r) a (cupZ q r b c),
      cast_mkQ (Nat.add_assoc p q r)]
    apply congrArg (boundaries (p+(q+r))).mkQ
    apply Subtype.ext
    rw [cast_val (Nat.add_assoc p q r)]
    exact cup_assoc p q r a.val b.val c.val
  let u : Z 0 := ⟨fun _ => 1, by
    change (fun σ => ∑ i : Fin 2, (-1 : ℂ) ^ i.val * (1 : ℂ)) = 0
    funext σ
    simp [Fin.sum_univ_two]⟩
  let one : H 0 := (boundaries 0).mkQ u
  have m_oneL (n : ℕ) (a : H n) :
      cast (congrArg H (Nat.zero_add n)) (m 0 n one a) = a := by
    obtain ⟨a, rfl⟩ := (boundaries n).mkQ_surjective a
    change cast (congrArg H (Nat.zero_add n)) (m 0 n ((boundaries 0).mkQ u)
      ((boundaries n).mkQ a)) = _
    rw [m_class 0 n u a, cast_mkQ (Nat.zero_add n)]
    apply congrArg (boundaries n).mkQ
    apply Subtype.ext
    rw [cast_val (Nat.zero_add n)]
    exact cup_oneL n a.val
  have m_oneR (n : ℕ) (a : H n) :
      cast (congrArg H (Nat.add_zero n)) (m n 0 a one) = a := by
    obtain ⟨a, rfl⟩ := (boundaries n).mkQ_surjective a
    change cast (congrArg H (Nat.add_zero n)) (m n 0 ((boundaries n).mkQ a)
      ((boundaries 0).mkQ u)) = _
    rw [m_class n 0 a u, cast_mkQ (Nat.add_zero n)]
    apply congrArg (boundaries n).mkQ
    apply Subtype.ext
    rw [cast_val (Nat.add_zero n)]
    exact cup_oneR n a.val
  have m_smulL (p q : ℕ) (z : ℂ) (a : H p) (b : H q) :
      m p q (z • a) b = z • m p q a b := by
    exact congrArg (fun f => f b) ((m p q).map_smul z a)
  have m_smulR (p q : ℕ) (z : ℂ) (a : H p) (b : H q) :
      m p q a (z • b) = z • m p q a b := by
    exact (m p q a).map_smul z b
  have cast_smul {n k : ℕ} (h : n = k) (z : ℂ) (a : H n) :
      cast (congrArg H h) (z • a) = z • cast (congrArg H h) a := by
    subst k
    rfl
  refine ⟨m, u, one, (fun _ => rfl), rfl, m_class, m_assoc, m_oneL, m_oneR,
    m_smulL, m_smulR, ?_, ?_, ?_⟩
  · intro n z a
    rw [m_smulL 0 n z one a, cast_smul (Nat.zero_add n), m_oneL]
  · intro n z a
    rw [m_smulR n 0 z a one, cast_smul (Nat.add_zero n), m_oneR]
  · intro z w
    rw [m_smulL 0 0 z one (w • one), m_smulR 0 0 w one one]
    have hu : m 0 0 one one = one := m_oneL 0 one
    rw [hu, smul_smul]

#print axioms singularCupHomogeneousAssembly
