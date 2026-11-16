/-
The complementary-index cancellation fragment in the local `dd` proof below is
adapted from Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean:
Copyright (c) 2021 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.mathlib.
Authors: Joël Riou, Adam Topaz, Johan Commelin
Revision: 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9
Modification: specialize the complementary-index bijection to function cochains;
replace categorical face relations by a proved adapter on literal StdSimplex maps.
All other construction details below are local to the task-one compilation harness.
-/
import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/- Local proof package for task 1. The accepted SingularComplexCupAlgebra endpoint
   is not changed or proved by this package. All construction lemmas remain local. -/
theorem SingularCupTaskOne : (X : Type) → [TopologicalSpace X] →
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
(∀ (n : Nat) (c : C n), d (n+1) (d n c) = 0) ∧
(∀ (p q : Nat) (c : C p) (b : C q),
  d (p+q) (cup p q c b) =
    ((show (p+1)+q = p+q+1 by omega) ▸ cup (p+1) q (d p c) b) +
    (-1 : Complex)^p • cup p (q+1) c (d q b)) ∧
(∀ (p q : Nat) (c : Z p) (b : Z q), cup p q c.val b.val ∈ Z (p+q)) ∧
(∀ (k : Nat) (a : C k), d k a ∈ Z (k+1)) ∧
(∀ c : Z 0, c ∈ boundaries 0 ↔ c = 0) ∧
(∀ (k : Nat) (c : Z (k+1)), c ∈ boundaries (k+1) ↔ ∃ a : C k, d k a = c.val) ∧
∃ cupZ : (p q : Nat) → Z p → Z q → Z (p+q),
  (∀ (p q : Nat) (c : Z p) (b : Z q), (cupZ p q c b).val = cup p q c.val b.val) ∧
  (∀ (p q : Nat) (c : Z p) (b : Z q), c ∈ boundaries p → cupZ p q c b ∈ boundaries (p+q)) ∧
  (∀ (p q : Nat) (c : Z p) (b : Z q), b ∈ boundaries q → cupZ p q c b ∈ boundaries (p+q)) ∧
  (∀ (p q : Nat) (c c' : Z p) (b : Z q), c'-c ∈ boundaries p →
    cupZ p q c' b - cupZ p q c b ∈ boundaries (p+q)) ∧
  (∀ (p q : Nat) (c : Z p) (b b' : Z q), b'-b ∈ boundaries q →
    cupZ p q c b' - cupZ p q c b ∈ boundaries (p+q)) ∧
  ∃ cupH : (p q : Nat) → (Z p ⧸ boundaries p) →ₗ[Complex]
      (Z q ⧸ boundaries q) →ₗ[Complex] (Z (p+q) ⧸ boundaries (p+q)),
    ∀ (p q : Nat) (c : Z p) (b : Z q),
      cupH p q ((boundaries p).mkQ c) ((boundaries q).mkQ b) =
        (boundaries (p+q)).mkQ (cupZ p q c b)
 := by
  intro X inst
  classical
  let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1))
  let simplex := fun n : Nat => ContinuousMap (Δ n) X
  let C := fun n : Nat => simplex n → Complex
  let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
    fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
      Convexity.StdSimplex.continuous_map Real i.succAbove⟩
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
        simp only [Finset.mul_sum, mul_left_comm] }
  let Z : (n : Nat) → Submodule Complex (C n) := fun n => LinearMap.ker (d n)
  let boundaries : (n : Nat) → Submodule Complex (Z n) := fun n =>
    match n with
    | 0 => ⊥
    | k + 1 => Submodule.comap (Z (k + 1)).subtype (LinearMap.range (d k))
  let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
    ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
     Convexity.StdSimplex.continuous_map Real _⟩
  let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
    ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
     Convexity.StdSimplex.continuous_map Real _⟩
  let cup := fun (p q : Nat) (c : C p) (b : C q) (σ : simplex (p + q)) =>
    c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q))
  let smap {a b : Nat} (f : Fin (a+1) → Fin (b+1)) : ContinuousMap (Δ a) (Δ b) :=
    ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map Real f⟩
  have smap_comp {a b c : Nat} (f : Fin (a+1) → Fin (b+1))
      (g : Fin (b+1) → Fin (c+1)) :
      (smap g).comp (smap f) = smap (g ∘ f) := by
    apply ContinuousMap.ext
    intro x
    exact (Convexity.StdSimplex.map_comp x f g).symm
  have skip_val {n : Nat} (i : Fin (n+1)) (j : Fin n) :
      (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
    by_cases h : j.val < i.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]; simp [h]
    · rw [Fin.succAbove_of_le_castSucc _ _ (show i.val ≤ j.val by omega)]; simp [h]
  have face_comp (n : Nat) (i : Fin (n+2)) (j : Fin (n+3))
      (h : j.val ≤ i.val) :
      (face (n+1) j).comp (face n i) =
      (face (n+1) i.succ).comp (face n (Fin.castLT j (by omega))) := by
    change (smap j.succAbove).comp (smap i.succAbove) =
      (smap i.succ.succAbove).comp (smap (Fin.castLT j (by omega)).succAbove)
    rw [smap_comp, smap_comp]
    congr 1
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, skip_val, Fin.val_succ, Fin.val_castLT]
    split_ifs <;> omega
  /- Inspiration: Research insight 01, numbered arguments 1 and 2, D-cohomology-basics.
     https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
     The report imports the general singular cup construction. Expanding that construction
     on its literal real simplices is a necessary departure from the report.
     The complementary-index cancellation below adapts mathlib's
     AlgebraicTopology.AlternatingFaceMapComplex.d_squared (Apache-2.0),
     revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. -/
  have dd (n : Nat) (c : C n) : d (n+1) (d n c) = 0 := by
    funext σ
    change (∑ j : Fin (n+3), (-1 : Complex)^j.val *
      (∑ i : Fin (n+2), (-1 : Complex)^i.val *
        c ((σ.comp (face (n+1) j)).comp (face n i)))) = 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_product']
    let P := Fin (n+2) × Fin (n+3)
    let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
    rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
      ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
    let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
      (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt), ij.1.succ)
    apply Finset.sum_bij φ
    · intro ij hij
      simp only [S, φ, Finset.compl_filter, Finset.mem_filter_univ,
        Fin.val_succ, Fin.val_castLT] at hij ⊢
      omega
    · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
      apply Prod.ext
      · exact Fin.ext (by simpa [φ] using congrArg (fun z : P => z.2.val) h)
      · exact Fin.ext (by simpa [φ] using congrArg (fun z : P => z.1.val) h)
    · rintro ⟨i',j'⟩ hij'
      simp only [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
      refine ⟨(j'.pred (by intro h; subst h; simp at hij'), Fin.castSucc i'), ?_, ?_⟩
      · simp only [S, Finset.mem_filter_univ, Fin.val_pred, Fin.val_castSucc]
        omega
      · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
    · rintro ⟨i,j⟩ hij
      have h : j.val ≤ i.val := (Finset.mem_filter.mp hij).2
      dsimp [φ]
      simp only [face_comp n i j h, pow_succ]
      ring
  let res {a b : Nat} (σ : simplex b) (f : Fin (a+1) → Fin (b+1)) : simplex a :=
    σ.comp (smap f)
  have res_comp {a b e : Nat} (σ : simplex e) (g : Fin (b+1) → Fin (e+1))
      (f : Fin (a+1) → Fin (b+1)) : res (res σ g) f = res σ (g ∘ f) := by
    dsimp [res]
    exact congrArg (fun t => σ.comp t) (smap_comp f g)
  have sum_split {N a b : Nat} (h : N = a+b) (f : Fin N → Complex) :
      ∑ i, f i = (∑ i : Fin a, f ⟨i.val, by omega⟩) +
        ∑ j : Fin b, f ⟨a+j.val, by omega⟩ := by
    subst N
    exact Fin.sum_univ_add f
  have leibniz_raw (p q : Nat) (c : C p) (b : C q) (σ : simplex (p+q+1)) :
      d (p+q) (cup p q c b) σ =
        d p c (res σ (fun i => ⟨i.val, by omega⟩)) *
          b (res σ (fun i => ⟨p+1+i.val, by omega⟩)) +
        (-1 : Complex)^p * c (res σ (fun i => ⟨i.val, by omega⟩)) *
          d q b (res σ (fun i => ⟨p+i.val, by omega⟩)) := by
    let A : Fin (p+2) → Complex := fun i =>
      (-1 : Complex)^i.val * c (res σ (fun k => ⟨(i.succAbove k).val, by omega⟩))
    let B : Fin (q+2) → Complex := fun j =>
      (-1 : Complex)^j.val * b (res σ (fun k => ⟨p+(j.succAbove k).val, by omega⟩))
    let F := c (res σ (fun i => (⟨i.val, by omega⟩ : Fin (p+q+2))))
    let G := b (res σ (fun i => (⟨p+1+i.val, by omega⟩ : Fin (p+q+2))))
    have hA : d p c (res σ (fun i => ⟨i.val, by omega⟩)) = ∑ i, A i := by
      change (∑ i : Fin (p+2), (-1 : Complex)^i.val *
        c (res (res σ (fun k => ⟨k.val, by omega⟩)) i.succAbove)) = _
      simp only [res_comp]
      rfl
    have hB : d q b (res σ (fun i => ⟨p+i.val, by omega⟩)) = ∑ j, B j := by
      change (∑ j : Fin (q+2), (-1 : Complex)^j.val *
        b (res (res σ (fun k => ⟨p+k.val, by omega⟩)) j.succAbove)) = _
      simp only [res_comp]
      rfl
    have hLeft (i : Fin (p+1)) :
        (-1 : Complex)^i.val * cup p q c b
          (res σ (Fin.succAbove (⟨i.val, by omega⟩ : Fin (p+q+2)))) =
        A i.castSucc * G := by
      change (-1 : Complex)^i.val *
        (c (res (res σ _) (fun k => ⟨k.val, by omega⟩)) *
         b (res (res σ _) (fun k => ⟨p+k.val, by omega⟩))) = _
      simp only [res_comp]
      have h₁ : (fun k : Fin (p+1) =>
          (⟨i.val, by omega⟩ : Fin (p+q+2)).succAbove ⟨k.val, by omega⟩) =
          (fun k => (⟨(i.castSucc.succAbove k).val, by omega⟩ : Fin (p+q+2))) := by
        funext k; apply Fin.ext
        simp only [skip_val, Fin.val_castSucc]
      have h₂ : (fun k : Fin (q+1) =>
          (⟨i.val, by omega⟩ : Fin (p+q+2)).succAbove ⟨p+k.val, by omega⟩) =
          (fun k => (⟨p+1+k.val, by omega⟩ : Fin (p+q+2))) := by
        funext k; apply Fin.ext
        simp only [skip_val]
        split_ifs <;> omega
      change (-1 : Complex)^i.val *
        (c (res σ (fun k => _)) * b (res σ (fun k => _))) = _
      dsimp only [Function.comp_def]
      rw [h₁, h₂]
      dsimp [A, G]
      ring
    have hRight (j : Fin (q+1)) :
        (-1 : Complex)^(p+1+j.val) * cup p q c b
          (res σ (Fin.succAbove (⟨p+1+j.val, by omega⟩ : Fin (p+q+2)))) =
        (-1 : Complex)^p * F * B j.succ := by
      change (-1 : Complex)^(p+1+j.val) *
        (c (res (res σ _) (fun k => ⟨k.val, by omega⟩)) *
         b (res (res σ _) (fun k => ⟨p+k.val, by omega⟩))) = _
      simp only [res_comp]
      have h₁ : (fun k : Fin (p+1) =>
          (⟨p+1+j.val, by omega⟩ : Fin (p+q+2)).succAbove ⟨k.val, by omega⟩) =
          (fun k => (⟨k.val, by omega⟩ : Fin (p+q+2))) := by
        funext k; apply Fin.ext
        simp only [skip_val]
        split_ifs <;> omega
      have h₂ : (fun k : Fin (q+1) =>
          (⟨p+1+j.val, by omega⟩ : Fin (p+q+2)).succAbove ⟨p+k.val, by omega⟩) =
          (fun k => (⟨p+(j.succ.succAbove k).val, by omega⟩ : Fin (p+q+2))) := by
        funext k; apply Fin.ext
        simp only [skip_val, Fin.val_succ]
        split_ifs <;> omega
      change (-1 : Complex)^(p+1+j.val) *
        (c (res σ (fun k => _)) * b (res σ (fun k => _))) = _
      dsimp only [Function.comp_def]
      rw [h₁, h₂]
      dsimp [B, F]
      simp only [pow_add, pow_one]
      ring
    have hEnd : A (Fin.last (p+1)) * G + (-1 : Complex)^p * F * B 0 = 0 := by
      dsimp [A, B, F, G]
      simp only [Fin.succAbove_last, Fin.val_castSucc, pow_zero, one_mul, pow_succ]
      have hg : (fun k : Fin (q+1) => (⟨p+(k.val+1), by omega⟩ : Fin (p+q+2))) =
          (fun k => (⟨p+1+k.val, by omega⟩ : Fin (p+q+2))) := by
        funext k; apply Fin.ext; change p+(k.val+1) = p+1+k.val; omega
      rw [hg]
      ring
    rw [hA, hB]
    change d (p+q) (cup p q c b) σ = (∑ i, A i) * G + (-1 : Complex)^p * F * ∑ j, B j
    change (∑ i : Fin (p+q+2), (-1 : Complex)^i.val *
      cup p q c b (res σ i.succAbove)) = _
    rw [sum_split (show p+q+2 = (p+1)+(q+1) by omega)]
    simp only [hLeft, hRight]
    rw [Fin.sum_univ_castSucc A, Fin.sum_univ_succ B]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    linear_combination -hEnd
  let castC {a b : Nat} (h : a = b) (c : C a) : C b :=
    fun σ => c (res σ (fun i => ⟨i.val, by omega⟩))
  have castC_rfl (n : Nat) (c : C n) : castC rfl c = c := by
    funext σ
    change c (σ.comp (smap id)) = c σ
    have hid : smap (id : Fin (n+1) → Fin (n+1)) = ContinuousMap.id (Δ n) := by
      apply ContinuousMap.ext; intro x
      exact Convexity.StdSimplex.map_id x
    rw [hid, ContinuousMap.comp_id]
  have castC_eq {a b : Nat} (h : a = b) (c : C a) : castC h c = h ▸ c := by
    subst b
    exact castC_rfl a c
  have castC_cup {t p q : Nat} (h : p+q = t) (c : C p) (b : C q) (σ : simplex t) :
      castC h (cup p q c b) σ =
        c (res σ (fun i => ⟨i.val, by omega⟩)) *
        b (res σ (fun i => ⟨p+i.val, by omega⟩)) := by
    change c (res (res σ _) _) * b (res (res σ _) _) = _
    simp only [res_comp]
    rfl
  have leibniz (p q : Nat) (c : C p) (b : C q) :
      d (p+q) (cup p q c b) =
        castC (show (p+1)+q = p+q+1 by omega) (cup (p+1) q (d p c) b) +
        (-1 : Complex)^p • cup p (q+1) c (d q b) := by
    funext σ
    change d (p+q) (cup p q c b) σ =
      castC (show (p+1)+q = p+q+1 by omega) (cup (p+1) q (d p c) b) σ +
      (-1 : Complex)^p * cup p (q+1) c (d q b) σ
    rw [leibniz_raw, castC_cup (show (p+1)+q = p+q+1 by omega)]
    change _ + _ * _ * _ = _ + _ * (_ * _)
    ring
  have cup_closed (p q : Nat) (c : Z p) (b : Z q) : cup p q c.val b.val ∈ Z (p+q) := by
    change d (p+q) (cup p q c.val b.val) = 0
    funext σ
    rw [leibniz_raw]
    have hc : d p c.val = 0 := c.property
    have hb : d q b.val = 0 := b.property
    rw [hc, hb]
    change 0 * _ + _ * _ * 0 = 0
    ring
  let cupZ (p q : Nat) (c : Z p) (b : Z q) : Z (p+q) :=
    ⟨cup p q c.val b.val, cup_closed p q c b⟩
  have castZ_val {a b : Nat} (h : a = b) (z : Z a) :
      castC h z.val = (show Z b from h ▸ z).val := by
    subst b
    exact castC_rfl a z.val
  have boundary_cast {a b : Nat} (h : a = b) (z : Z a) :
      z ∈ boundaries a ↔ (show Z b from h ▸ z) ∈ boundaries b := by
    subst b
    rfl
  have cup_boundary_left (p q : Nat) (c : Z p) (b : Z q)
      (hc : c ∈ boundaries p) : cupZ p q c b ∈ boundaries (p+q) := by
    cases p with
    | zero =>
      have hz : c = 0 := (Submodule.mem_bot Complex).mp hc
      subst c
      have hz' : cupZ 0 q 0 b = 0 := by
        apply Subtype.ext; funext σ
        change 0 * _ = 0
        ring
      rw [hz']
      exact (boundaries (0+q)).zero_mem
    | succ k =>
      obtain ⟨a, ha⟩ : ∃ a : C k, d k a = c.val := hc
      let h : (k+1)+q = (k+q)+1 := by omega
      apply (boundary_cast h (cupZ (k+1) q c b)).mpr
      change (show Z ((k+q)+1) from h ▸ cupZ (k+1) q c b).val ∈ LinearMap.range (d (k+q))
      refine ⟨cup k q a b.val, ?_⟩
      rw [← castZ_val h (cupZ (k+1) q c b)]
      change d (k+q) (cup k q a b.val) = castC h (cup (k+1) q c.val b.val)
      funext σ
      rw [leibniz_raw, castC_cup h, ha]
      have hb : d q b.val = 0 := b.property
      rw [hb]
      change _ + _ * _ * 0 = _
      ring
  have cup_boundary_right (p q : Nat) (c : Z p) (b : Z q)
      (hb : b ∈ boundaries q) : cupZ p q c b ∈ boundaries (p+q) := by
    cases q with
    | zero =>
      have hz : b = 0 := (Submodule.mem_bot Complex).mp hb
      subst b
      have hz' : cupZ p 0 c 0 = 0 := by
        apply Subtype.ext; funext σ
        change _ * 0 = 0
        ring
      rw [hz']
      exact (boundaries (p+0)).zero_mem
    | succ k =>
      obtain ⟨a, ha⟩ : ∃ a : C k, d k a = b.val := hb
      change (cupZ p (k+1) c b).val ∈ LinearMap.range (d (p+k))
      refine ⟨(-1 : Complex)^p • cup p k c.val a, ?_⟩
      rw [map_smul]
      funext σ
      change (-1 : Complex)^p * d (p+k) (cup p k c.val a) σ = cup p (k+1) c.val b.val σ
      rw [leibniz_raw, ha]
      have hc : d p c.val = 0 := c.property
      rw [hc]
      change (-1 : Complex)^p * (0 * _ + (-1 : Complex)^p * _ * _) = _ * _
      have hsign : (-1 : Complex)^p * (-1 : Complex)^p = 1 := by
        rw [← mul_pow]; norm_num
      calc
        _ = ((-1 : Complex)^p * (-1 : Complex)^p) *
            c.val (res σ (fun i => ⟨i.val, by omega⟩)) *
            b.val (res σ (fun i => ⟨p+i.val, by omega⟩)) := by ring
        _ = _ := by rw [hsign, one_mul]
  let cupZLin (p q : Nat) : Z p →ₗ[Complex] Z q →ₗ[Complex] Z (p+q) :=
    { toFun := fun c =>
        { toFun := fun b => cupZ p q c b
          map_add' := by
            intro b e
            apply Subtype.ext; funext σ
            change c.val (σ.comp (front p q)) *
                (b.val (σ.comp (back p q)) + e.val (σ.comp (back p q))) =
              c.val (σ.comp (front p q)) * b.val (σ.comp (back p q)) +
                c.val (σ.comp (front p q)) * e.val (σ.comp (back p q))
            ring
          map_smul' := by
            intro a b
            apply Subtype.ext; funext σ
            change c.val (σ.comp (front p q)) * (a * b.val (σ.comp (back p q))) =
              a * (c.val (σ.comp (front p q)) * b.val (σ.comp (back p q)))
            ring }
      map_add' := by
        intro c e
        apply LinearMap.ext; intro b
        apply Subtype.ext; funext σ
        change (c.val (σ.comp (front p q)) + e.val (σ.comp (front p q))) *
            b.val (σ.comp (back p q)) =
          c.val (σ.comp (front p q)) * b.val (σ.comp (back p q)) +
            e.val (σ.comp (front p q)) * b.val (σ.comp (back p q))
        ring
      map_smul' := by
        intro a c
        apply LinearMap.ext; intro b
        apply Subtype.ext; funext σ
        change (a * c.val (σ.comp (front p q))) * b.val (σ.comp (back p q)) =
          a * (c.val (σ.comp (front p q)) * b.val (σ.comp (back p q)))
        ring }
  let H := fun n => Z n ⧸ boundaries n
  let cupToH (p q : Nat) : Z p →ₗ[Complex] Z q →ₗ[Complex] H (p+q) :=
    { toFun := fun c => (boundaries (p+q)).mkQ.comp (cupZLin p q c)
      map_add' := by
        intro c e
        apply LinearMap.ext; intro b
        change (boundaries (p+q)).mkQ (cupZLin p q (c+e) b) = _
        rw [map_add, LinearMap.add_apply, map_add]
        rfl
      map_smul' := by
        intro a c
        apply LinearMap.ext; intro b
        change (boundaries (p+q)).mkQ (cupZLin p q (a • c) b) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]
        rfl }
  have cupToH_left (p q : Nat) : boundaries p ≤ LinearMap.ker (cupToH p q) := by
    intro c hc
    apply LinearMap.ext; intro b
    change (boundaries (p+q)).mkQ (cupZ p q c b) = 0
    exact (Submodule.Quotient.mk_eq_zero (boundaries (p+q))).mpr (cup_boundary_left p q c b hc)
  have cupToH_right (p q : Nat) : boundaries q ≤ LinearMap.ker (cupToH p q).flip := by
    intro b hb
    apply LinearMap.ext; intro c
    change (boundaries (p+q)).mkQ (cupZ p q c b) = 0
    exact (Submodule.Quotient.mk_eq_zero (boundaries (p+q))).mpr (cup_boundary_right p q c b hb)
  let cupH (p q : Nat) : H p →ₗ[Complex] H q →ₗ[Complex] H (p+q) :=
    LinearMap.liftQ₂ (boundaries p) (boundaries q) (cupToH p q)
      (cupToH_left p q) (cupToH_right p q)
  have cupH_mk (p q : Nat) (c : Z p) (b : Z q) :
      cupH p q ((boundaries p).mkQ c) ((boundaries q).mkQ b) =
        (boundaries (p+q)).mkQ (cupZ p q c b) := by
    rfl
  have cupH_representative (p q : Nat) (c : Z p) (b : Z q) :
      ∃ r : Z (p+q), r.val = cup p q c.val b.val ∧
        cupH p q ((boundaries p).mkQ c) ((boundaries q).mkQ b) =
          (boundaries (p+q)).mkQ r := by
    exact ⟨cupZ p q c b, rfl, cupH_mk p q c b⟩
  have cup_replace_left (p q : Nat) (c c' : Z p) (b : Z q)
      (hc : c'-c ∈ boundaries p) :
      cupZ p q c' b - cupZ p q c b ∈ boundaries (p+q) := by
    have heq : cupZ p q c' b - cupZ p q c b = cupZ p q (c'-c) b := by
      change cupZLin p q c' b - cupZLin p q c b = cupZLin p q (c'-c) b
      rw [map_sub, LinearMap.sub_apply]
    rw [heq]
    exact cup_boundary_left p q (c'-c) b hc
  have cup_replace_right (p q : Nat) (c : Z p) (b b' : Z q)
      (hb : b'-b ∈ boundaries q) :
      cupZ p q c b' - cupZ p q c b ∈ boundaries (p+q) := by
    have heq : cupZ p q c b' - cupZ p q c b = cupZ p q c (b'-b) := by
      change cupZLin p q c b' - cupZLin p q c b = cupZLin p q c (b'-b)
      rw [map_sub]
    rw [heq]
    exact cup_boundary_right p q c (b'-b) hb
  have boundary_zero (c : Z 0) : c ∈ boundaries 0 ↔ c = 0 := by
    exact Submodule.mem_bot Complex
  have boundary_succ (k : Nat) (c : Z (k+1)) :
      c ∈ boundaries (k+1) ↔ ∃ a : C k, d k a = c.val := by
    rfl
  have exact_closed (k : Nat) (a : C k) : d k a ∈ Z (k+1) := dd k a
  have leibniz_cast (p q : Nat) (c : C p) (b : C q) :
      d (p+q) (cup p q c b) =
        ((show (p+1)+q = p+q+1 by omega) ▸ cup (p+1) q (d p c) b) +
        (-1 : Complex)^p • cup p (q+1) c (d q b) := by
    simpa only [castC_eq] using leibniz p q c b
  exact ⟨dd, leibniz_cast, cup_closed, exact_closed, boundary_zero, boundary_succ,
    cupZ, (fun _ _ _ _ => rfl), cup_boundary_left, cup_boundary_right,
    cup_replace_left, cup_replace_right, cupH, cupH_mk⟩

#print axioms SingularCupTaskOne
