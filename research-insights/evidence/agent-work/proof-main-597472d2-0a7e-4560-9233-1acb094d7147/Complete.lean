import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

theorem SingularComplexCupAlgebraComplete : (X : Type) → [TopologicalSpace X] →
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
      Submodule.map T.toLinearMap (LinearMap.range (cl n)) = LinearMap.range (cl n)) :=
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
by
  /- Alphabeta Math, Research insight 01, numbered arguments 1 and 2,
  D-cohomology-basics:
  https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  These steps invoke the singular cup algebra. We expand that imported
  construction on exactly the prescribed simplices. All intermediate results
  below are local proved blocks; no conditional supplier remains unproved.
  First establish the differential and boundary calculus, then the quotient
  associativity and units, then the total algebra, and finally pullback on that
  single fixed algebra for every homeomorphism. The degree casts are explicit.

  The dd cancellation is adapted from Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean,
  Copyright (c) 2021 Joël Riou. All rights reserved.
  Authors: Joël Riou, Adam Topaz, Johan Commelin. Apache-2.0.
  Revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9.
  Modification: specialize the index cancellation to function cochains and
  justify the face identity using the literal real standard-simplex maps.
  No literature defect or correction is used by this construction. -/
  have hCalculus : (X : Type) → [TopologicalSpace X] →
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

  have hHomogeneous : (X : Type) → [TopologicalSpace X] →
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

  have hAlgebra
      (S : ℕ → Type) (Z : ∀ n, Submodule ℂ (S n → ℂ))
      (D : ∀ n, Submodule ℂ (Z n))
      (cup : ∀ p q, (S p → ℂ) → (S q → ℂ) → (S (p + q) → ℂ))
      (u : Z 0) (hu : ∀ σ, u.val σ = 1)
      (μ : ∀ p q, (Z p ⧸ D p) →ₗ[ℂ] (Z q ⧸ D q) →ₗ[ℂ] (Z (p + q) ⧸ D (p + q)))
      (hleft : ∀ n (x : Z n ⧸ D n), HEq (μ 0 n ((D 0).mkQ u) x) x)
      (hright : ∀ n (x : Z n ⧸ D n), HEq (μ n 0 x ((D 0).mkQ u)) x)
      (hassoc : ∀ p q r (x : Z p ⧸ D p) (y : Z q ⧸ D q) (z : Z r ⧸ D r),
        HEq (μ (p + q) r (μ p q x y) z) (μ p (q + r) x (μ q r y z)))
      (hcup : ∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
        r.val = cup p q c.val b.val ∧
        (D (p + q)).mkQ r = μ p q ((D p).mkQ c) ((D q).mkQ b)) :
      ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (cl : ∀ n, Z n →ₗ[ℂ] B),
        (∀ n, LinearMap.ker (cl n) = D n) ∧
        DirectSum.IsInternal (fun n => LinearMap.range (cl n)) ∧
        (∃ u : Z 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1) ∧
        (∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
          r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b) ∧
        Nonempty (GradedAlgebra (fun n => LinearMap.range (cl n))) := by
    have hAssemble :
      ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (cl : ∀ n, Z n →ₗ[ℂ] B),
        (∀ n, LinearMap.ker (cl n) = D n) ∧
        DirectSum.IsInternal (fun n => LinearMap.range (cl n)) ∧
        (∃ u : Z 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1) ∧
        (∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
          r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b) ∧
        Nonempty (GradedAlgebra (fun n => LinearMap.range (cl n))) := by
      classical
      let H := fun n => Z n ⧸ D n
      letI : ∀ n, AddCommGroup (H n) := fun n => inferInstance
      let e : H 0 := (D 0).mkQ u
      let B := DirectSum ℕ H
      let incl := DirectSum.lof ℂ ℕ H
      let cl := fun n => (incl n).comp (D n).mkQ
      have incl_inj (n : ℕ) : Function.Injective (incl n) := by
        intro x y h
        have := congrArg (fun z : B => z n) h
        simpa [incl, DirectSum.lof_eq_of] using this
      have hker (n : ℕ) : LinearMap.ker (cl n) = D n := by
        ext x
        change incl n ((D n).mkQ x) = 0 ↔ x ∈ D n
        rw [← (incl n).map_zero, (incl_inj n).eq_iff]
        exact Submodule.Quotient.mk_eq_zero _
      have hrange (n : ℕ) : LinearMap.range (cl n) = LinearMap.range (incl n) := by
        change LinearMap.range ((incl n).comp (D n).mkQ) = LinearMap.range (incl n)
        rw [LinearMap.range_comp, (D n).range_mkQ, Submodule.map_top]
      have hi : iSupIndep (fun n => LinearMap.range (incl n)) := by
        apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
          (R := ℂ) (N := B) (fun n => LinearMap.range (incl n))).2
        intro s v hv heq i hi
        have hzero (j : ℕ) (hj : j ∈ s) (hji : j ≠ i) : (v j) i = 0 := by
          obtain ⟨x, hx⟩ := hv j hj
          rw [← hx]
          change (DFinsupp.single j x) i = 0
          simp [DFinsupp.single_apply, hji]
        have hvzero : (v i) i = 0 := by
          have hz := congrArg (fun x : B => x i) heq
          rw [DFinsupp.finsetSum_apply] at hz
          simpa [Finset.sum_eq_single i (fun j hj hji => hzero j hj hji)
            (fun hin => False.elim (hin hi))] using hz
        obtain ⟨x, hx⟩ := hv i hi
        rw [← hx] at hvzero ⊢
        have hxzero : x = 0 := by
          change (DFinsupp.single i x) i = 0 at hvzero
          simpa only [DFinsupp.single_eq_same] using hvzero
        rw [hxzero, map_zero]
      have hs : (⨆ n, LinearMap.range (incl n)) = ⊤ := by
        exact DFinsupp.iSup_range_lsingle
      have hint : DirectSum.IsInternal (fun n => LinearMap.range (cl n)) := by
        simp_rw [hrange]
        exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (R := ℂ) (M := B) hi hs
      letI : GradedMonoid.GOne H := ⟨e⟩
      letI : GradedMonoid.GMul H := ⟨fun {p q} x y => μ p q x y⟩
      letI : GradedMonoid.GMonoid H :=
        { one_mul := fun ⟨n, x⟩ => Sigma.ext (zero_add n) (hleft n x)
          mul_one := fun ⟨n, x⟩ => Sigma.ext (add_zero n) (hright n x)
          mul_assoc := fun ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩ =>
            Sigma.ext (add_assoc p q r) (hassoc p q r x y z) }
      letI gRing : DirectSum.GRing H :=
        { (inferInstance : GradedMonoid.GMonoid H) with
          mul_zero := fun a => (μ _ _ a).map_zero
          zero_mul := fun b => by
            change (μ _ _ 0) b = 0
            simp only [map_zero, LinearMap.zero_apply]
          mul_add := fun a b c => (μ _ _ a).map_add b c
          add_mul := fun a b c => by
            change (μ _ _ (a + b)) c = (μ _ _ a) c + (μ _ _ b) c
            simp only [map_add, LinearMap.add_apply]
          natCast := fun n => n • e
          natCast_zero := zero_nsmul e
          natCast_succ := fun n => succ_nsmul e n
          intCast := fun n => n • e
          intCast_ofNat := fun n => natCast_zsmul e n
          intCast_negSucc_ofNat := fun n => negSucc_zsmul e n }
      letI : DirectSum.GSemiring H := gRing.toGSemiring
      have hL (n : ℕ) (r : ℂ) (x : H n) :
          GradedMonoid.mk (0 + n) (μ 0 n (r • e) x) = GradedMonoid.mk n (r • x) := by
        have h0 : GradedMonoid.mk (0 + n) (μ 0 n e x) = GradedMonoid.mk n x :=
          Sigma.ext (zero_add n) (hleft n x)
        have h := congrArg (fun a : GradedMonoid H => r • a) h0
        simpa only [GradedMonoid.smul_mk, LinearMap.map_smul, LinearMap.smul_apply] using h
      have hR (n : ℕ) (r : ℂ) (x : H n) :
          GradedMonoid.mk (n + 0) (μ n 0 x (r • e)) = GradedMonoid.mk n (r • x) := by
        have h0 : GradedMonoid.mk (n + 0) (μ n 0 x e) = GradedMonoid.mk n x :=
          Sigma.ext (add_zero n) (hright n x)
        have h := congrArg (fun a : GradedMonoid H => r • a) h0
        simpa only [GradedMonoid.smul_mk, LinearMap.map_smul] using h
      letI : DirectSum.GAlgebra ℂ H :=
        { toFun :=
            { toFun := fun r => r • e
              map_zero' := zero_smul ℂ e
              map_add' := fun r s => add_smul r s e }
          map_one := one_smul ℂ e
          map_mul := fun r s => by
            change GradedMonoid.mk 0 ((r * s) • e) =
              GradedMonoid.mk (0 + 0) (μ 0 0 (r • e) (s • e))
            simpa only [smul_smul] using (hL 0 r (s • e)).symm
          commutes := fun r ⟨n, x⟩ => (hL n r x).trans (hR n r x).symm
          smul_def := fun r ⟨n, x⟩ => (hL n r x).symm }
      have hmodule : (inferInstance : Module ℂ B) =
          (@Algebra.toModule ℂ B _ _ (inferInstance : Algebra ℂ B)) := rfl
      have hunit : cl 0 u = (1 : B) := rfl
      have hmul (p q : ℕ) (c : Z p) (b : Z q) : ∃ r : Z (p + q),
          r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b := by
        obtain ⟨r, hr, hm⟩ := hcup p q c b
        refine ⟨r, hr, ?_⟩
        change DirectSum.of H (p + q) ((D (p + q)).mkQ r) =
          DirectSum.of H p ((D p).mkQ c) * DirectSum.of H q ((D q).mkQ b)
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of H (p + q)) hm
      let A := fun n => LinearMap.range (cl n)
      letI : SetLike.GradedMonoid A :=
        { one_mem := ⟨u, hunit⟩
          mul_mem := by
            intro p q x y hx hy
            obtain ⟨c, rfl⟩ := hx
            obtain ⟨b, rfl⟩ := hy
            obtain ⟨r, _, hr⟩ := hmul p q c b
            exact ⟨r, hr⟩ }
      letI : DirectSum.Decomposition A := hint.chooseDecomposition
      have hgraded : Nonempty (GradedAlgebra (R := ℂ) (A := B) A) :=
        ⟨{ toGradedMonoid := inferInstance
           toDecomposition := inferInstance }⟩
      exact ⟨B, inferInstance, inferInstance, cl, hker, hint,
        ⟨u, hu, hunit⟩, hmul, hgraded⟩
    exact hAssemble

  have hPullback : (X : Type) → [TopologicalSpace X] →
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

  intro X inst Δ simplex C face d Z boundaries front back cup
  obtain ⟨dd, leibniz, cycles, exactClosed, boundaryZero, boundarySucc,
    cupZ, cupZ_val, boundaryL, boundaryR, rest⟩ := hCalculus X
  have hcupZ (p q : ℕ) (a : Z p) (b : Z q) :
      (⟨cup p q a.val b.val, cycles p q a b⟩ : Z (p+q)) = cupZ p q a b := by
    apply Subtype.ext
    exact (cupZ_val p q a b).symm
  have hL (p q : ℕ) (a : Z p) (b : Z q) (ha : a ∈ boundaries p) :
      (⟨cup p q a.val b.val, cycles p q a b⟩ : Z (p+q)) ∈ boundaries (p+q) := by
    rw [hcupZ]
    exact boundaryL p q a b ha
  have hR (p q : ℕ) (a : Z p) (b : Z q) (hb : b ∈ boundaries q) :
      (⟨cup p q a.val b.val, cycles p q a b⟩ : Z (p+q)) ∈ boundaries (p+q) := by
    rw [hcupZ]
    exact boundaryR p q a b hb
  obtain ⟨m, u, one, hu, hone, hm, hassoc, hleft, hright, _⟩ :=
    (hHomogeneous X).2.2.2 cycles hL hR
  subst one
  let H := fun n => Z n ⧸ boundaries n
  have transport {i j : ℕ} (e : i = j) (a : H i) (b : H j)
      (h : cast (congrArg H e) a = b) : HEq a b :=
    (cast_heq (congrArg H e) a).symm.trans (heq_of_eq h)
  have hleft' (n : ℕ) (a : H n) : HEq (m 0 n ((boundaries 0).mkQ u) a) a :=
    transport (Nat.zero_add n) _ _ (hleft n a)
  have hright' (n : ℕ) (a : H n) : HEq (m n 0 a ((boundaries 0).mkQ u)) a :=
    transport (Nat.add_zero n) _ _ (hright n a)
  have hassoc' (p q r : ℕ) (a : H p) (b : H q) (c : H r) :
      HEq (m (p+q) r (m p q a b) c) (m p (q+r) a (m q r b c)) :=
    transport (Nat.add_assoc p q r) _ _ (hassoc p q r a b c)
  have hrepresent (p q : ℕ) (a : Z p) (b : Z q) :
      ∃ r : Z (p+q), r.val = cup p q a.val b.val ∧
        (boundaries (p+q)).mkQ r = m p q ((boundaries p).mkQ a) ((boundaries q).mkQ b) := by
    exact ⟨⟨cup p q a.val b.val, cycles p q a b⟩, rfl, (hm p q a b).symm⟩
  obtain ⟨B, ringB, algB, cl, hker, hinternal, hunit, hmul, hgraded⟩ :=
    hAlgebra simplex Z boundaries cup u hu m hleft' hright' hassoc' hrepresent
  letI : Ring B := ringB
  letI : Algebra ℂ B := algB
  refine ⟨B, ringB, algB, cl, hker, hinternal, hunit, hmul, hgraded, ?_⟩
  exact hPullback X B cl hker hinternal hunit hmul


#print axioms SingularComplexCupAlgebraComplete
