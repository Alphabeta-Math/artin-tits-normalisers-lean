import CoordinateEdges
noncomputable section
open scoped BigOperators
open MeridianChains

/- Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Explicit continuous logarithm lifts yield the normalized singular edge values;
no differential-form integration on nonsmooth simplices is used. -/
namespace DominatedLogarithm

theorem torus_edge_lift {X : Type} [TopologicalSpace X]
    (n : ℕ) (T : C(Fin n → ℝ, X)) (f : C(X, ℂ))
    (a : Fin (n + 1) → ℂ)
    (hT : ∀ t, f (T t) = ∑ i, a i * phases t i)
    (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d, ‖a i‖) < ‖a d‖)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = f (((T.comp (cubeSimplex n π)).comp
        (ArrangementCupEvaluation.edge n j)) t)) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (if d = (π j).succ then 1 else 0) := by
  obtain ⟨L, hL, hinc⟩ := coordinate_lift n a d hd (π j)
  refine ⟨L, ?_, hinc⟩
  intro t
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hT, sum_phases_edge]
  exact hL t

theorem torus_edge_value {X : Type} [TopologicalSpace X]
    (n : ℕ) (T : C(Fin n → ℝ, X)) (f : C(X, ℂ))
    (a : Fin (n + 1) → ℂ)
    (hT : ∀ t, f (T t) = ∑ i, a i * phases t i)
    (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d, ‖a i‖) < ‖a d‖)
    (ω : ArrangementCupEvaluation.Cochain X 1)
    (hω : ∀ (σ : ArrangementCupEvaluation.Simplex X 1) (L : C(Delta 1, ℂ)),
      (∀ t, Complex.exp (L t) = f (σ t)) →
      ω σ = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2))) /
          (2 * (Real.pi : ℂ) * Complex.I))
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ω ((T.comp (cubeSimplex n π)).comp (ArrangementCupEvaluation.edge n j)) =
      if d = (π j).succ then 1 else 0 := by
  obtain ⟨L, hL, hinc⟩ := torus_edge_lift n T f a hT d hd π j
  have hv := ArrangementCupEvaluation.normalized_edge_value f ω hω
    ((T.comp (cubeSimplex n π)).comp (ArrangementCupEvaluation.edge n j)) L hL
    (if d = (π j).succ then 1 else 0) (by split_ifs at hinc ⊢ <;> simpa using hinc)
  split_ifs at hv ⊢ <;> simpa using hv

theorem vectorTorus_form {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (α : V →L[ℂ] ℂ) (t : Fin n → ℝ) :
    α (vectorTorus n v r t) = ∑ i, (r i * α (v i)) * phases t i := by
  change α (∑ i, (r i * phases t i) • v i) = _
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem vectorTorus_edge_lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (α : V →L[ℂ] ℂ) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
      ‖r i * α (v i)‖) < ‖r d * α (v d)‖)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = α (((vectorTorus n v r).comp (cubeSimplex n π)).comp
        (ArrangementCupEvaluation.edge n j) t)) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (if d = (π j).succ then 1 else 0) := by
  exact torus_edge_lift n (vectorTorus n v r) ⟨α, α.continuous⟩
    (fun i => r i * α (v i)) (vectorTorus_form n v r α) d hd π j

def formOnComplement {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V)) (α : A → V →L[ℂ] ℂ) (H : A) :
    C({z : V // ∀ K : A, z ∉ K.val}, ℂ) :=
  ⟨fun z => α H z.val, (α H).continuous.comp continuous_subtype_val⟩

theorem complementTorus_edge_lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V))
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (dom : ∀ H : A, ∃ d : Fin (n + 1),
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (H : A) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
      ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = α H
        ((((complementTorus A α hker n v r dom).comp (cubeSimplex n π)).comp
          (ArrangementCupEvaluation.edge n j)) t).val) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (if d = (π j).succ then 1 else 0) := by
  exact torus_edge_lift n (complementTorus A α hker n v r dom) (formOnComplement A α H)
    (fun i => r i * α H (v i)) (vectorTorus_form n v r (α H)) d hd π j

theorem complementTorus_edge_value {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V))
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (dom : ∀ H : A, ∃ d : Fin (n + 1),
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (H : A) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
      ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (ω : ArrangementCupEvaluation.Cochain {z : V // ∀ K : A, z ∉ K.val} 1)
    (hω : ∀ (σ : ArrangementCupEvaluation.Simplex {z : V // ∀ K : A, z ∉ K.val} 1)
      (L : C(Delta 1, ℂ)),
      (∀ t, Complex.exp (L t) = α H (σ t).val) →
      ω σ = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2))) /
          (2 * (Real.pi : ℂ) * Complex.I))
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ω (((complementTorus A α hker n v r dom).comp (cubeSimplex n π)).comp
      (ArrangementCupEvaluation.edge n j)) = if d = (π j).succ then 1 else 0 := by
  exact torus_edge_value n (complementTorus A α hker n v r dom) (formOnComplement A α H)
    (fun i => r i * α H (v i)) (vectorTorus_form n v r (α H)) d hd ω hω π j

-- This corollary uses exactly the accepted normalized cocycle hypothesis.
theorem complementTorus_cocycle_edge_value {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V))
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (dom : ∀ H : A, ∃ d : Fin (n + 1),
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (H : A) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
      ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (ω : Cocycles {z : V // ∀ K : A, z ∉ K.val} 1)
    (hω : increments (formOnComplement A α H) ω)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    ω.val (((complementTorus A α hker n v r dom).comp (cubeSimplex n π)).comp
      (ArrangementCupEvaluation.edge n j)) = if d = (π j).succ then 1 else 0 := by
  exact complementTorus_edge_value A α hker n v r dom H d hd ω.val
    (fun σ L hL => (hω σ).2 L hL) π j

end DominatedLogarithm
