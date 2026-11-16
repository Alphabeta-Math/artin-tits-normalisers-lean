import Mathlib
import ResearchProofs.SingularComplexCupAlgebra
import ResearchProofs.NormalizedLogarithmicSingularCocycles

/- Local proof blocks for Research insight 01, numbered argument 2 and
D-cohomology-basics. These operate on arbitrary continuous singular simplices.
They do not assert that arrangement-flag cycles or their evaluations exist. -/
noncomputable section

namespace ArrangementCupEvaluation

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := C(Delta n, X)
abbrev Cochain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n → ℂ
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℂ

def face (n : ℕ) (i : Fin (n + 2)) : C(Delta n, Delta (n + 1)) :=
  ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩

def differential {X : Type} [TopologicalSpace X] (n : ℕ) :
    Cochain X n →ₗ[ℂ] Cochain X (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : ℂ) ^ i.val * c (σ.comp (face n i))
  map_add' c b := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, RingHom.id_apply]

abbrev Z (X : Type) [TopologicalSpace X] (n : ℕ) := LinearMap.ker (differential (X := X) n)

def boundaries (X : Type) [TopologicalSpace X] : (n : ℕ) → Submodule ℂ (Z X n)
  | 0 => ⊥
  | n + 1 => Submodule.comap (Z X (n + 1)).subtype
      (LinearMap.range (differential (X := X) n))

noncomputable def evaluate {X : Type} [TopologicalSpace X] (n : ℕ) :
    Chain X n →ₗ[ℂ] (Cochain X n →ₗ[ℂ] ℂ) :=
  Finsupp.linearCombination ℂ (fun σ => LinearMap.proj σ)

noncomputable def chainBoundary {X : Type} [TopologicalSpace X] (n : ℕ) :
    Chain X (n + 1) →ₗ[ℂ] Chain X n :=
  Finsupp.linearCombination ℂ (fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℂ) ^ i.val) • Finsupp.single (σ.comp (face n i)) 1)

theorem evaluate_boundary {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Chain X (n + 1)) (c : Cochain X n) :
    evaluate n (chainBoundary n z) c = evaluate (n + 1) z (differential n c) := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw]
  | single σ a =>
    simp [chainBoundary, evaluate, Finsupp.linearCombination_single, differential,
      map_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

-- This is the usual finite singular-chain cycle condition, not an assumed
-- cohomology nondegeneracy property.
def IsCycle {X : Type} [TopologicalSpace X] : (n : ℕ) → Chain X n → Prop
  | 0, _ => True
  | n + 1, z => chainBoundary n z = 0

theorem evaluate_boundaries {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Chain X n) (hz : IsCycle n z) (c : Z X n)
    (hc : c ∈ boundaries X n) : evaluate n z c.val = 0 := by
  cases n with
  | zero =>
    have h : c = 0 := by simpa [boundaries] using hc
    simp [h]
  | succ n =>
    obtain ⟨b, hb⟩ := hc
    change differential n b = c.val at hb
    rw [← hb, ← evaluate_boundary]
    change chainBoundary n z = 0 at hz
    simp [hz]

noncomputable def cycleFunctional {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Chain X n) : Z X n →ₗ[ℂ] ℂ :=
  (evaluate n z).comp (Z X n).subtype

-- Descent to the actual degree quotient follows from the proved annihilation.
noncomputable def quotientEvaluation {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Chain X n) (hz : IsCycle n z) :
    (Z X n ⧸ boundaries X n) →ₗ[ℂ] ℂ :=
  (boundaries X n).liftQ (cycleFunctional n z) (by
    intro c hc
    exact evaluate_boundaries n z hz c hc)

-- Work only on range(cl n); surjectivity onto all of B is unnecessary.
noncomputable def rangeEvaluation {X B : Type} [TopologicalSpace X]
    [AddCommGroup B] [Module ℂ B] (n : ℕ)
    (cl : Z X n →ₗ[ℂ] B) (hker : cl.ker = boundaries X n)
    (z : Chain X n) (hz : IsCycle n z) : cl.range →ₗ[ℂ] ℂ :=
  ((cl.ker).liftQ (cycleFunctional n z) (by
    intro c hc
    exact evaluate_boundaries n z hz c (by simpa [hker] using hc))).comp
      cl.quotKerEquivRange.symm.toLinearMap

theorem rangeEvaluation_apply {X B : Type} [TopologicalSpace X]
    [AddCommGroup B] [Module ℂ B] (n : ℕ)
    (cl : Z X n →ₗ[ℂ] B) (hker : cl.ker = boundaries X n)
    (z : Chain X n) (hz : IsCycle n z) (c : Z X n) :
    rangeEvaluation n cl hker z hz ⟨cl c, ⟨c, rfl⟩⟩ = evaluate n z c.val := by
  have he : cl.quotKerEquivRange.symm ⟨cl c, ⟨c, rfl⟩⟩ = (cl.ker).mkQ c :=
    cl.quotKerEquivRange.symm_apply_apply ((cl.ker).mkQ c)
  simp only [rangeEvaluation, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [he]
  rfl

-- No choice of canonical cohomology algebra is made in this statement.
theorem finite_pairing_independent {X B ι : Type} [TopologicalSpace X]
    [AddCommGroup B] [Module ℂ B] [Fintype ι] [DecidableEq ι]
    (n : ℕ) (cl : Z X n →ₗ[ℂ] B) (hker : cl.ker = boundaries X n)
    (v : ι → B) (c : ι → Z X n) (hc : ∀ j, cl (c j) = v j)
    (z : ι → Chain X n) (hz : ∀ i, IsCycle n (z i))
    (hdet : Matrix.det (fun i j => evaluate n (z i) (c j).val) ≠ 0) :
    LinearIndependent ℂ v := by
  classical
  let ev : cl.range →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi (fun i => rangeEvaluation n cl hker (z i) (hz i))
  let vr : ι → cl.range := fun j => ⟨cl (c j), ⟨c j, rfl⟩⟩
  have heval : (fun j => ev (vr j)) =
      Matrix.col (fun i j => evaluate n (z i) (c j).val) := by
    funext j i
    exact rangeEvaluation_apply n cl hker (z i) (hz i) (c j)
  have hli : LinearIndependent ℂ vr :=
    LinearIndependent.of_comp ev (by
      change LinearIndependent ℂ (fun j => ev (vr j))
      rw [heval]
      exact Matrix.linearIndependent_cols_of_det_ne_zero hdet)
  have hout := hli.map' cl.range.subtype (by simp)
  change LinearIndependent ℂ (fun j => cl (c j)) at hout
  simpa only [hc] using hout

-- This form does not need finiteness of the index; only finite relations occur.
theorem kronecker_pairing_independent {X B ι : Type} [TopologicalSpace X]
    [AddCommGroup B] [Module ℂ B] [DecidableEq ι] (n : ℕ)
    (cl : Z X n →ₗ[ℂ] B) (hker : cl.ker = boundaries X n)
    (v : ι → B) (c : ι → Z X n) (hc : ∀ j, cl (c j) = v j)
    (z : ι → Chain X n) (hz : ∀ i, IsCycle n (z i))
    (hp : ∀ i j, evaluate n (z i) (c j).val = if i = j then 1 else 0) :
    LinearIndependent ℂ v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s g h i hi
  let a : Z X n := ∑ j ∈ s, g j • c j
  have ha : cl a = 0 := by simpa [a, hc] using h
  have hb : a ∈ boundaries X n := by
    rw [← hker]
    exact ha
  have he := evaluate_boundaries n (z i) (hz i) a hb
  change cycleFunctional n (z i) a = 0 at he
  simpa [a, map_sum, map_smul, cycleFunctional, LinearMap.comp_apply,
    hp, Finset.sum_ite_eq', hi] using he

def front (p q : ℕ) : C(Delta p, Delta (p + q)) :=
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) =>
      (⟨i.val, by omega⟩ : Fin (p + q + 1))),
    Convexity.StdSimplex.continuous_map ℝ _⟩

def back (p q : ℕ) : C(Delta q, Delta (p + q)) :=
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) =>
      (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
    Convexity.StdSimplex.continuous_map ℝ _⟩

def cup {X : Type} [TopologicalSpace X] (p q : ℕ)
    (c : Cochain X p) (b : Cochain X q) : Cochain X (p + q) :=
  fun σ => c (σ.comp (front p q)) * b (σ.comp (back p q))

-- The order is the vertex order 0,1,...,n; no shuffle signs are inserted here.
def edge (n : ℕ) (i : Fin n) : C(Delta 1, Delta n) :=
  ⟨Convexity.StdSimplex.map (fun j : Fin 2 =>
      (⟨i.val + j.val, by omega⟩ : Fin (n + 1))),
    Convexity.StdSimplex.continuous_map ℝ _⟩

def word {X : Type} [TopologicalSpace X] :
    (n : ℕ) → (Fin n → Cochain X 1) → Cochain X n
  | 0, _ => fun _ => 1
  | n + 1, f => cup n 1 (word n (fun i => f i.castSucc)) (f (Fin.last n))

theorem front_edge (n : ℕ) (i : Fin n) :
    (front n 1).comp (edge n i) = edge (n + 1) i.castSucc := by
  ext x : 1
  change Convexity.StdSimplex.map _ (Convexity.StdSimplex.map _ x) = _
  rw [Convexity.StdSimplex.map_map]
  rfl

theorem back_last_edge (n : ℕ) : back n 1 = edge (n + 1) (Fin.last n) := by
  rfl

theorem word_edges {X : Type} [TopologicalSpace X] (n : ℕ)
    (f : Fin n → Cochain X 1) (σ : Simplex X n) :
    word n f σ = ∏ i, f i (σ.comp (edge n i)) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word, cup, ih, Fin.prod_univ_castSucc, back_last_edge]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    rw [ContinuousMap.comp_assoc, front_edge]

-- Every word is represented in the arbitrary supplied B, with this exact
-- ordered front/back cochain and with the supplied constant cocycle at n=0.
theorem word_representative {X B : Type} [TopologicalSpace X]
    [Ring B] [Algebra ℂ B]
    (cl : (n : ℕ) → Z X n →ₗ[ℂ] B)
    (hu : ∃ u : Z X 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1)
    (hmul : ∀ (p q : ℕ) (c : Z X p) (b : Z X q),
      ∃ r : Z X (p + q), r.val = cup p q c.val b.val ∧
        cl (p + q) r = cl p c * cl q b)
    (n : ℕ) (f : Fin n → Z X 1) :
    ∃ r : Z X n, r.val = word n (fun i => (f i).val) ∧
      cl n r = (List.ofFn (fun i => cl 1 (f i))).prod := by
  induction n with
  | zero =>
    obtain ⟨u, hu, hcl⟩ := hu
    exact ⟨u, funext hu, by simpa using hcl⟩
  | succ n ih =>
    obtain ⟨a, ha, hca⟩ := ih (fun i => f i.castSucc)
    obtain ⟨r, hr, hcr⟩ := hmul n 1 a (f (Fin.last n))
    refine ⟨r, ?_, ?_⟩
    · simpa [word, ha] using hr
    · rw [List.ofFn_succ', List.prod_concat]
      rw [hcr, hca]

theorem word_representative_list {X B A : Type} [TopologicalSpace X]
    [Ring B] [Algebra ℂ B]
    (cl : (n : ℕ) → Z X n →ₗ[ℂ] B)
    (hu : ∃ u : Z X 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1)
    (hmul : ∀ (p q : ℕ) (c : Z X p) (b : Z X q),
      ∃ r : Z X (p + q), r.val = cup p q c.val b.val ∧
        cl (p + q) r = cl p c * cl q b)
    (ω : A → Z X 1) (hs : List A) :
    ∃ r : Z X hs.length,
      r.val = word hs.length (fun i => (ω hs[i.val]).val) ∧
      cl hs.length r = (hs.map (fun H => cl 1 (ω H))).prod := by
  obtain ⟨r, hr, hcl⟩ :=
    word_representative cl hu hmul hs.length (fun i => ω hs[i.val])
  refine ⟨r, hr, ?_⟩
  have hl : List.ofFn (fun i : Fin hs.length => cl 1 (ω hs[i.val])) =
      hs.map (fun H => cl 1 (ω H)) :=
    List.ofFn_getElem_eq_map hs (fun H => cl 1 (ω H))
  exact hcl.trans (congrArg List.prod hl)

-- The alternating sum uses the same permutation convention as Matrix.det.
-- Geometric input here is explicit simplex edge evaluations, not a claim of
-- nondegenerate pairing. Constructing flag simplices and proving these values
-- and the cycle equation remains separate.
theorem permutation_simplex_evaluation {X : Type} [TopologicalSpace X]
    (n : ℕ) (f : Fin n → Cochain X 1)
    (σ : Equiv.Perm (Fin n) → Simplex X n)
    (W : Matrix (Fin n) (Fin n) ℂ)
    (hedge : ∀ τ j, f j ((σ τ).comp (edge n j)) = W (τ j) j) :
    evaluate n (∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • Finsupp.single (σ τ) 1)
      (word n f) = W.det := by
  classical
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    evaluate, Finsupp.linearCombination_single, one_smul,
    LinearMap.proj_apply, smul_eq_mul, word_edges, hedge]
  rw [Matrix.det_apply']

-- The denominator is proved nonzero, including its complex cast.
theorem normalization_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

-- This uses precisely the accepted increment characterization, with a
-- continuous logarithm on an arbitrary singular edge, not integration of a
-- differential form along a nonsmooth map.
theorem normalized_edge_value {X : Type} [TopologicalSpace X]
    (f : C(X, ℂ)) (ω : Cochain X 1)
    (hω : ∀ (σ : Simplex X 1) (L : C(Delta 1, ℂ)),
      (∀ t, Complex.exp (L t) = f (σ t)) →
      ω σ = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2))) /
          (2 * (Real.pi : ℂ) * Complex.I))
    (σ : Simplex X 1) (L : C(Delta 1, ℂ))
    (hL : ∀ t, Complex.exp (L t) = f (σ t))
    (w : ℤ)
    (hw : L (Convexity.StdSimplex.single (1 : Fin 2)) -
      L (Convexity.StdSimplex.single (0 : Fin 2)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (w : ℂ)) : ω σ = (w : ℂ) := by
  rw [hω σ L hL, hw]
  exact mul_div_cancel_left₀ (w : ℂ) normalization_ne_zero

theorem normalized_permutation_evaluation {X : Type} [TopologicalSpace X]
    (n : ℕ) (f : Fin n → C(X, ℂ)) (ω : Fin n → Cochain X 1)
    (hω : ∀ j (σ : Simplex X 1) (L : C(Delta 1, ℂ)),
      (∀ t, Complex.exp (L t) = f j (σ t)) →
      ω j σ = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2))) /
          (2 * (Real.pi : ℂ) * Complex.I))
    (σ : Equiv.Perm (Fin n) → Simplex X n)
    (L : Equiv.Perm (Fin n) → Fin n → C(Delta 1, ℂ))
    (W : Matrix (Fin n) (Fin n) ℤ)
    (hL : ∀ τ j t, Complex.exp (L τ j t) =
      f j (((σ τ).comp (edge n j)) t))
    (hw : ∀ τ j,
      L τ j (Convexity.StdSimplex.single (1 : Fin 2)) -
        L τ j (Convexity.StdSimplex.single (0 : Fin 2)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (W (τ j) j : ℂ)) :
    evaluate n (∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) • Finsupp.single (σ τ) 1)
      (word n ω) = Matrix.det (fun i j => (W i j : ℂ)) := by
  apply permutation_simplex_evaluation
  intro τ j
  exact normalized_edge_value (f j) (ω j) (hω j)
    ((σ τ).comp (edge n j)) (L τ j) (hL τ j) (W (τ j) j) (hw τ j)

theorem empty_word_value {X : Type} [TopologicalSpace X]
    (σ : Simplex X 0) (f : Fin 0 → Cochain X 1) :
    IsCycle 0 (Finsupp.single σ (1 : ℂ)) ∧
      evaluate 0 (Finsupp.single σ (1 : ℂ)) (word 0 f) = 1 := by
  constructor
  · trivial
  · simp [evaluate, word]

-- Complete arbitrary-model integration, conditional only as a helper on
-- actual cycles and their computed determinant. It is not a replacement
-- endpoint for ArrangementNBCSingularIndependence.
theorem singular_word_pairing_independent {X B ι : Type}
    [TopologicalSpace X] [Ring B] [Algebra ℂ B] [Fintype ι] [DecidableEq ι]
    (cl : (n : ℕ) → Z X n →ₗ[ℂ] B)
    (hker : ∀ n, (cl n).ker = boundaries X n)
    (hu : ∃ u : Z X 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1)
    (hmul : ∀ (p q : ℕ) (c : Z X p) (b : Z X q),
      ∃ r : Z X (p + q), r.val = cup p q c.val b.val ∧
        cl (p + q) r = cl p c * cl q b)
    (n : ℕ) (f : ι → Fin n → Z X 1)
    (z : ι → Chain X n) (hz : ∀ i, IsCycle n (z i))
    (hdet : Matrix.det (fun i j =>
      evaluate n (z i) (word n (fun k => (f j k).val))) ≠ 0) :
    LinearIndependent ℂ (fun j => (List.ofFn (fun k => cl 1 (f j k))).prod) := by
  classical
  choose c hword hclass using fun j => word_representative cl hu hmul n (f j)
  apply finite_pairing_independent n (cl n) (hker n) _ c hclass z hz
  simpa only [hword] using hdet

#print axioms ArrangementCupEvaluation.evaluate_boundary
#print axioms ArrangementCupEvaluation.evaluate_boundaries
#print axioms ArrangementCupEvaluation.quotientEvaluation
#print axioms ArrangementCupEvaluation.rangeEvaluation_apply
#print axioms ArrangementCupEvaluation.word_edges
#print axioms ArrangementCupEvaluation.word_representative
#print axioms ArrangementCupEvaluation.word_representative_list
#print axioms ArrangementCupEvaluation.permutation_simplex_evaluation
#print axioms ArrangementCupEvaluation.normalized_edge_value
#print axioms ArrangementCupEvaluation.normalized_permutation_evaluation
#print axioms ArrangementCupEvaluation.empty_word_value
#print axioms ArrangementCupEvaluation.singular_word_pairing_independent
#print axioms ArrangementCupEvaluation.kronecker_pairing_independent
end ArrangementCupEvaluation
