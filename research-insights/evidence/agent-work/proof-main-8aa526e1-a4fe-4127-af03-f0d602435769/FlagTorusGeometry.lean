import RemainingGoals

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
Inspiration: Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
That argument invokes the classical comparison. Here we independently construct
only dominant complement tori and their flag indicators. No comparison theorem,
logarithmic generation, singular evaluation, or independence is an input.
-/
namespace FlagTorusGeometry
open Set

variable {V : Type} [NormedAddCommGroup V] [NormedSpace Complex V]
  [FiniteDimensional Complex V]
  (A : Set (Submodule Complex V)) [Finite A] [ord : LinearOrder A]
  (α : A → V →L[Complex] Complex) (n : Nat) (b : NBCSupport.NBC A n)

abbrev suffix (r : Fin (n + 1)) : Set (Fin n) := {k | r.val ≤ k.val}

noncomputable def flat (r : Fin (n + 1)) : Submodule Complex V :=
  ⨅ k : suffix n r, LinearMap.ker (α (NBCPairingMatrix.tuple A n b k.val)).toLinearMap

lemma flat_last : flat A α n b (Fin.last n) = ⊤ := by
  apply top_unique
  intro x hx
  apply (Submodule.mem_iInf _).mpr
  intro k
  have := k.property
  have := k.val.isLt
  simp only [suffix, Set.mem_ofPred_eq, Fin.val_last] at *
  omega

lemma flat_mono {r s : Fin (n + 1)} (hrs : r ≤ s) :
    flat A α n b r ≤ flat A α n b s := by
  intro x hx
  apply (Submodule.mem_iInf _).mpr
  intro k
  exact ((Submodule.mem_iInf _).mp hx) ⟨k.val, Nat.le_trans (show r.val ≤ s.val from hrs) k.property⟩

-- The pinned mathlib theorem is the finite-dimensional double-annihilator
-- argument specialized to an intersection of kernels, including empty suffixes.
lemma vanishing_iff_closure (r : Fin (n + 1)) (H : A) :
    flat A α n b r ≤ LinearMap.ker (α H).toLinearMap ↔
      H ∈ (ArrangementBridge.M A α).closure
        ((NBCPairingMatrix.tuple A n b) '' suffix n r) := by
  rw [NormalMatroidBridge.mem_closure]
  have hrange :
      Set.range (fun k : suffix n r => (α (NBCPairingMatrix.tuple A n b k.val)).toLinearMap) =
      (ArrangementBridge.covector A α) '' (NBCPairingMatrix.tuple A n b '' suffix n r) := by
    ext f
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k.val, k.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  constructor
  · intro h
    have hm := FiniteDimensional.mem_span_of_iInf_ker_le_ker h
    rwa [hrange] at hm
  · intro h x hx
    have heval :
        Submodule.span Complex ((ArrangementBridge.covector A α) ''
          (NBCPairingMatrix.tuple A n b '' suffix n r)) ≤
          LinearMap.ker (Module.Dual.eval Complex V x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ((Submodule.mem_iInf _).mp hx) ⟨k, hk⟩
    exact heval h

-- The theorem proves exactly the supplied internal goal, without new inputs.
theorem flagTorusData : RemainingGoals.FlagTorusData := by
  classical
  intro V _ _ _ A _ ord hcodim α hker n b
  obtain ⟨v, ε, hv, hε, hε1, hdom⟩ :=
    MeridianChains.flag_vectors_and_radii V A hcodim α hker n
      (flat A α n b) (flat_last A α n b)
  choose d hd hbefore hdominates using hdom
  have hz (r : Fin (n + 1)) (H : A) :
      α H (v r) = 0 ↔ flat A α n b r ≤ LinearMap.ker (α H).toLinearMap := by
    constructor
    · intro hr x hx
      change α H x = 0
      by_contra hn
      exact (hv r).2 H ⟨x, hx, hn⟩ hr
    · intro h
      exact h (hv r).1
  refine ⟨v, fun i => (ε : Complex) ^ i.val, d, hdominates, ?_⟩
  intro i H
  have hi : suffix n i.castSucc = {k : Fin n | i ≤ k} := by
    ext k
    rfl
  have his : suffix n i.succ = {k : Fin n | i < k} := by
    ext k
    simp only [suffix, Set.mem_ofPred_eq, Fin.val_succ, Fin.lt_def]
    omega
  rw [← hi, ← his, ← vanishing_iff_closure A α n b i.castSucc H,
    ← vanishing_iff_closure A α n b i.succ H, ← hz, ← hz]
  constructor
  · intro he
    refine ⟨hbefore H i.castSucc ?_, ?_⟩
    · rw [he]
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    · simpa only [he] using hd H
  · rintro ⟨hzero, hnzero⟩
    have hgt : i.castSucc < d H := by
      by_contra hn
      have hle : d H ≤ i.castSucc := le_of_not_gt hn
      have hh := (hz (d H) H).mpr
        (le_trans (flat_mono A α n b hle) ((hz i.castSucc H).mp hzero))
      exact hd H hh
    have hle : d H ≤ i.succ := by
      by_contra hn
      exact hnzero (hbefore H i.succ (lt_of_not_ge hn))
    apply Fin.ext
    have := hgt
    have := hle
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at *
    omega

#print axioms flagTorusData
end FlagTorusGeometry

namespace FlagTorusGeometry
open Set
variable {V : Type} [NormedAddCommGroup V] [NormedSpace Complex V]
  [FiniteDimensional Complex V]
  (A : Set (Submodule Complex V)) [Finite A] [ord : LinearOrder A]
  (α : A → V →L[Complex] Complex) (n : Nat) (b : NBCSupport.NBC A n)

/-- A reusable geometric package; no singular-cycle or evaluation field. -/
structure Data where
  v : Fin (n + 1) → V
  r : Fin (n + 1) → Complex
  d : A → Fin (n + 1)
  dominance : ∀ H : A,
    (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase (d H),
      ‖r i * α H (v i)‖) < ‖r (d H) * α H (v (d H))‖
  layer : ∀ (i : Fin n) (H : A), d H = i.succ ↔
    H ∈ (ArrangementBridge.M A α).closure
      ((NBCPairingMatrix.tuple A n b) '' {k : Fin n | i ≤ k}) ∧
    H ∉ (ArrangementBridge.M A α).closure
      ((NBCPairingMatrix.tuple A n b) '' {k : Fin n | i < k})

noncomputable def data
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) :
    Data A α n b :=
  Classical.choice (by
    obtain ⟨v, r, d, hdom, hlayer⟩ := flagTorusData V A hcodim α hker n b
    exact ⟨⟨v, r, d, hdom, hlayer⟩⟩)

variable {A α n b}

noncomputable def torus (D : Data A α n b)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) :
    ContinuousMap (Fin n → Real) {z : V // ∀ H : A, z ∉ H.val} :=
  MeridianChains.complementTorus A α hker n D.v D.r
    (fun H => ⟨D.d H, D.dominance H⟩)

theorem torus_faces (D : Data A α n b)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val)
    (j : Fin n) (t : Fin n → Real) :
    torus D hker (Function.update t j 0) = torus D hker (Function.update t j 1) :=
  MeridianChains.complementTorus_faces A α hker n D.v D.r
    (fun H => ⟨D.d H, D.dominance H⟩) j t

noncomputable def indicator (D : Data A α n b) (c : NBCSupport.NBC A n) :
    Matrix (Fin n) (Fin n) Complex := by
  classical
  exact Matrix.of fun i j => if D.d (NBCPairingMatrix.tuple A n c j) = i.succ then 1 else 0

theorem indicator_eq_flagMatrix (D : Data A α n b) (c : NBCSupport.NBC A n) :
    indicator D c = NBCFlagSeparation.flagMatrix (ArrangementBridge.M A α)
      (NBCPairingMatrix.tuple A n b) (NBCPairingMatrix.tuple A n c) := by
  classical
  ext i j
  simp only [indicator, NBCFlagSeparation.flagMatrix, Matrix.of_apply, D.layer]

variable (A α n)

-- This determinant concerns actual selected torus-coordinate indicators.
-- Realization by singular cycles and logarithm-lift evaluation are separate.
theorem indicator_determinant_one
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val)
    (D : ∀ b : NBCSupport.NBC A n, Data A α n b) :
    letI := Fintype.ofFinite (NBCSupport.NBC A n)
    letI := Classical.decEq (NBCSupport.NBC A n)
    (Matrix.of (fun b c : NBCSupport.NBC A n => (indicator (D b) c).det)).det = 1 := by
  classical
  letI := Fintype.ofFinite (NBCSupport.NBC A n)
  simp_rw [indicator_eq_flagMatrix]
  exact NBCPairingMatrix.determinant_one A α hker n

-- Explicitly combines the unconditional data construction with the determinant.
theorem geometric_indicator_determinant_one
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) :
    letI := Fintype.ofFinite (NBCSupport.NBC A n)
    letI := Classical.decEq (NBCSupport.NBC A n)
    (Matrix.of (fun b c : NBCSupport.NBC A n =>
      (indicator (data A α n b hcodim hker) c).det)).det = 1 := by
  exact indicator_determinant_one A α n hker (fun b => data A α n b hcodim hker)

#print axioms vanishing_iff_closure
#print axioms data
#print axioms torus
#print axioms torus_faces
#print axioms indicator_eq_flagMatrix
#print axioms indicator_determinant_one
#print axioms geometric_indicator_determinant_one
end FlagTorusGeometry
