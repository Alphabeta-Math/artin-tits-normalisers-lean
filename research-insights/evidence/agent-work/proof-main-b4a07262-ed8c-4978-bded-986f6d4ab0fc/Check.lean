import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option autoImplicit false
/- Internal partial work for FiniteArrangementInvariantChainGoodCover.
The accepted parent is still pending the two substantial geometry suppliers
requested in proposal.json. None of the lemmas below asserts that parent.
All declarations below were compiled with the four configured imports,
Lean 4.36.0-rc2, autoImplicit=false and --trust=0. Their axiom audits contain
only propext, Classical.choice and Quot.sound.

Numbered source arguments:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-natural-salvetti-cover
  steps 1.1, 2.1, 3.1 (construction, geometry, naturality).
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-invariant-facet-points
  steps 1.1--2.1 (finite convex averaging).
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-pair-stabilizers
  steps 1.1--2.1 (freeness adapter).
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-disjoint-cover-translates
  steps 1.1--3.1 (finite cyclic order argument).

Source search: searched the actual imported ArtinDeligne and theorems13-14
source trees and pinned mathlib for general finite-arrangement Salvetti
covers. Their Coxeter-specific results do not supply the geometry required
here. GitHub repository search Salvetti+Lean returned zero repositories.
Pinned mathlib Convex/Combination.lean and Order/Iterate.lean were fetched
from GitHub and matched the local sources byte for byte. Only the meaningful
finite convex-combination input is recorded as an external proof; all other
support below is locally authored or uses routine pinned-base declarations.
Paris's cited Claims 1--7 and 9--15 are motivation for the missing geometry,
not axioms or assumed Lean dependencies. The requested supplier must prove
their finite-arrangement specialization, including zero dimension and A=empty.
-/
namespace FiniteArrangementCover

/- Internal definitions for the accepted sign-fiber endpoint. These introduce
no mathematical premises. Paris's omega(F) is the union of all Delta chains
starting at F (portal Natural finite Salvetti good covers, step 1.1). -/
noncomputable def sign (t : Real) : Int := if t < 0 then -1 else if t = 0 then 0 else 1

def Facet {E : Type} [AddCommGroup E] [Module Real E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (F : Set E) : Prop :=
  ∃ x : E, F = {y : E | ∀ H, sign (l H y) = sign (l H x)}

def Chamber {E : Type} [AddCommGroup E] [Module Real E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (C : Set E) : Prop := Facet l C ∧ ∀ x ∈ C, ∀ H, l H x ≠ 0

def Localized {E : Type} [AddCommGroup E] [Module Real E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (F C : Set E) : Set E :=
  {x | ∀ H, (∀ y ∈ F, l H y = 0) → ∀ y ∈ C, sign (l H x) = sign (l H y)}

abbrev Pair {E : Type} [AddCommGroup E] [Module Real E] [TopologicalSpace E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real) :=
  {p : Set E × Set E // Facet l p.1 ∧ Chamber l p.2 ∧ p.1 ⊆ closure p.2}

def Rel {E : Type} [AddCommGroup E] [Module Real E] [TopologicalSpace E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (p q : Pair l) : Prop :=
  p.val.1 ⊆ closure q.val.1 ∧ Localized l p.val.1 p.val.2 ⊆ Localized l q.val.1 q.val.2

abbrev Complement (E : Type) [AddCommGroup E] [Module Real E]
    (A : Finset (Submodule Real E)) :=
  {z : E × E // ∀ H : {H : Submodule Real E // H ∈ A},
    z.1 ∉ H.val ∨ z.2 ∉ H.val}

noncomputable def Omega {E : Type} [AddCommGroup E] [Module Real E] [TopologicalSpace E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (x : Set E → E) (F : Set E) : Set E :=
  {z | ∃ (n : Nat) (fs : Fin (n + 1) → Set E),
    fs 0 = F ∧ (∀ i, Facet l (fs i)) ∧
    (∀ i j, i < j → fs i ≠ fs j ∧ fs i ⊆ closure (fs j)) ∧
    ∃ y ∈ F, ∃ t : Fin n → Real, (∀ i, 0 < t i) ∧
      z = y + ∑ i, t i • x (fs i.succ)}

noncomputable def Member {E : Type} [AddCommGroup E] [Module Real E] [TopologicalSpace E]
    {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (x : Set E → E) (p : Pair l) : Set (Complement E A) :=
  {z | z.val.1 ∈ Omega l x p.val.1 ∧ z.val.2 ∈ Localized l p.val.1 p.val.2}

/- Disjoint-cover-translates step 2.1: finiteness of G is sufficient; no
finiteness of the poset and no reflection-group hypothesis are used here.
The induction below is the finite cyclic order argument from that step. -/
theorem comparable_smul_eq {G Q : Type*} [Group G] [Finite G]
    [PartialOrder Q] [MulAction G Q]
    (hmono : ∀ g : G, Monotone (fun p : Q => g • p))
    (g : G) (p : Q) (hcomp : p ≤ g • p ∨ g • p ≤ p) : g • p = p := by
  have forward (a : G) (ha : p ≤ a • p) : a • p = p := by
    obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
    have step : ∀ k : Nat, p ≤ a ^ k • p := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          p ≤ a • p := ha
          _ ≤ a • (a ^ k • p) := hmono a ih
          _ = a ^ (k + 1) • p := by rw [pow_succ', mul_smul]
    have hback : a • p ≤ p := by
      have h := hmono a (step (n - 1))
      have heq : a * a ^ (n - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hn, hpow]
      simpa only [← mul_smul, heq, one_smul] using h
    exact le_antisymm hback ha
  rcases hcomp with h | h
  · exact forward g h
  · have hi : p ≤ g⁻¹ • p := by
      simpa only [inv_smul_smul] using hmono g⁻¹ h
    have hf := forward g⁻¹ hi
    have := congrArg (fun q : Q => g • q) hf
    simpa only [smul_inv_smul] using this.symm

/- Disjoint-cover-translates steps 1.1--3.1. The exact finite-chain
criterion supplies the comparability premise for {p,gp}, including p=gp. -/
theorem disjoint_of_chain_cover {G Q X : Type*} [Group G] [Finite G]
    [PartialOrder Q] [MulAction G Q] [MulAction G X]
    (hmono : ∀ g : G, Monotone (fun p : Q => g • p))
    (hfree : ∀ (g : G) (p : Q), g • p = p → g = 1)
    (U : Q → Set X)
    (heq : ∀ (g : G) (p : Q), (fun x : X => g • x) '' U p = U (g • p))
    (hchain : ∀ (p q : Q), (U p ∩ U q).Nonempty → p ≤ q ∨ q ≤ p)
    (p : Q) (g : G) (hg : g ≠ 1) :
    Disjoint (U p) ((fun x : X => g • x) '' U p) := by
  rw [heq]
  apply Set.disjoint_left.mpr
  intro z hz hgz
  have hfix := comparable_smul_eq hmono g p (hchain p (g • p) ⟨z, hz, hgz⟩)
  exact hg (hfree g p hfix)

/- Routine but important action adapter for portal step 3.1. Kernel
permutation suffices: preserving the forms literally is never assumed. -/
def diagonalAction {E G : Type} [AddCommGroup E] [Module Real E]
    [Group G] [MulAction G E] (A : Finset (Submodule Real E))
    (hA : ∀ (g : G) (H : {H : Submodule Real E // H ∈ A}),
      ∃ H' : {H : Submodule Real E // H ∈ A},
        (H'.val : Set E) = (fun x : E => g • x) '' (H.val : Set E)) :
    MulAction G (Complement E A) where
  smul g z := ⟨(g • z.val.1, g • z.val.2), by
    intro H
    obtain ⟨K, hK⟩ := hA g⁻¹ H
    have transport (v : E) (hv : g • v ∈ H.val) : v ∈ K.val := by
      change v ∈ (K.val : Set E)
      rw [hK]
      exact ⟨g • v, hv, inv_smul_smul g v⟩
    rcases z.property K with h | h
    · exact Or.inl (fun hv => h (transport _ hv))
    · exact Or.inr (fun hv => h (transport _ hv))⟩
  one_smul z := by
    apply Subtype.ext
    change ((1 : G) • z.val.1, (1 : G) • z.val.2) = z.val
    simp only [one_smul]
  mul_smul g h z := by
    apply Subtype.ext
    change ((g * h) • z.val.1, (g * h) • z.val.2) =
      (g • (h • z.val.1), g • (h • z.val.2))
    simp only [mul_smul]

theorem diagonal_continuous {E G : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E] [Group G] [MulAction G E]
    (hlin : ∀ g : G, IsLinearMap Real (fun x : E => g • x))
    (A : Finset (Submodule Real E))
    (hA : ∀ (g : G) (H : {H : Submodule Real E // H ∈ A}),
      ∃ H' : {H : Submodule Real E // H ∈ A},
        (H'.val : Set E) = (fun x : E => g • x) '' (H.val : Set E)) :
    letI : TopologicalSpace G := ⊥
    letI : MulAction G (Complement E A) := diagonalAction A hA
    ContinuousSMul G (Complement E A) := by
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  letI : MulAction G (Complement E A) := diagonalAction A hA
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  have hc : Continuous (fun x : E => g • x) := (hlin g).mk'.continuous_of_finiteDimensional
  exact (hc.comp continuous_subtype_val.fst |>.prodMk
    (hc.comp continuous_subtype_val.snd)).subtype_mk _

/- Pair-stabilizers steps 1.1--2.1, with a useful departure: an equivariant
choice in the full chamber C suffices. If gp=p, its chosen chamber point v
is fixed. Since every defining form is nonzero at v, (v,v) is a point of M.
This avoids a second averaging construction in the localized cone C_F.
No stronger freeness assumption is used. The choice is an explicit premise
of this internal adapter, to be supplied by convex equivariant selection. -/
theorem pair_free_of_chamber_choice {E G : Type}
    [NormedAddCommGroup E] [NormedSpace Real E]
    [Group G] [MulAction G E] {A : Finset (Submodule Real E)}
    (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real)
    (hform : ∀ H, l H ≠ 0 ∧ LinearMap.ker (l H) = H.val)
    (hfree : ∀ (g : G) (z : Complement E A),
      g • z.val.1 = z.val.1 → g • z.val.2 = z.val.2 → g = 1)
    [MulAction G (Pair l)]
    (x : Pair l → E) (hx : ∀ p, x p ∈ p.val.2)
    (hequiv : ∀ (g : G) (p : Pair l), x (g • p) = g • x p) :
    ∀ (g : G) (p : Pair l), g • p = p → g = 1 := by
  intro g p hp
  have hn (H : {H : Submodule Real E // H ∈ A}) : x p ∉ H.val := by
    intro hm
    have hk : x p ∈ LinearMap.ker (l H) := by rwa [(hform H).2]
    exact p.property.2.1.2 (x p) (hx p) H (LinearMap.mem_ker.mp hk)
  let z : Complement E A := ⟨(x p, x p), fun H => Or.inl (hn H)⟩
  have hfix : g • x p = x p := by rw [← hequiv g p, hp]
  exact hfree g z hfix hfix

/- Invariant-facet-points steps 1.1--2.1. A departure that packages both
steps without orbit representatives: start with arbitrary v(t) in D(t),
then average g^{-1} v(gt) over all of G. Every summand lies in D(t), and
right multiplication reindexes the average to prove equivariance. No
compactness or closedness of D(t) is required. Convex.sum_mem is the finite
convex-combination theorem in the pinned mathlib base. -/
theorem convex_equivariant_choice {E G T : Type*}
    [AddCommGroup E] [Module Real E] [Group G] [Finite G]
    [MulAction G E] [MulAction G T]
    (hlin : ∀ g : G, IsLinearMap Real (fun x : E => g • x))
    (D : T → Set E) (hne : ∀ t, (D t).Nonempty)
    (hconv : ∀ t, Convex Real (D t))
    (hD : ∀ (g : G) (t : T), D (g • t) = (fun x : E => g • x) '' D t) :
    ∃ x : T → E, (∀ t, x t ∈ D t) ∧
      ∀ (g : G) (t : T), x (g • t) = g • x t := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  choose v hv using hne
  let c : Real := (Fintype.card G : Real)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hsum : ∑ _g : G, c = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))
  let x : T → E := fun t => ∑ g : G, c • (g⁻¹ • v (g • t))
  refine ⟨x, ?_, ?_⟩
  · intro t
    apply (hconv t).sum_mem (fun _ _ => hc) hsum
    intro g _
    have hm : g⁻¹ • v (g • t) ∈ D (g⁻¹ • (g • t)) := by
      rw [hD]
      exact ⟨v (g • t), hv (g • t), rfl⟩
    simpa only [inv_smul_smul] using hm
  · intro h t
    change (∑ g : G, c • (g⁻¹ • v (g • (h • t)))) = (IsLinearMap.mk' (fun y : E => h • y) (hlin h)) (x t)
    rw [show x t = ∑ g : G, c • (g⁻¹ • v (g • t)) from rfl, map_sum]
    simp only [map_smul]
    apply Fintype.sum_equiv (Equiv.mulRight h)
    intro g
    change c • (g⁻¹ • v (g • (h • t))) = c • (h • ((g * h)⁻¹ • v ((g * h) • t)))
    simp only [mul_inv_rev, ← mul_smul, mul_inv_cancel_left]

end FiniteArrangementCover

def AcceptedGoal : Prop :=
∀ (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] (G : Type) [Group G] [Finite G]
  [MulAction G E],
  (∀ g : G, IsLinearMap Real (fun x : E => g • x)) →
  ∀ (A : Finset (Submodule Real E)),
    (∀ (g : G) (H : {H : Submodule Real E // H ∈ A}),
      ∃ H' : {H : Submodule Real E // H ∈ A},
        (H'.val : Set E) = (fun x : E => g • x) '' (H.val : Set E)) →
    ∀ (l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real),
      (∀ H, l H ≠ 0 ∧ LinearMap.ker (l H) = H.val) →
let M : Type := {z : E × E //
  ∀ H : {H : Submodule Real E // H ∈ A},
    z.1 ∉ H.val ∨ z.2 ∉ H.val};
(∀ (g : G) (z : M),
  g • z.val.1 = z.val.1 → g • z.val.2 = z.val.2 → g = 1) →
let sign : Real → Int := fun t => if t < 0 then -1 else if t = 0 then 0 else 1;
let facet : Set E → Prop := fun F =>
  ∃ x : E, F = {y : E | ∀ H, sign (l H y) = sign (l H x)};
let chamber : Set E → Prop := fun C =>
  facet C ∧ ∀ x ∈ C, ∀ H, l H x ≠ 0;
let localized : Set E → Set E → Set E := fun F C =>
  {x : E | ∀ H, (∀ y ∈ F, l H y = 0) →
    ∀ y ∈ C, sign (l H x) = sign (l H y)};
let P : Type := {p : Set E × Set E //
  facet p.1 ∧ chamber p.2 ∧ p.1 ⊆ closure p.2};
let order : P → P → Prop := fun p q =>
  p.val.1 ⊆ closure q.val.1 ∧
  localized p.val.1 p.val.2 ⊆ localized q.val.1 q.val.2;
let chain : Finset P → Prop := fun σ =>
  ∀ p ∈ σ, ∀ q ∈ σ, order p q ∨ order q p;
letI : TopologicalSpace G := ⊥;
∃ actionM : MulAction G M,
  letI : MulAction G M := actionM;
  (∀ (g : G) (z : M),
    (g • z).val = (g • z.val.1, g • z.val.2)) ∧
  ContinuousSMul G M ∧
  ∃ actionP : MulAction G P,
    letI : MulAction G P := actionP;
    (∀ (g : G) (p : P),
      (g • p).val.1 = (fun x : E => g • x) '' p.val.1 ∧
      (g • p).val.2 = (fun x : E => g • x) '' p.val.2) ∧
    ∃ partialP : PartialOrder P,
      letI : PartialOrder P := partialP;
      Finite P ∧
      (∀ p q : P, p ≤ q ↔ order p q) ∧
      (∀ (g : G) (p q : P), order (g • p) (g • q) ↔ order p q) ∧
      ∃ U : P → Set M,
        Function.Injective U ∧
        (∀ p : P, (U p).Nonempty ∧ IsOpen (U p)) ∧
        Set.iUnion U = Set.univ ∧
        (∀ (g : G) (p : P), (fun z : M => g • z) '' U p = U (g • p)) ∧
        (∀ σ : Finset P, σ.Nonempty →
          let I : Set M := {z : M | ∀ p ∈ σ, z ∈ U p};
          (I.Nonempty ↔ chain σ) ∧
          (I.Nonempty → ContractibleSpace I)) ∧
        (∀ (p : P) (g : G), g ≠ 1 →
          Disjoint (U p) ((fun z : M => g • z) '' U p))
#print axioms FiniteArrangementCover.comparable_smul_eq
#print axioms FiniteArrangementCover.disjoint_of_chain_cover
#print axioms FiniteArrangementCover.diagonalAction
#print axioms FiniteArrangementCover.diagonal_continuous
#print axioms FiniteArrangementCover.pair_free_of_chamber_choice
#print axioms FiniteArrangementCover.convex_equivariant_choice
