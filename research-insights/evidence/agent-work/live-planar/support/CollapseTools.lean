import Obligations
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/- Internal supporting code for Alphabeta steps 3.1 and 4.1.
   We use a homotopy that preserves the collapsed relation instead of assuming
   a CW-pair collapse theorem. This lemma imposes no CW assumptions. -/
namespace Planar
open scoped unitInterval
open Topology

noncomputable def quotientEquivOfHomotopy {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : C(X, X))
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x y, R x y → f x = f y)
    (hH : ∀ t x y, R x y → Quot.mk R (H (t, x)) = Quot.mk R (H (t, y))) :
    ContinuousMap.HomotopyEquiv X (Quot R) := by
  let q : C(X, Quot R) := ⟨Quot.mk R, continuous_quot_mk⟩
  let g : C(Quot R, X) := ⟨Quot.lift f hf, continuous_quot_lift hf f.continuous⟩
  let K : unitInterval × Quot R → Quot R := fun tq =>
    Quot.lift (fun x => Quot.mk R (H (tq.1, x))) (hH tq.1) tq.2
  have hK : Continuous K := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact continuous_quot_mk.comp H.continuous
  let KH : (ContinuousMap.id (Quot R)).Homotopy (q.comp g) :=
    { toFun := K
      continuous_toFun := hK
      map_zero_left := by
        intro z
        induction z using Quot.ind with | _ x =>
          change Quot.mk R (H (0, x)) = Quot.mk R x
          exact congrArg (Quot.mk R) (H.map_zero_left x)
      map_one_left := by
        intro z
        induction z using Quot.ind with | _ x =>
          change Quot.mk R (H (1, x)) = Quot.mk R (f x)
          exact congrArg (Quot.mk R) (H.map_one_left x) }
  exact { toFun := q, invFun := g, left_inv := ⟨H.symm⟩, right_inv := ⟨KH.symm⟩ }

@[simp] theorem quotientEquivOfHomotopy_apply {X : Type*} [TopologicalSpace X]
    (R : X → X → Prop) (f : C(X, X))
    (H : (ContinuousMap.id X).Homotopy f)
    (hf : ∀ x y, R x y → f x = f y)
    (hH : ∀ t x y, R x y → Quot.mk R (H (t, x)) = Quot.mk R (H (t, y)))
    (x : X) : quotientEquivOfHomotopy R f H hf hH x = Quot.mk R x := rfl


noncomputable def complexSpineHomeomorph {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :
    CSpine c ε a b ≃ₜ Spine (diskHeight c ε) a b :=
  Complex.equivRealProdCLM.toHomeomorph.subtype (fun _ => Iff.rfl)

noncomputable def complexLowerTreeHomeomorph {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :
    CTree c ε a b ≃ₜ Set.Icc a b :=
  ((complexSpineHomeomorph c ε a b).subtype (fun _ => Iff.rfl)).trans
    (lowerTreeHomeomorph (diskHeight c ε) (diskHeightData c ε).1
      (diskHeightData c ε).2.1 a b)

 theorem complexLowerTreeFacts {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (hab : a ≤ b) :
    IsClosed (CTree c ε a b) ∧ ContractibleSpace (CTree c ε a b) := by
  have facts := lowerTreeFacts (diskHeight c ε) (diskHeightData c ε).1
    (diskHeightData c ε).2.1 a b hab
  refine ⟨?_, ?_⟩
  · exact facts.1.preimage (complexSpineHomeomorph c ε a b).continuous
  · exact ((complexSpineHomeomorph c ε a b).subtype
      (fun _ => Iff.rfl)).contractibleSpace_iff.mpr facts.2

/- Explicit edge expansion. At time s, the upper edge has a tree segment
   of width s/(1+2s) at either end. The middle still runs right to left.
   The formulas are nonsingular at s=0, unlike normalized variable-length
   concatenation. Alphabeta 3.1 and 4.1, replacing its appeal to [F8]. -/
noncomputable def expandEdge {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) :
    C(unitInterval × unitInterval, X) := by
  let v : unitInterval × unitInterval → ℝ := fun su =>
    (1 + 2 * su.1.val) * su.2.val - su.1.val
  have hv : Continuous v := by dsimp [v]; fun_prop
  refine ⟨fun su => if v su ≤ 0 then ℓ (R - v su * (r - R))
      else if v su ≤ 1 then U.extend (v su)
      else ℓ (L + (v su - 1) * (r - L)), ?_⟩
  apply continuous_if_le hv continuous_const
    (ℓ.continuous.comp (by fun_prop)).continuousOn
  · apply Continuous.continuousOn
    apply continuous_if_le hv continuous_const
      (U.continuous_extend.comp hv).continuousOn
      (ℓ.continuous.comp (by fun_prop)).continuousOn
    intro su hs
    change U.extend (v su) = ℓ (L + (v su - 1) * (r - L))
    rw [hs]
    simp
  · intro su hs
    change ℓ (R - v su * (r - R)) =
      if v su ≤ 1 then U.extend (v su) else ℓ (L + (v su - 1) * (r - L))
    rw [hs]
    simp

 theorem expandEdge_zero {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (u : unitInterval) :
    expandEdge ℓ r R L U (0, u) = U u := by
  change (if (1 + 2 * (0 : ℝ)) * u.val - 0 ≤ 0 then
    ℓ (R - ((1 + 2 * 0) * u.val - 0) * (r - R)) else
    if (1 + 2 * 0) * u.val - 0 ≤ 1 then U.extend ((1 + 2 * 0) * u.val - 0)
    else ℓ (L + ((1 + 2 * 0) * u.val - 0 - 1) * (r - L))) = U u
  simp only [mul_zero, add_zero, one_mul, sub_zero]
  rw [ite_eq_left u.property.2]
  split_ifs with hu
  · have h : u = 0 := Subtype.ext (le_antisymm hu u.property.1)
    subst u
    simp
  · exact Path.extend_apply U u.property

 theorem expandEdge_left {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (s : unitInterval) :
    expandEdge ℓ r R L U (s, 0) = ℓ ((1 - s.val) * R + s.val * r) := by
  change (if (1 + 2 * s.val) * (0 : ℝ) - s.val ≤ 0 then
    ℓ (R - ((1 + 2 * s.val) * 0 - s.val) * (r - R)) else
    if (1 + 2 * s.val) * 0 - s.val ≤ 1 then U.extend ((1 + 2 * s.val) * 0 - s.val)
    else ℓ (L + ((1 + 2 * s.val) * 0 - s.val - 1) * (r - L))) = _
  simp only [mul_zero, zero_sub, neg_nonpos.mpr s.property.1, ↓reduceIte]
  congr 1
  ring

 theorem expandEdge_right {X : Type*} [TopologicalSpace X]
    (ℓ : C(ℝ, X)) (r R L : ℝ) (U : Path (ℓ R) (ℓ L)) (s : unitInterval) :
    expandEdge ℓ r R L U (s, 1) = ℓ ((1 - s.val) * L + s.val * r) := by
  change (if (1 + 2 * s.val) * (1 : ℝ) - s.val ≤ 0 then
    ℓ (R - ((1 + 2 * s.val) * 1 - s.val) * (r - R)) else
    if (1 + 2 * s.val) * 1 - s.val ≤ 1 then U.extend ((1 + 2 * s.val) * 1 - s.val)
    else ℓ (L + ((1 + 2 * s.val) * 1 - s.val - 1) * (r - L))) = _
  have hv : (1 + 2 * s.val) * 1 - s.val = 1 + s.val := by ring
  simp only [hv]
  rw [ite_eq_right (by linarith [s.property.1])]
  split_ifs with hs
  · have hz : s.val = 0 := by linarith [s.property.1]
    simp [hz]
  · congr 1
    ring

/- Alphabeta 5.1: after the outer stems and lower semicircle collapse,
   a round loop remains constant before and after its upper half. This gives
   a based Path.Homotopic witness, not just a fundamental-group equality. -/
noncomputable def positivePause : C(unitInterval, unitInterval) where
  toFun t := ⟨min 1 (max 0 (8 * t.val - 2)), by
    constructor
    · exact le_min (by norm_num) (le_max_left _ _)
    · exact min_le_left _ _⟩
  continuous_toFun := by fun_prop

 theorem positivePause_zero : positivePause 0 = 0 := by
  apply Subtype.ext
  norm_num [positivePause]

 theorem positivePause_one : positivePause 1 = 1 := by
  apply Subtype.ext
  norm_num [positivePause]

 theorem positivePause_homotopic {X : Type*} [TopologicalSpace X]
    {x : X} (p : Path x x) :
    (p.reparam positivePause positivePause.continuous positivePause_zero
      positivePause_one).Homotopic p :=
  ⟨(Path.Homotopy.reparam p positivePause positivePause.continuous
    positivePause_zero positivePause_one).symm⟩

/- The degenerate finite graph in step 3.1 is the whole lower interval.
   Arbitrary bounds a≤b, including a=b, are retained. -/
theorem diskHeight_zero (c : Fin 0 → ℝ) (ε x : ℝ) : diskHeight c ε x = 0 := by
  apply le_antisymm _ ((diskHeightData c ε).2.1 x)
  have h := ((diskHeightData c ε).2.2 x 0).mpr (fun i => Fin.elim0 i)
  simpa using h

 theorem zeroSpine_mem_tree (c : Fin 0 → ℝ) (ε a b : ℝ)
    (z : CSpine c ε a b) : z ∈ CTree c ε a b := by
  have h := z.property.2.2
  rw [diskHeight_zero] at h
  have hz : z.val.im = 0 := abs_eq_zero.mp h
  change z.val.im = -diskHeight c ε z.val.re
  rw [diskHeight_zero, neg_zero, hz]

noncomputable def zeroSpineHomeomorph (c : Fin 0 → ℝ) (ε a b : ℝ) :
    CSpine c ε a b ≃ₜ Set.Icc a b where
  toFun z := ⟨z.val.re, z.property.1, z.property.2.1⟩
  invFun x := ⟨Complex.ofReal x.val, x.property.1, x.property.2,
    by simp [diskHeight_zero]⟩
  left_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · rfl
    · have h := zeroSpine_mem_tree c ε a b z
      change z.val.im = -diskHeight c ε z.val.re at h
      simpa [diskHeight_zero] using h.symm
  right_inv _ := rfl
  continuous_toFun := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _

theorem spineCollapse_zero (c : Fin 0 → ℝ) (ε a b : ℝ)
    (_hsep : Separated c ε) (hb : Bounds c ε a b) :
    ∃ e : ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b),
      (∀ z, e z = collapse z) ∧
      ∃ w : SpineQuot c ε a b ≃ₜ W 0,
        (∀ z ∈ CTree c ε a b, w (collapse z) = wedgePoint 0) ∧
        ∃ root : CSpine c ε a b, root ∈ CTree c ε a b ∧
          ∃ hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint 0,
          ∀ i : Fin 0, ∃ aᵢ : CSpine c ε a b, aᵢ ∈ CTree c ε a b ∧
            aᵢ.val = Complex.ofReal (c i) + Complex.ofReal ε ∧
            ∃ α : Path root aᵢ, (∀ t, α t ∈ CTree c ε a b) ∧
              ∃ γ : Path aᵢ aᵢ,
                (∀ t, (γ t).val = meridianValue (fun j => Complex.ofReal (c j)) i ε t) ∧
                (((α.trans γ).trans α.symm).map (e.trans w.toHomotopyEquiv).continuous).Homotopic
                  ((standardLoop i).cast hbase hbase) := by
  classical
  let root : CSpine c ε a b :=
    (zeroSpineHomeomorph c ε a b).symm ⟨a, le_rfl, hb.1⟩
  letI : ContractibleSpace (Set.Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, le_rfl, hb.1⟩
  letI : ContractibleSpace (CSpine c ε a b) :=
    (zeroSpineHomeomorph c ε a b).contractibleSpace
  letI : Subsingleton (SpineQuot c ε a b) := ⟨by
    intro x y
    induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y =>
        exact Quot.sound (Or.inr ⟨zeroSpine_mem_tree c ε a b x,
          zeroSpine_mem_tree c ε a b y⟩)⟩
  letI : Unique (SpineQuot c ε a b) :=
    ⟨⟨collapse root⟩, fun _ => Subsingleton.elim _ _⟩
  letI : Subsingleton (W 0) := ⟨fun x y =>
    zeroWedgeHomeomorph.injective (Subsingleton.elim _ _)⟩
  let e := Classical.choice (ContractibleSpace.hequiv
    (CSpine c ε a b) (SpineQuot c ε a b))
  let w : SpineQuot c ε a b ≃ₜ W 0 :=
    (Homeomorph.homeomorphOfUnique _ Unit).trans zeroWedgeHomeomorph.symm
  refine ⟨e, fun _ => Subsingleton.elim _ _, w, ?_, root,
    zeroSpine_mem_tree c ε a b root, ?_⟩
  · intro z _
    exact Subsingleton.elim _ _
  · refine ⟨Subsingleton.elim _ _, ?_⟩
    intro i
    exact Fin.elim0 i

#print axioms spineCollapse_zero
#print axioms positivePause_homotopic
#print axioms expandEdge
#print axioms quotientEquivOfHomotopy
#print axioms complexLowerTreeFacts
end Planar
