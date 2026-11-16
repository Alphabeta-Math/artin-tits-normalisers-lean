import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

noncomputable def OrlikSolomonAlgebra : ((V : Type _) → [AddCommGroup V] → [Module Real V] →
  [FiniteDimensional Real V] →
  (A : Set (Submodule Real V)) → [Finite A] →
  (∀ H : A, Module.finrank Real (V ⧸ H.val) = 1) →
  (G : Type _) → [Group G] →
  (ρ : G →* (V ≃ₗ[Real] V)) →
  (∀ (g : G) (H : A), Submodule.map (ρ g).toLinearMap H.val ∈ A) →
  (B : Type _) → [Ring B] → [Algebra Rat B] →
  (ExteriorAlgebra Rat (A →₀ Rat) →ₐ[Rat] B) →
  (Nat → Submodule Rat B) →
  (G →* (B ≃ₐ[Rat] B)) →
  Subalgebra Rat B → Prop) :=
(fun V _ _ _ A _ _ G _ ρ hρ B _ _ q degree action fixed =>
  let M := A →₀ Rat
  let E := ExteriorAlgebra Rat M
  let e : A → E := fun H => ExteriorAlgebra.ι Rat (Finsupp.single H (1 : Rat))
  let boundary : List A → E := fun hs =>
    Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
      ((-1 : Rat) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)))
  let dependent : List A → Prop := fun hs =>
    Module.finrank Real
      (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length
  let I : TwoSidedIdeal E := TwoSidedIdeal.span
    {x : E | ∃ hs : List A, dependent hs ∧ boundary hs = x}
  Function.Surjective q ∧
  TwoSidedIdeal.ker q = I ∧
  (∀ n : Nat,
    degree n = Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower Rat n M)) ∧
  Nonempty (GradedAlgebra degree) ∧
  (∀ (g : G) (H : A),
    action g (q (e H)) = q (e ⟨Submodule.map (ρ g).toLinearMap H.val, hρ g H⟩)) ∧
  (∀ (g : G) (n : Nat) (x : B), x ∈ degree n → action g x ∈ degree n) ∧
  (∀ x : B, x ∈ fixed ↔ ∀ g : G, action g x = x) ∧
  Nonempty (GradedAlgebra (fun n : Nat => Submodule.comap fixed.val.toLinearMap (degree n))))
