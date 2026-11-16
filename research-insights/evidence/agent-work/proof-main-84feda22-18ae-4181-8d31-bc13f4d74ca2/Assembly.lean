import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

section
variable (CWAsphericalFundamentalGroupRealization :
∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  PathConnectedSpace K →
  ∀ (x : K) (y : L), TauCeti.IsAspherical L y →
  ∀ φ : FundamentalGroup K x →* FundamentalGroup L y,
  ∃ (f : ContinuousMap K L) (γ : Path (f x) y),
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
      (FundamentalGroup.map f x) = φ)
variable (ConnectedCWWhitehead :
∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (f : ContinuousMap K L),
    Function.Bijective (FundamentalGroup.map f x) →
    (∀ n : Nat, 2 ≤ n →
      Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x))) →
    ∃ e : ContinuousMap.HomotopyEquiv K L, e.toFun = f)
include CWAsphericalFundamentalGroupRealization ConnectedCWWhitehead

theorem conditionalAssembly :
∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (y : L),
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n K x)) →
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n L y)) →
    (FundamentalGroup K x ≃* FundamentalGroup L y) →
    Nonempty (ContinuousMap.HomotopyEquiv K L) :=
by
  intro K L hK hL hpcK hpcL x y hπK hπL φ
  /- Alphabeta Math, Research insight 02, steps 5–7:
     the Euler-characteristic argument uses independence of the chosen CW
     K(pi,1) model. We supply that topological comparison by realizing the
     fundamental-group isomorphism and applying connected Whitehead.
     This is a necessary expansion of the report's classical uniqueness
     input; no normaliser conjecture enters the argument.
     TauCeti ClassifyingSpace/Uniqueness.lean at revision
     62bbc0596dc3539d488232e4e924a338548ea0a9 follows the same
     realization/Whitehead strategy via a common cellular model. Its
     exists_homotopyEquiv is absent from the configured imports, so its
     uncompiled source is not invoked here. The two standalone suppliers
     below must be proved before this assembly becomes unconditional. -/
  have hAsphL : TauCeti.IsAspherical L y :=
    ⟨hpcL, fun n => hπL (n + 2) (by omega)⟩
  obtain ⟨f, γ, hf⟩ := CWAsphericalFundamentalGroupRealization
    K L hK hpcK x y hAsphL φ.toMonoidHom
  have hπ₁ : Function.Bijective (FundamentalGroup.map f x) := by
    let t := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    have hcomp : Function.Bijective
        (t.toMonoidHom.comp (FundamentalGroup.map f x)) := by
      rw [show t.toMonoidHom.comp (FundamentalGroup.map f x) = φ.toMonoidHom from hf]
      exact φ.bijective
    constructor
    · intro a b hab
      apply hcomp.injective
      exact congrArg t hab
    · intro b
      obtain ⟨a, ha⟩ := hcomp.surjective (t b)
      exact ⟨a, t.injective ha⟩
  have hHigher : ∀ n : Nat, 2 ≤ n →
      Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
    intro n hn
    /- Whitehead needs higher groups at f(x), whereas the accepted
       endpoint gives them at y. Transport asphericity along a path in
       L using the already proved TauCeti basepoint-change theorem.
       No CW finiteness, preferred zero-cell, or extra basepoint
       hypothesis is imposed. -/
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    letI : Subsingleton (HomotopyGroup.Pi (k + 2) K x) :=
      hπK (k + 2) (by omega)
    letI : Subsingleton (HomotopyGroup.Pi (k + 2) L (f x)) :=
      (hAsphL.of_basepoint (f x)).subsingleton_homotopyGroup k
    constructor
    · intro a b _
      exact Subsingleton.elim a b
    · intro b
      exact ⟨1, Subsingleton.elim _ b⟩
  obtain ⟨e, _⟩ := ConnectedCWWhitehead K L hK hL hpcK hpcL x f hπ₁ hHigher
  exact ⟨e⟩
end
#print axioms conditionalAssembly
