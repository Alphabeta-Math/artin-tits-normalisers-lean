import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
open CategoryTheory

/-- Standalone missing input: uniqueness of aspherical CW homotopy types.
This is a proposition, not an axiom or an asserted theorem. -/
def CWAsphericalHomotopyUniquenessStatement : Prop :=
  ∀ (K L : TopCat.{0}),
    Topology.CWComplex (Set.univ : Set K) →
    Topology.CWComplex (Set.univ : Set L) →
    PathConnectedSpace K → PathConnectedSpace L →
    ∀ (x : K) (y : L),
      (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n K x)) →
      (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n L y)) →
      (FundamentalGroup K x ≃* FundamentalGroup L y) →
      Nonempty (ContinuousMap.HomotopyEquiv K L)

noncomputable def rationalHomologyHomotopyEquiv (X Y : TopCat.{0})
    (e : ContinuousMap.HomotopyEquiv X Y) (n : Nat) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
      (ModuleCat.of Rat Rat)).obj X) ≃ₗ[Rat]
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
      (ModuleCat.of Rat Rat)).obj Y) := by
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat)
  have hmap : ∀ {A B : TopCat.{0}} (f g : C(A, B)),
      f.Homotopic g → H.map (TopCat.ofHom f) = H.map (TopCat.ofHom g) := by
    intro A B f g h
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (X := A) (Y := B) (f := TopCat.ofHom f) (g := TopCat.ofHom g)
      h.some (ModuleCat.of Rat Rat) n
  have hleft : H.map (TopCat.ofHom e.toFun) ≫ H.map (TopCat.ofHom e.invFun) =
      𝟙 (H.obj X) := by
    rw [← H.map_comp, ← TopCat.ofHom_comp]
    exact (hmap _ _ e.left_inv).trans (by rw [TopCat.ofHom_id, H.map_id])
  have hright : H.map (TopCat.ofHom e.invFun) ≫ H.map (TopCat.ofHom e.toFun) =
      𝟙 (H.obj Y) := by
    rw [← H.map_comp, ← TopCat.ofHom_comp]
    exact (hmap _ _ e.right_inv).trans (by rw [TopCat.ofHom_id, H.map_id])
  let i : H.obj X ≅ H.obj Y :=
    { hom := H.map (TopCat.ofHom e.toFun)
      inv := H.map (TopCat.ofHom e.invFun)
      hom_inv_id := hleft
      inv_hom_id := hright }
  exact i.toLinearEquiv

noncomputable def fundamentalGroupHomotopyEquiv (X Y : TopCat.{0})
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e.toFun x) :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)).symm.trans
    ((HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin 1) e x).trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := e.toFun x)))

-- The accepted endpoint is inserted verbatim below.
def AcceptedEndpoint : Prop :=
let finiteModel : TopCat.{0} → Prop := fun Z =>
  ∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
    letI : Topology.CWComplex (Set.univ : Set K) := c;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv Z K);
let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat);
∀ (G : Type) [Group G] (X Y : TopCat.{0}),
  finiteModel X → finiteModel Y →
  PathConnectedSpace X → PathConnectedSpace Y →
  (∃ x : X, ∃ y : Y,
    Nonempty (MulEquiv (FundamentalGroup X x) G) ∧
    Nonempty (MulEquiv (FundamentalGroup Y y) G) ∧
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x)) ∧
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n Y y))) →
  ∀ n : Nat, Nonempty (LinearEquiv (RingHom.id Rat) ((H n).obj X) ((H n).obj Y))


/-- Conditional integration only. The missing theorem is an explicit parameter;
this does not assert that it has been proved. -/
theorem assembly (uniqueness : CWAsphericalHomotopyUniquenessStatement) :
    AcceptedEndpoint := by
  classical
  dsimp only [AcceptedEndpoint]
  intro G instG X Y hX hY pcX pcY h
  letI : Group G := instG
  letI : PathConnectedSpace X := pcX
  letI : PathConnectedSpace Y := pcY
  obtain ⟨x, y, ⟨gX⟩, ⟨gY⟩, higherX, higherY⟩ := h
  obtain ⟨K, cwK, finK, ⟨eX⟩⟩ := hX
  obtain ⟨L, cwL, finL, ⟨eY⟩⟩ := hY
  -- Research insight 02, steps 5--7 use the group-homology convention.
  -- Departure: establish independence through CW homotopy uniqueness first,
  -- then use actual singular-homology homotopy invariance. Finiteness is
  -- already available but is unnecessary for this particular comparison.
  have pcK : PathConnectedSpace K := eX.pathConnectedSpace
  have pcL : PathConnectedSpace L := eY.pathConnectedSpace
  have higherK : ∀ n : Nat, 2 ≤ n →
      Subsingleton (HomotopyGroup.Pi n K (eX.toFun x)) := by
    intro n hn
    letI := higherX n hn
    exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin n) eX x).symm.subsingleton
  have higherL : ∀ n : Nat, 2 ≤ n →
      Subsingleton (HomotopyGroup.Pi n L (eY.toFun y)) := by
    intro n hn
    letI := higherY n hn
    exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin n) eY y).symm.subsingleton
  let eπX := fundamentalGroupHomotopyEquiv X K eX x
  let eπY := fundamentalGroupHomotopyEquiv Y L eY y
  let φ : FundamentalGroup K (eX.toFun x) ≃* FundamentalGroup L (eY.toFun y) :=
    eπX.symm.trans ((gX.trans gY.symm).trans eπY)
  obtain ⟨eKL⟩ := uniqueness K L cwK cwL pcK pcL
    (eX.toFun x) (eY.toFun y) higherK higherL φ
  let e : ContinuousMap.HomotopyEquiv X Y := (eX.trans eKL).trans eY.symm
  intro n
  exact ⟨rationalHomologyHomotopyEquiv X Y e n⟩

#print axioms rationalHomologyHomotopyEquiv
#print axioms fundamentalGroupHomotopyEquiv
#print axioms assembly
