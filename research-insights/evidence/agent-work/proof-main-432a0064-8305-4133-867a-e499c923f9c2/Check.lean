import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

namespace FiniteOrderBarycentric

/- Source: Alphabeta Math, The Salvetti order complex and its finite CW case,
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-5a1e77100001-order-complex-model,
Proof 1.1--7.1. These are internal construction lemmas on the accepted
function subtype. No assertion about Coxeter-group finiteness is used.
For the topology in 1.1 and 2.1 we use the final topology of all closed
chain-simplex inclusions, so its required open-set criterion is literal.
For the action we use Natural finite Salvetti good covers, Proof 5.1,
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-natural-salvetti-cover.
The general coordinate-permutation construction needs no finiteness of G.
The finite-vertex assumption below suffices for all support and sum arguments.
-/

def Chain {V : Type} [PartialOrder V] (σ : Finset V) : Prop :=
  ∀ v ∈ σ, ∀ w ∈ σ, v ≤ w ∨ w ≤ v

abbrev Realization (V : Type) [PartialOrder V] :=
  {a : V → ℝ // Set.Finite (Function.support a) ∧
    (∀ v : V, 0 ≤ a v) ∧ finsum a = 1 ∧
    ∀ v w : V, a v ≠ 0 → a w ≠ 0 → v ≤ w ∨ w ≤ v}

abbrev Simplex {V : Type} (σ : Finset V) :=
  {a : V → ℝ // (∀ v : V, v ∉ σ → a v = 0) ∧
    (∀ v : V, 0 ≤ a v) ∧ finsum a = 1}

def inclusion {V : Type} [Finite V] [PartialOrder V]
    (σ : Finset V) (hσ : Chain σ) (a : Simplex σ) : Realization V :=
  ⟨a.val, Set.toFinite _, a.property.2.1, a.property.2.2, by
    intro v w hv hw
    exact hσ v (by by_contra h; exact hv (a.property.1 v h))
      w (by by_contra h; exact hw (a.property.1 w h))⟩

@[instance_reducible] noncomputable def weakTopology (V : Type) [Finite V] [PartialOrder V] :
    TopologicalSpace (Realization V) :=
  ⨆ (σ : {σ : Finset V // Chain σ}),
    TopologicalSpace.coinduced (inclusion σ.val σ.property) inferInstance

theorem weakTopology_criterion (V : Type) [Finite V] [PartialOrder V] :
    letI : TopologicalSpace (Realization V) := weakTopology V
    ∀ U : Set (Realization V), IsOpen U ↔
      ∀ σ : Finset V, Chain σ →
        IsOpen {a : Simplex σ | ∃ k : Realization V,
          k.val = a.val ∧ k ∈ U} := by
  intro U
  change @IsOpen _ (⨆ σ : {σ : Finset V // Chain σ},
    TopologicalSpace.coinduced (inclusion σ.val σ.property) inferInstance) U ↔ _
  rw [isOpen_iSup_iff]
  simp only [isOpen_coinduced]
  have heq (σ : Finset V) (hσ : Chain σ) :
      (inclusion σ hσ ⁻¹' U) =
        {a : Simplex σ | ∃ k : Realization V, k.val = a.val ∧ k ∈ U} := by
    ext a
    constructor
    · intro ha
      exact ⟨inclusion σ hσ a, rfl, ha⟩
    · rintro ⟨k, hk, hU⟩
      have : k = inclusion σ hσ a := Subtype.ext hk
      simpa [this] using hU
  constructor
  · intro h σ hσ
    simpa only [heq σ hσ] using h ⟨σ, hσ⟩
  · intro h σ
    simpa only [heq σ.val σ.property] using h σ.val σ.property

-- Proof 2.1: the closed-simplex inclusions are continuous in the final topology.
theorem continuous_inclusion {V : Type} [Finite V] [PartialOrder V]
    (σ : Finset V) (hσ : Chain σ) :
    letI : TopologicalSpace (Realization V) := weakTopology V
    Continuous (inclusion σ hσ) := by
  letI : TopologicalSpace (Realization V) := weakTopology V
  exact continuous_iSup_rng (i := ⟨σ, hσ⟩) continuous_coinduced_rng

theorem finsum_permute {V G : Type} [Finite V] [Group G] [MulAction G V]
    (g : G) (a : V → ℝ) :
    finsum (fun v => a (g • v)) = finsum a := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  simp only [finsum_eq_sum_of_fintype]
  exact Equiv.sum_comp (MulAction.toPerm g) a

@[instance_reducible] noncomputable def coordinateAction {V : Type} [Finite V] [PartialOrder V]
    (G : Type) [Group G] [MulAction G V]
    (hord : ∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w) :
    MulAction G (Realization V) where
  smul g a := ⟨fun v => a.val (g⁻¹ • v), Set.toFinite _,
    fun v => a.property.2.1 _,
    (finsum_permute g⁻¹ a.val).trans a.property.2.2.1, by
      intro v w hv hw
      have h := a.property.2.2.2 (g⁻¹ • v) (g⁻¹ • w) hv hw
      exact h.imp ((hord g⁻¹ v w).mp) ((hord g⁻¹ w v).mp)⟩
  one_smul a := by
    apply Subtype.ext
    funext v
    change a.val ((1 : G)⁻¹ • v) = a.val v
    simp
  mul_smul g h a := by
    apply Subtype.ext
    funext v
    change a.val ((g * h)⁻¹ • v) = a.val (h⁻¹ • (g⁻¹ • v))
    simp [mul_smul]

theorem coordinateAction_formula {V : Type} [Finite V] [PartialOrder V]
    (G : Type) [Group G] [MulAction G V]
    (hord : ∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w) :
    letI : MulAction G (Realization V) := coordinateAction G hord
    ∀ (g : G) (a : Realization V) (v : V),
      (g • a).val (g • v) = a.val v := by
  intro g a v
  change a.val (g⁻¹ • (g • v)) = a.val v
  simp

-- An order automorphism sends a chain to a chain (source action construction 5.1).
theorem chain_image {V G : Type} [DecidableEq V] [PartialOrder V] [Group G] [MulAction G V]
    (hord : ∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w)
    (g : G) (σ : Finset V) (hσ : Chain σ) :
    Chain (σ.image (g • ·)) := by
  classical
  intro v hv w hw
  obtain ⟨v', hv', he'⟩ := Finset.mem_image.mp hv
  obtain ⟨w', hw', hf'⟩ := Finset.mem_image.mp hw
  rw [← he', ← hf']
  exact (hσ v' hv' w' hw').imp ((hord g v' w').mpr) ((hord g w' v').mpr)

noncomputable def simplexPermute {V G : Type} [DecidableEq V] [Finite V] [Group G] [MulAction G V]
    (g : G) (σ : Finset V) : Simplex σ → Simplex (σ.image (g • ·)) := by
  classical
  intro a
  refine ⟨fun v => a.val (g⁻¹ • v), ?_, fun v => a.property.2.1 _,
    (finsum_permute g⁻¹ a.val).trans a.property.2.2⟩
  intro v hv
  apply a.property.1
  intro hm
  exact hv (Finset.mem_image.mpr ⟨g⁻¹ • v, hm, by simp⟩)

theorem continuous_simplexPermute {V G : Type} [DecidableEq V] [Finite V] [Group G] [MulAction G V]
    (g : G) (σ : Finset V) : Continuous (simplexPermute g σ) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (g⁻¹ • v)).comp continuous_subtype_val

-- Proof 2.1 and action step 5.1: test continuity on every closed simplex.
-- Discreteness of G then promotes continuity of each permutation to joint continuity.
theorem coordinateAction_continuous {V : Type} [Finite V] [PartialOrder V]
    (G : Type) [Group G] [MulAction G V]
    (hord : ∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w) :
    letI : TopologicalSpace G := ⊥
    letI : TopologicalSpace (Realization V) := weakTopology V
    letI : MulAction G (Realization V) := coordinateAction G hord
    ContinuousSMul G (Realization V) := by
  classical
  letI : TopologicalSpace G := ⊥
  letI : TopologicalSpace (Realization V) := weakTopology V
  letI : MulAction G (Realization V) := coordinateAction G hord
  letI : DiscreteTopology G := ⟨rfl⟩
  constructor
  apply continuous_prod_of_discrete_left.mpr
  intro g
  change @Continuous _ _ (⨆ σ : {σ : Finset V // Chain σ},
    TopologicalSpace.coinduced (inclusion σ.val σ.property) inferInstance)
    _ (fun a : Realization V => g • a)
  apply continuous_iSup_dom.mpr
  intro σ
  apply continuous_coinduced_dom.mpr
  have hc := (continuous_inclusion (σ.val.image (g • ·))
    (chain_image hord g σ.val σ.property)).comp (continuous_simplexPermute g σ.val)
  convert hc using 1
  funext a
  rfl


-- Proof 2.1: all coordinates are continuous, hence the actual realization is Hausdorff.
theorem continuous_coordinates (V : Type) [Finite V] [PartialOrder V] :
    letI : TopologicalSpace (Realization V) := weakTopology V
    Continuous (Subtype.val : Realization V → V → ℝ) := by
  letI : TopologicalSpace (Realization V) := weakTopology V
  change @Continuous _ _ (⨆ σ : {σ : Finset V // Chain σ},
    TopologicalSpace.coinduced (inclusion σ.val σ.property) inferInstance) _ _
  apply continuous_iSup_dom.mpr
  intro σ
  exact continuous_coinduced_dom.mpr continuous_subtype_val

theorem realization_t2 (V : Type) [Finite V] [PartialOrder V] :
    letI : TopologicalSpace (Realization V) := weakTopology V
    T2Space (Realization V) := by
  letI : TopologicalSpace (Realization V) := weakTopology V
  exact T2Space.of_injective_continuous Subtype.val_injective (continuous_coordinates V)

-- Proof 3.1: a cell's disk map is initially only defined on the closed disk.
-- This internal lemma extends it to the ambient coordinate space as required
-- by Mathlib's characteristic-map field. The extension values outside the disk
-- do not enter any CW assertion.
theorem disk_partialEquiv {X : Type} [TopologicalSpace X] (n : ℕ)
    (d : {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1} → X)
    (hd : Topology.IsEmbedding d) :
    ∃ p : PartialEquiv (Fin n → ℝ) X,
      p.source = Metric.ball 0 1 ∧
      ContinuousOn p (Metric.closedBall 0 1) ∧
      ContinuousOn p.symm p.target ∧
      Set.InjOn p (Metric.closedBall 0 1) ∧
      ∀ x : {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1}, p x.val = d x := by
  classical
  let z : {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1} := ⟨0, by simp⟩
  let f : (Fin n → ℝ) → X := Function.extend Subtype.val d (fun _ => d z)
  have hf (x : {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1}) : f x.val = d x :=
    Function.Injective.extend_apply Subtype.val_injective d (fun _ => d z) x
  have hinj : Set.InjOn f (Metric.closedBall 0 1) := by
    intro x hx y hy h
    have h' : d ⟨x, hx⟩ = d ⟨y, hy⟩ := by simpa only [← hf] using h
    exact congrArg Subtype.val (hd.injective h')
  let p := (hinj.mono Metric.ball_subset_closedBall).toPartialEquiv f (Metric.ball 0 1)
  refine ⟨p, rfl, ?_, ?_, hinj, hf⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    convert hd.continuous using 1
    funext x
    exact hf x
  · have hres : Topology.IsEmbedding
        (fun x : (Metric.ball (0 : Fin n → ℝ) 1) => f x.val) := by
      let j : (Metric.ball (0 : Fin n → ℝ) 1) →
          (Metric.closedBall (0 : Fin n → ℝ) 1) :=
        fun x => ⟨x.val, Metric.ball_subset_closedBall x.property⟩
      have hj : Topology.IsEmbedding j := by
        apply Topology.IsEmbedding.of_comp
          (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        exact Topology.IsEmbedding.subtypeVal
      convert hd.comp hj using 1
      funext x
      exact hf (j x)
    have he : Topology.IsEmbedding p.toEquiv := by
      apply Topology.IsEmbedding.of_comp
        (by
          apply Continuous.subtype_mk
          exact hres.continuous) continuous_subtype_val
      exact hres
    let e := p.toEquiv.toHomeomorphOfIsInducing he.toIsInducing
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_subtype_val.comp e.symm.continuous


abbrev FaceSimplex {V : Type} (σ : Finset V) :=
  {a : σ → ℝ // (∀ v : σ, 0 ≤ a v) ∧ ∑ v : σ, a v = 1}

-- Proof 3.1: identify the literal full-coordinate simplex with its face coordinates.
noncomputable def faceHomeomorph {V : Type} [DecidableEq V] (σ : Finset V) :
    FaceSimplex σ ≃ₜ Simplex σ where
  toFun a := ⟨fun v => if h : v ∈ σ then a.val ⟨v, h⟩ else 0,
    (by intro v hv; simp [hv]),
    (by intro v; dsimp only; split_ifs with h; exact a.property.1 _; exact le_refl 0), by
      rw [finsum_eq_sum_of_support_subset _ (s := σ) (by
        intro v hv
        by_contra hn
        exact hv (by
          have hn' : v ∉ σ := hn
          simp [hn']))]
      rw [← Finset.sum_attach σ]
      simpa using a.property.2⟩
  invFun a := ⟨fun v => a.val v.val, fun v => a.property.2.1 _, by
    rw [← Finset.attach_eq_univ, Finset.sum_attach]
    rw [← finsum_eq_sum_of_support_subset a.val (by
      intro v hv
      by_contra hn
      exact hv (a.property.1 v hn))]
    exact a.property.2.2⟩
  left_inv a := by apply Subtype.ext; funext v; simp
  right_inv a := by
    apply Subtype.ext
    funext v
    dsimp only
    split_ifs with hv
    · rfl
    · exact (a.property.1 v hv).symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    split_ifs with hv
    · exact (continuous_apply (⟨v, hv⟩ : σ)).comp continuous_subtype_val
    · exact continuous_const
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun v => (continuous_apply v.val).comp continuous_subtype_val

theorem inclusion_injective {V : Type} [Finite V] [PartialOrder V]
    (σ : Finset V) (hσ : Chain σ) : Function.Injective (inclusion σ hσ) := by
  intro a b h
  exact Subtype.ext (congrArg (fun k : Realization V => k.val) h)


-- Proof 3.1: closed simplices are precisely the support-subset loci.
theorem inclusion_range {V : Type} [Finite V] [PartialOrder V]
    (σ : Finset V) (hσ : Chain σ) :
    Set.range (inclusion σ hσ) =
      {k : Realization V | Function.support k.val ⊆ (↑σ : Set V)} := by
  ext k
  constructor
  · rintro ⟨a, rfl⟩ v hv
    by_contra hn
    exact hv (a.property.1 v hn)
  · intro hk
    refine ⟨⟨k.val, ?_, k.property.2.1, k.property.2.2.1⟩, ?_⟩
    · intro v hv
      by_contra hn
      exact hv (hk hn)
    · apply Subtype.ext; rfl

-- Proof 3.1, interior criterion in face coordinates.
theorem face_support_iff {V : Type} [Finite V] [PartialOrder V] [DecidableEq V]
    (σ : Finset V) (hσ : Chain σ) (a : FaceSimplex σ) :
    Function.support (inclusion σ hσ (faceHomeomorph σ a)).val = (↑σ : Set V) ↔
      ∀ v : σ, 0 < a.val v := by
  constructor
  · intro he v
    apply lt_of_le_of_ne (a.property.1 v)
    intro hz
    have hv : (v.val : V) ∈ Function.support
        (inclusion σ hσ (faceHomeomorph σ a)).val := by rw [he]; exact v.property
    change (if h : v.val ∈ σ then a.val ⟨v.val, h⟩ else 0) ≠ 0 at hv
    exact hv (by simpa using hz.symm)
  · intro ha
    ext v
    change (if h : v ∈ σ then a.val ⟨v, h⟩ else 0) ≠ 0 ↔ v ∈ σ
    by_cases hv : v ∈ σ
    · simp only [hv, dite_eq_left, iff_true]
      exact ne_of_gt (ha ⟨v, hv⟩)
    · simp [hv]

abbrev DiskParametrizations : Prop :=
  ∀ (n : ℕ) (I : Type) [Fintype I], Fintype.card I = n + 1 →
    let S := {a : I → ℝ // (∀ i : I, 0 ≤ a i) ∧ ∑ i : I, a i = 1}
    ∃ e : Homeomorph {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1} S,
      (∀ x, (∀ i : I, 0 < (e x).val i) ↔ x.val ∈ Metric.ball 0 1) ∧
      (∀ x, (∃ i : I, (e x).val i = 0) ↔ x.val ∈ Metric.sphere 0 1)

-- Proof 3.1: characteristic maps, with both their closed and open images.
-- The disk parametrization is an explicit hypothesis of this internal lemma;
-- the missing standalone supplier is requested, never introduced as an axiom.
theorem characteristic_maps (disk : DiskParametrizations)
    (V : Type) [Finite V] [PartialOrder V] (n : ℕ)
    (i : {σ : Finset V // Chain σ ∧ σ.card = n + 1}) :
    letI : TopologicalSpace (Realization V) := weakTopology V
    ∃ p : PartialEquiv (Fin n → ℝ) (Realization V),
      p.source = Metric.ball 0 1 ∧
      ContinuousOn p (Metric.closedBall 0 1) ∧
      ContinuousOn p.symm p.target ∧
      Set.InjOn p (Metric.closedBall 0 1) ∧
      p '' Metric.closedBall 0 1 =
        {k : Realization V | Function.support k.val ⊆ (↑i.val : Set V)} ∧
      p '' Metric.ball 0 1 =
        {k : Realization V | Function.support k.val = (↑i.val : Set V)} := by
  classical
  letI : TopologicalSpace (Realization V) := weakTopology V
  letI : T2Space (Realization V) := realization_t2 V
  obtain ⟨e, he, _⟩ := disk n i.val (by simpa using i.property.2)
  let d := inclusion i.val i.property.1 ∘ faceHomeomorph i.val ∘ e
  have hd : Continuous d := (continuous_inclusion i.val i.property.1).comp
    ((faceHomeomorph i.val).continuous.comp e.continuous)
  have hdinj : Function.Injective d := (inclusion_injective i.val i.property.1).comp
    ((faceHomeomorph i.val).injective.comp e.injective)
  obtain ⟨p, hp, hpc, hpci, hpinj, hpd⟩ := disk_partialEquiv n d (hd.isClosedEmbedding hdinj).isEmbedding
  have hds (x : {x : Fin n → ℝ // x ∈ Metric.closedBall 0 1}) :
      Function.support (d x).val = (↑i.val : Set V) ↔ x.val ∈ Metric.ball 0 1 :=
    (face_support_iff i.val i.property.1 (e x)).trans (he x)
  have hdr : Set.range d =
      {k : Realization V | Function.support k.val ⊆ (↑i.val : Set V)} := by
    rw [← inclusion_range i.val i.property.1]
    ext k
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨faceHomeomorph i.val (e x), rfl⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := ((faceHomeomorph i.val).surjective.comp e.surjective) a
      exact ⟨x, congrArg (inclusion i.val i.property.1) hx⟩
  refine ⟨p, hp, hpc, hpci, hpinj, ?_, ?_⟩
  · rw [← hdr]
    ext k
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hpd ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, hpd x⟩
  · ext k
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hpd ⟨x, Metric.ball_subset_closedBall hx⟩]
      exact (hds _).mpr hx
    · intro hk
      have hks : k ∈ Set.range d := by rw [hdr]; exact hk.subset
      obtain ⟨x, rfl⟩ := hks
      exact ⟨x.val, (hds x).mp hk, hpd x⟩


-- Proof 1.1 and 3.1: each point has exactly one nonempty finite support chain.
theorem support_cell {V : Type} [Finite V] [PartialOrder V] (k : Realization V) :
    ∃ (n : ℕ) (i : {σ : Finset V // Chain σ ∧ σ.card = n + 1}),
      Function.support k.val = (↑i.val : Set V) := by
  classical
  let σ := k.property.1.toFinset
  have hmem (v : V) : v ∈ σ ↔ k.val v ≠ 0 := by simp [σ]
  have hn : σ.Nonempty := by
    by_contra h
    have hz : k.val = 0 := by
      funext v
      have hv : v ∉ σ := by simpa [Finset.not_nonempty_iff_eq_empty.mp h]
      change k.val v = 0
      simpa only [hmem, not_not] using hv
    have hf := k.property.2.2.1
    rw [hz] at hf
    change finsum (fun _ : V => (0 : ℝ)) = 1 at hf
    simpa using hf
  have hc : Chain σ := by
    intro v hv w hw
    exact k.property.2.2.2 v w ((hmem v).mp hv) ((hmem w).mp hw)
  refine ⟨σ.card - 1, ⟨σ, hc, ?_⟩, ?_⟩
  · have := Finset.card_pos.mpr hn
    omega
  · exact (k.property.1.coe_toFinset).symm

-- Proof 4.1--6.1: Mathlib's finite-CW constructor packages attachment,
-- closure-finiteness and weak topology from the characteristic maps. We use
-- its finite version because every cell is indexed by a subset of finite V.
-- This replaces a separate skeleton quotient construction in 4.1--5.1.
-- Proof 7.1: finiteness is proved for this very structure, by finite cell indices.
theorem finite_cw_from_disks (disk : DiskParametrizations)
    (V : Type) [Finite V] [PartialOrder V] :
    letI : TopologicalSpace (Realization V) := weakTopology V
    ∃ c : Topology.CWComplex (Set.univ : Set (Realization V)),
      letI : Topology.CWComplex (Set.univ : Set (Realization V)) := c
      Topology.CWComplex.Finite (Set.univ : Set (Realization V)) ∧
      ∀ n : ℕ,
        ∃ e : Topology.CWComplex.cell (Set.univ : Set (Realization V)) n ≃
          {σ : Finset V // Chain σ ∧ σ.card = n + 1},
        ∀ i : Topology.CWComplex.cell (Set.univ : Set (Realization V)) n,
          Topology.CWComplex.openCell (C := (Set.univ : Set (Realization V)))
            (D := (∅ : Set (Realization V))) n i =
            {k : Realization V | Function.support k.val = (↑(e i).val : Set V)} := by
  classical
  letI : TopologicalSpace (Realization V) := weakTopology V
  let cell (n : ℕ) := {σ : Finset V // Chain σ ∧ σ.card = n + 1}
  have hm : ∀ n (i : cell n), ∃ p : PartialEquiv (Fin n → ℝ) (Realization V),
      p.source = Metric.ball 0 1 ∧
      ContinuousOn p (Metric.closedBall 0 1) ∧
      ContinuousOn p.symm p.target ∧
      Set.InjOn p (Metric.closedBall 0 1) ∧
      p '' Metric.closedBall 0 1 =
        {k : Realization V | Function.support k.val ⊆ (↑i.val : Set V)} ∧
      p '' Metric.ball 0 1 =
        {k : Realization V | Function.support k.val = (↑i.val : Set V)} :=
    characteristic_maps disk V
  choose p hp hpc hpci hpinj hpclosed hpopen using hm
  have hfinite (n : ℕ) : Finite (cell n) := inferInstance
  letI : Fintype V := Fintype.ofFinite V
  have hevent : ∀ᶠ n in Filter.atTop, IsEmpty (cell n) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨Fintype.card V, ?_⟩
    intro n hn
    exact ⟨fun i => by have hle := Finset.card_le_univ i.val; have hi := i.property.2; omega⟩
  have hdisjoint : (Set.univ : Set (Σ n, cell n)).PairwiseDisjoint
      (fun ni => p ni.1 ni.2 '' Metric.ball 0 1) := by
    intro a _ b _ hne
    change Disjoint (p a.1 a.2 '' Metric.ball 0 1) (p b.1 b.2 '' Metric.ball 0 1)
    rw [hpopen, hpopen]
    apply Set.disjoint_left.mpr
    intro k hka hkb
    have hs : a.2.val = b.2.val := by
      apply Finset.coe_injective
      exact hka.symm.trans hkb
    have hn : a.1 = b.1 := by
      have ha := a.2.property.2
      have hb := b.2.property.2
      rw [hs] at ha
      omega
    obtain ⟨an, ai⟩ := a
    obtain ⟨bn, bi⟩ := b
    dsimp only at hn hs
    subst bn
    exact hne (congrArg (Sigma.mk an) (Subtype.ext hs))
  have hboundary : ∀ n (i : cell n),
      Set.MapsTo (p n i) (Metric.sphere 0 1)
        (⋃ (m < n) (j : cell m), p m j '' Metric.closedBall 0 1) := by
    intro n i x hx
    have hxc : x ∈ Metric.closedBall (0 : Fin n → ℝ) 1 := Metric.sphere_subset_closedBall hx
    have hks : Function.support (p n i x).val ⊆ (↑i.val : Set V) := by
      have hkc : p n i x ∈ p n i '' Metric.closedBall 0 1 := ⟨x, hxc, rfl⟩
      rw [hpclosed] at hkc
      exact hkc
    have hkne : Function.support (p n i x).val ≠ (↑i.val : Set V) := by
      intro heq
      have hko : p n i x ∈ p n i '' Metric.ball 0 1 := by rw [hpopen]; exact heq
      obtain ⟨y, hy, he⟩ := hko
      have hxy : y = x := hpinj n i (Metric.ball_subset_closedBall hy) hxc he
      subst y
      have := Metric.mem_ball.mp hy
      have := Metric.mem_sphere.mp hx
      linarith
    obtain ⟨m, j, hj⟩ := support_cell (p n i x)
    have hsub : j.val ⊆ i.val := by
      intro v hv
      exact hks (by rw [hj]; exact hv)
    have hneq : j.val ≠ i.val := by
      intro he
      exact hkne (by rw [hj, he])
    have hlt : m < n := by
      have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
      have hi := i.property.2
      have hjc := j.property.2
      omega
    exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hlt, Set.mem_iUnion.mpr
      ⟨j, by rw [hpclosed m j]; exact hj.subset⟩⟩⟩
  have hunion : (⋃ (n : ℕ) (i : cell n), p n i '' Metric.closedBall 0 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro k
    obtain ⟨n, i, hi⟩ := support_cell k
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨i, by rw [hpclosed]; exact hi.subset⟩⟩
  let c := Topology.CWComplex.mkFinite (Set.univ : Set (Realization V))
    cell p hevent hfinite hp hpc hpci hdisjoint hboundary hunion
  refine ⟨c, ?_, ?_⟩
  · exact Topology.CWComplex.finite_mkFinite _ cell p hevent hfinite hp hpc hpci
      hdisjoint hboundary hunion
  · intro n
    refine ⟨Equiv.refl _, ?_⟩
    intro i
    exact hpopen n i

end FiniteOrderBarycentric
/-- Conditional integration only: the sole remaining standalone input is the
closed-ball simplex parametrization. This theorem does not assume its conclusion
as a fresh axiom; the input is a universally quantified explicit hypothesis.
The driver must prove FiniteSimplexBallCharacteristicHomeomorph before the
requested unconditional endpoint can be closed. -/
theorem FiniteOrderBarycentric.parent_from_disks
    (disk : FiniteOrderBarycentric.DiskParametrizations) :
    (∀ (V : Type) [Finite V] [PartialOrder V]
  (G : Type) [Group G] [Finite G] [MulAction G V],
  (∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w) →
  let chain : Finset V → Prop := fun σ =>
    ∀ v ∈ σ, ∀ w ∈ σ, v ≤ w ∨ w ≤ v;
  let K : Type := {a : V → Real //
    Set.Finite (Function.support a) ∧
    (∀ v : V, 0 ≤ a v) ∧ finsum a = 1 ∧
    ∀ v w : V, a v ≠ 0 → a w ≠ 0 → v ≤ w ∨ w ≤ v};
  let simplex : Finset V → Type := fun σ =>
    {a : V → Real // (∀ v : V, v ∉ σ → a v = 0) ∧
      (∀ v : V, 0 ≤ a v) ∧ finsum a = 1};
  letI : TopologicalSpace G := ⊥;
  ∃ tK : TopologicalSpace K,
    letI : TopologicalSpace K := tK;
    (∀ U : Set K, IsOpen U ↔
      ∀ σ : Finset V, chain σ →
        IsOpen {a : simplex σ | ∃ k : K,
          Subtype.val k = Subtype.val a ∧ k ∈ U}) ∧
    ∃ actionK : MulAction G K,
      letI : MulAction G K := actionK;
      (∀ (g : G) (a : K) (v : V),
        Subtype.val (g • a) (g • v) = Subtype.val a v) ∧
      ContinuousSMul G K ∧
      ∃ cK : Topology.CWComplex (Set.univ : Set K),
        letI : Topology.CWComplex (Set.univ : Set K) := cK;
        Topology.CWComplex.Finite (Set.univ : Set K) ∧
        ∀ n : Nat,
          ∃ e : Topology.CWComplex.cell (Set.univ : Set K) n ≃
            {σ : Finset V // chain σ ∧ Finset.card σ = n + 1},
          ∀ i : Topology.CWComplex.cell (Set.univ : Set K) n,
            Topology.CWComplex.openCell (C := (Set.univ : Set K))
              (D := (∅ : Set K)) n i =
              {k : K | Function.support (Subtype.val k) =
                (↑(Subtype.val (e i)) : Set V)}) :=
by
  intro V _ _ G _ _ _ hord
  refine ⟨FiniteOrderBarycentric.weakTopology V, ?_⟩
  refine ⟨FiniteOrderBarycentric.weakTopology_criterion V,
    FiniteOrderBarycentric.coordinateAction G hord, ?_⟩
  refine ⟨FiniteOrderBarycentric.coordinateAction_formula G hord,
    FiniteOrderBarycentric.coordinateAction_continuous G hord, ?_⟩
  exact FiniteOrderBarycentric.finite_cw_from_disks disk V

#print axioms FiniteOrderBarycentric.parent_from_disks
