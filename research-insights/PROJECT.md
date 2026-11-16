# Project

## NormalizerQuotients: Presentation groups, parabolics and normalizer quotients

Prerequisite; compiled and axiom-checked.

### Article

N(W,J)=Norm_W(W_J)/W_J, N(A,J)=Norm_A(A_J)/A_J, and N(P,J) is the image of P∩Norm_A(A_J) in N(A,J).

[Equations (1.2), PDF p.1, and (1.7), PDF p.3; standard parabolics in §2.3, PDF p.5](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

Work in ZFC. Let S be finite, m a Coxeter matrix, W its Coxeter presentation, A its Artin braid presentation, π:A→W the standard generator map, and P=ker π. For J⊆S use the standard generated subgroups W_J,A_J. Put N(W,J)=Norm_W(W_J)/W_J, N(A,J)=Norm_A(A_J)/A_J, and N(P,J)=image(P∩Norm_A(A_J)→N(A,J)). Normalizers mean setwise conjugation stabilizers. A finite Coxeter product is a finite partition of S with all cross-factor labels 2. Finite rank means finite S and does not mean finite W.

[Definition; report Potential solution 01, Immediate dependencies D-data](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-def-normaliser-quotients-artin-tits-normalisers)

### Lean translation

Translation source: article. The article defines these quotients in (1.2), PDF p.1, and the pure normalizer image in (1.7), PDF p.3, with standard generated parabolics in §2.3. Checked input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, via its local Markdown copy: no finding marks these definitions defective. The finding pdf-normaliser-surjectivity-proof concerns the proof of Lemma 2.8, not this definition. The reused declarations use the presentation-defined Coxeter and Artin groups, standard parabolics, setwise conjugation normalizers, and the quotient image of the pure subgroup intersection; no spherical hypothesis is imposed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
def NormalizerQuotients : (I : Type) → (M : CoxeterMatrix I) → (J : Set I) → Prod Type (Prod Type (Subgroup (ArtinNormalisers.Artin.normalizerQuotient M J))) := fun (I : Type) (M : CoxeterMatrix I) (J : Set I) => (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J, ArtinNormalisers.Artin.normalizerQuotient M J, ArtinNormalisers.Artin.pureNormalizerImage M J)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: ExistingNormalizerQuotient, ExistingPureNormalizerImage, MathlibCoxeterMatrix, ExistingCoxeterNormalizerQuotient, MathlibSubgroup (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/NormalizerQuotients.json), [proof](ResearchProofs/NormalizerQuotients.lean), [compilation evidence](evidence/NormalizerQuotients-compile.json).

## RelativeProductConeComplement: Canonical finite-rank geometry and the product-cone complement

Prerequisite; compiled and axiom-checked.

### Article

E_J=Θ_J is given by vanishing on the J simple roots. The relative arrangement has distinct proper restrictions, and X_J^C=(Cone(J)°×Cone(J)°)\⋃(H×H), with interiors relative to Θ_J. When W is finite this is the complement of the complexified restricted hyperplanes in Θ_J⊗C.

[§2.2 and (2.2), PDF pp.4–5; §3.1, (3.1)–(3.3), PDF p.7; (3.26) and spherical specialization, PDF p.13](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

For finite S use V=⊕_{s∈S}Rα_s, B(α_s,α_s)=1, B(α_s,α_t)=−cos(π/m_st), with −1 at ∞; s(v)=v−2B(v,α_s)α_s and contragredient dual action. Let Φ={wα_s}, U=⋃_{w∈W}w C̄, C̄={f:f(α_s)≥0}, E_J={f:f(α_j)=0 for j∈J}, I_J=int_{E_J}(U∩E_J). Let H^J be the SET of distinct proper root-hyperplane restrictions to E_J. Define X_J=(I_J×I_J)\⋃_{H∈H^J}(H×H) with the inherited topology, or z=x+iy with x,y∈I_J. For finite W, I_J=E_J and this is the usual full complexified central-arrangement complement. N(W,J) acts diagonally via the induced dual action. Outside spherical type the cone conditions must be retained.

[Definition; see also def-relative-cone-artin-tits-normalisers, Definition; report Research question 01, relative-model-definitions, and Potential solution 01, D-geometry](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-def-relative-complement-artin-tits-normalisers)

### Lean translation

Translation source: article. The selected original endpoint exists in the frozen v3 article https://arxiv.org/pdf/2509.21915v3: standard geometric and contragredient representations in §2.2, PDF pp.4–5; the relative subspace, cone and SET of distinct proper restricted hyperplanes in §3.1, (3.1)–(3.3), PDF p.7; the product-cone complement and spherical specialization in (3.26), PDF p.13, with the induced normalizer-quotient action immediately following. Checked input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, using its complete local Markdown copy. No finding marks this definition defective. In particular, pdf-unrestricted-finite-cw corrects the finite-CW assertion in Remark 3.27, not (3.26), and the relative local-finiteness proof defect does not invalidate the complement definition. Accordingly the source is article. The explicit finite-rank convention is preserved by Finite S, without assuming Finite M.Group. The value packages the actual subtype carrier, its inherited product/subspace topology, the diagonal action of N(W,J), and the conditional spherical equalities. It reuses the existing RelativeCone for the relative interior of the union of translates of the closed dominant chamber; ArtinNormalisers.Theorem18.relativeSubspace and restrictedArrangement for E_J and the distinct proper restrictions; and quotientRepresentation for the induced dual action. These use V = S →₀ Real and the canonical geometric form CoxeterMatrix.geometricForm, with diagonal 1 and off-diagonal −cos(π/m), including −1 when m = 0 denotes infinity, and contragredience with the inverse group element. Both relative cone interior conditions remain in Xset for arbitrary finite rank. Only under Finite M.Group are the interior and full-space equalities asserted. The existing complementSet is the real/imaginary-coordinate model of the full complexified central-arrangement complement, via (x,y) ↦ x + iy. No finite-CW claim, open conjecture, or spherical assumption on the general definition is added. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
def RelativeProductConeComplement : (S : Type) → [Finite S] → (M : CoxeterMatrix S) → (J : Set S) →
    let E := ArtinNormalisers.Theorem18.relativeSubspace J
    let C : Set E := (RelativeCone M J).1
    let I : Set E := interior C
    let A := ArtinNormalisers.Theorem18.restrictedArrangement M J
    let Xset : Set (E × E) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)}
    Sigma fun X : Type =>
    PProd (TopologicalSpace X) (PProd (MulAction (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) X)
      (Finite (CoxeterMatrix.Group M) → I = Set.univ ∧ Xset = ArtinNormalisers.Theorem18.complementSet M J)) := fun S _ M J => by
  classical
  let E := ArtinNormalisers.Theorem18.relativeSubspace J
  let C : Set E := (RelativeCone M J).1
  let I : Set E := interior C
  let A := ArtinNormalisers.Theorem18.restrictedArrangement M J
  let Xset : Set (E × E) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)}
  let X := {p : E × E // p ∈ Xset}
  let rho := ArtinNormalisers.Theorem18.normalizerRepresentation M J
  have hC (w : ArtinNormalisers.Theorem18.CoxeterNormalizer M J) (f : E)
      (hf : f ∈ C) : rho w f ∈ C := by
    rcases hf with ⟨u, g, hg, he⟩
    refine ⟨w.val * u, g, hg, ?_⟩
    change ArtinNormalisers.Theorem18.dualAction M (w.val * u) g =
      ArtinNormalisers.Theorem18.dualAction M w.val f.val
    rw [map_mul, mul_apply_eq_comp, he]
  have hI (w : ArtinNormalisers.Theorem18.CoxeterNormalizer M J) (f : E)
      (hf : f ∈ I) : rho w f ∈ I := by
    let e : Homeomorph E E :=
      { toFun := rho w
        invFun := rho w⁻¹
        left_inv := fun x => by simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        right_inv := fun x => by simp only [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        continuous_toFun := ArtinNormalisers.Theorem18.continuous_normalizerRepresentation M J w
        continuous_invFun := ArtinNormalisers.Theorem18.continuous_normalizerRepresentation M J w⁻¹ }
    have hp : e ⁻¹' C = C := by
      ext x
      constructor
      · intro hx
        have h := hC w⁻¹ (rho w x) hx
        simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] using h
      · exact hC w x
    change f ∈ e ⁻¹' interior C
    rw [Homeomorph.preimage_interior, hp]
    exact hf
  have hX (q : ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) (p : X) :
      (ArtinNormalisers.Theorem18.quotientRepresentation M J q p.val.1,
       ArtinNormalisers.Theorem18.quotientRepresentation M J q p.val.2) ∈ Xset := by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective
      ((ArtinNormalisers.Artin.coxeterParabolic M J).subgroupOf
        (ArtinNormalisers.Theorem18.CoxeterNormalizer M J)) q
    change (rho w p.val.1, rho w p.val.2) ∈ Xset
    refine ⟨hI w p.val.1 p.property.1, hI w p.val.2 p.property.2.1, ?_⟩
    apply (ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J _).mp
    exact ArtinNormalisers.Theorem18.normalizer_preserves_complement M J w
      ((ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J p.val).mpr p.property.2.2)
  let action : MulAction (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) X :=
    { smul := fun q p => ⟨_, hX q p⟩
      one_smul := fun p => by
        apply Subtype.ext
        change (ArtinNormalisers.Theorem18.quotientRepresentation M J 1 p.val.1,
          ArtinNormalisers.Theorem18.quotientRepresentation M J 1 p.val.2) = p.val
        simp only [map_one, one_apply_eq_self]
        cases p with
        | mk p hp => cases p; rfl
      mul_smul := fun q r p => by
        apply Subtype.ext
        change (ArtinNormalisers.Theorem18.quotientRepresentation M J (q * r) p.val.1,
          ArtinNormalisers.Theorem18.quotientRepresentation M J (q * r) p.val.2) =
          (ArtinNormalisers.Theorem18.quotientRepresentation M J q
            (ArtinNormalisers.Theorem18.quotientRepresentation M J r p.val.1),
           ArtinNormalisers.Theorem18.quotientRepresentation M J q
            (ArtinNormalisers.Theorem18.quotientRepresentation M J r p.val.2))
        simp only [map_mul, mul_apply_eq_comp] }
  refine ⟨X, inferInstance, action, ?_⟩
  intro hfinite
  letI := hfinite
  have hc : C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro f
    obtain ⟨u, hu⟩ := ArtinNormalisers.Landmark1.exists_dominant_dualAction M f.val
    refine ⟨u⁻¹, ArtinNormalisers.Theorem18.dualAction M u f.val, hu, ?_⟩
    simp only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hi : I = Set.univ := by simp only [I, hc, interior_univ]
  refine ⟨hi, ?_⟩
  ext p
  change (p.1 ∈ I ∧ p.2 ∈ I ∧ ∀ H ∈ A, ¬(p.1 ∈ H ∧ p.2 ∈ H)) ↔
    p ∈ ArtinNormalisers.Theorem18.complementSet M J
  rw [hi]
  simp only [Set.mem_univ, true_and]
  exact (ArtinNormalisers.Theorem18.mem_complementSet_iff_arrangement M J p).symm
```

Immediate internal dependencies: NormalizerQuotients.

Existing repository dependencies: ExistingRelativeCone.

Immediate external dependencies: ExistingRelativeSubspace, ExistingRestrictedArrangement, ExistingSphericalComplement, ExistingParabolicFixedSubspace, ExistingComplementSet, ExistingComplementArrangement, ExistingDualAction, ExistingCoxeterNormalizer, ExistingNormalizerRepresentation, ExistingContinuousNormalizerRepresentation, ExistingQuotientRepresentation, ExistingNormalizerComplementPreservation, ExistingDominantOrbit, ExistingDominantChamber, ExistingCoxeterParabolic, ExistingCoxeterNormalizerQuotient, MathlibHomeomorphInterior, MathlibQuotientSurjective, MathlibQuotientProjection, MathlibMapMul, MathlibMapOne, MathlibMulApply, MathlibOneApply, MathlibInvMul, MathlibMulInv, MathlibInteriorUniv, MathlibSetUniv, MathlibMemUniv, MathlibSubgroupOf, MathlibCoxeterGroup (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/RelativeProductConeComplement.json), [proof](ResearchProofs/RelativeProductConeComplement.lean), [compilation evidence](evidence/RelativeProductConeComplement-compile.json).

## AlgebraicNormalizerExactSequence: The actual algebraic normalizer exact sequence in arbitrary type

Prerequisite; compiled and axiom-checked.

### Article

π induces N(A,J)→N(W,J) and 1→N(P,J)→N(A,J)→N(W,J)→1 is exact.

[Lemma 2.8 and (2.9), PDF p.6; use the corrected portal supplier for the omitted surjectivity justification](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

Let $(W,S)$ be a finite-rank Coxeter system, $A$ its Artin–Tits group, $\pi:A\to W$ the standard projection and $P=\ker\pi$. For a subset $J\subseteq S$, let $W_J$ and $A_J$ be the standard parabolic subgroups. Write $N(W,J)=\operatorname{Norm}_W(W_J)/W_J$, $N(A,J)=\operatorname{Norm}_A(A_J)/A_J$, and let $N(P,J)$ be the image of $P\cap\operatorname{Norm}_A(A_J)$ in $N(A,J)$. Then $\pi$ induces $\overline\pi:N(A,J)\to N(W,J)$ and the sequence $1\to N(P,J)\to N(A,J)\xrightarrow{\overline\pi}N(W,J)\to1$ is exact. Here exactness means that the inclusion $N(P,J)\hookrightarrow N(A,J)$ is injective, its image equals $\ker\overline\pi$, and $\overline\pi$ is surjective.

[Statement, including terminal surjectivity; corrected supplier fills the omitted lift argument](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-normaliser-exact-artin-tits-normalisers)

### Lean translation

Translation source: article. Original endpoint: https://arxiv.org/pdf/2509.21915v3, Lemma 2.8 and (2.9), PDF p.6; conventions (1.2), (1.7), and §2.2–2.3. Checked input.defectReport using its local Markdown copy: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, finding pdf-normaliser-surjectivity-proof. It reports an omitted surjectivity argument in the proof, not a defective theorem statement. Its correction supplies a minimal Coxeter representative and its positive Artin lift; the asserted short exact sequence is unchanged. Therefore the original article endpoint is retained. This algebraic endpoint has arbitrary Coxeter type and arbitrary index set, without finite-rank or spherical hypotheses. The canonical induced map is ArtinNormalisers.Artin.normalizerQuotientMap; N(P,J) is ArtinNormalisers.Artin.pureNormalizerImage, the image of the pure subgroup intersection in the Artin normalizer quotient. The three conjuncts express injectivity, equality of image and kernel, and terminal surjectivity, exactly as in the existing declaration ArtinNormalisers.Artin.lemma_2_8. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AlgebraicNormalizerExactSequence : ∀ (I : Type) (M : CoxeterMatrix I) (J : Set I), Function.Injective (ArtinNormalisers.Artin.pureNormalizerInclusion M J) ∧ MonoidHom.range (ArtinNormalisers.Artin.pureNormalizerInclusion M J) = MonoidHom.ker (ArtinNormalisers.Artin.normalizerQuotientMap M J) ∧ Function.Surjective (ArtinNormalisers.Artin.normalizerQuotientMap M J)
```

Immediate internal dependencies: NormalizerQuotients.

Existing repository dependencies: none.

Immediate external dependencies: ExistingAlgebraicExactSequence (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AlgebraicNormalizerExactSequence.json), [proof](ResearchProofs/AlgebraicNormalizerExactSequence.lean), [compilation evidence](evidence/AlgebraicNormalizerExactSequence-compile.json).

## SphericalNormalizerModels: Reuse the complete spherical Theorem 1.8

Prerequisite; compiled and axiom-checked.

### Article

Assume W is a finite Coxeter group and x∈X_J^C. The algebraic and covering short exact sequences are isomorphic, giving N(P,J)≅π₁(X_J^C,x), N(A,J)≅π₁(X_J^C/N(W,J),x̄), and both indicated K(π,1) conclusions.

[Theorem 1.8 and (1.5)–(1.7), PDF p.3; Theorem 6.7 and (6.8), PDF p.26; Corollary 6.14, PDF p.27](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

Assume the Axiom of Choice. Let $(W,S)$ be a finite-rank spherical Coxeter system, meaning that $S$ is finite and $W$ is finite, and let $J\subseteq S$. Let $A$ be the associated Artin–Tits group, $\pi:A\to W$ its standard projection, and $P=\ker\pi$. For $G=W,A$, let $G_J$ be the subgroup generated by the standard generators indexed by $J$, and define $N(G,J)=\operatorname{Norm}_G(G_J)/G_J$, where $\operatorname{Norm}_G(G_J)=\{g\in G:gG_Jg^{-1}=G_J\}$. Let $N(P,J)$ be the image of $P\cap\operatorname{Norm}_A(A_J)$ in $N(A,J)$.

Let $\Theta_J$ be the subspace of the real dual reflection representation on which the simple roots indexed by $J$ vanish, and let $\mathcal H^J$ consist of the distinct hyperplanes obtained by restricting to $\Theta_J$ those root hyperplanes that do not contain it. In spherical type, the relative complexified complement is $X=\mathcal X_J^{\mathbb C}=(\Theta_J\otimes_{\mathbb R}\mathbb C)\setminus\bigcup_{H\in\mathcal H^J}(H\otimes_{\mathbb R}\mathbb C)$, with its subspace topology. The action of $N(W,J)$ on $X$ is the complex-linear extension of $(nW_J)\cdot f=nf$, where $(nf)(v)=f(n^{-1}v)$ for $f\in\Theta_J$, $v$ in the real root space and $n\in\operatorname{Norm}_W(W_J)$. It is independent of the representative and preserves $X$. For $x\in X$, let $\bar x$ be its image in $X/N(W,J)$ under this action.

The algebraic exact sequence $1\to N(P,J)\to N(A,J)\to N(W,J)\to1$ is isomorphic to the covering exact sequence $1\to\pi_1(X,x)\to\pi_1(X/N(W,J),\bar x)\to N(W,J)\to1$, with the identity on $N(W,J)$. In particular, $N(P,J)\cong\pi_1(X,x)$ and $N(A,J)\cong\pi_1(X/N(W,J),\bar x)$. Moreover, $X$ is a $K(N(P,J),1)$ and $X/N(W,J)$ is a $K(N(A,J),1)$: here $K(G,1)$ means a path-connected space whose fundamental group is isomorphic to $G$ and whose homotopy groups in all degrees at least two vanish. Fundamental groups use first-path-first multiplication.

[Statement; all basepoints and the complete extension comparison](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-thm-main-kpi-summary-artin-tits-normalisers)

### Lean translation

Translation source: article. Original endpoint: https://arxiv.org/pdf/2509.21915v3, Theorem 1.8 and (1.5)–(1.7), PDF p.3; Theorem 6.7 and diagram (6.8), PDF p.26; Corollary 6.14, PDF p.27. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings reports this theorem statement defective. In particular, pdf-normaliser-surjectivity-proof concerns the omitted proof argument in Lemma 2.8, not its statement; pdf-unrestricted-finite-cw concerns unrestricted Remark 3.27, not the spherical K(pi,1) assertion here. Therefore retain the article endpoint. The reused positiveNormalizerDiagram states both actual short exact rows, both normalizer/fundamental-group isomorphisms, and both commuting squares with the identity on N(W,J); its opposite fundamental groups implement first-path-first multiplication. The groups are the presentation-defined normalizer quotients, and the pure group is the image of the pure-normalizer intersection. Complement is the full relative restricted-arrangement complement, valid here because the actual Coxeter group is finite; OrbitSpace and orbitProjection use its induced normalizer-quotient action and quotient topology. Both literal TauCeti predicates include path connectedness, the required fundamental-group isomorphism and vanishing of every higher homotopy group. All subsets and all complement basepoints are quantified; no additional finite-CW conclusion or ribbon-path formula is inserted. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SphericalNormalizerModels : ∀ (I : Type) (M : CoxeterMatrix I) [Finite (CoxeterMatrix.Group M)]
  (J : Set I) (x : ArtinNormalisers.Theorem18.Complement M J),
  ArtinNormalisers.Deligne5.positiveNormalizerDiagram M J x ∧
  TauCeti.IsEilenbergMacLaneSpaceOne
    (ArtinNormalisers.Artin.pureNormalizerImage M J)
    (ArtinNormalisers.Theorem18.Complement M J) x ∧
  TauCeti.IsEilenbergMacLaneSpaceOne
    (ArtinNormalisers.Artin.normalizerQuotient M J)
    (ArtinNormalisers.Theorem18.OrbitSpace M J)
    (ArtinNormalisers.Theorem18.orbitProjection M J x)
```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, AlgebraicNormalizerExactSequence.

Existing repository dependencies: none.

Immediate external dependencies: ExistingSphericalTheorem, ExistingAllBasepoints, ExistingSphericalDiagrams, TauCetiAsphericity, TauCetiKpiOne, MathlibFundamentalGroup, MathlibHomotopyGroup, ExistingPositiveSphericalDiagram (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SphericalNormalizerModels.json), [proof](ResearchProofs/SphericalNormalizerModels.lean), [compilation evidence](evidence/SphericalNormalizerModels-compile.json).

## SphericalFiniteEquivariantSalvettiModels: Finite equivariant Salvetti models and quotient comparison

Prerequisite; pending.

### Article

In the spherical setting X_J^C has a finite Salvetti classifying model for N(P,J), compatible with the N(W,J)-action; its quotient gives a finite classifying model for N(A,J).

[Remark 6.15, PDF p.27; the unrestricted finiteness assertion of Remark 3.27, PDF p.13, is not used](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

Assume the Axiom of Choice. Let $(W,S)$ be a finite-rank spherical Coxeter system and $J\subseteq S$. Let $A$ be its Artin–Tits group, $P$ its pure subgroup, and $N(P,J),N(A,J)$ and $G=N(W,J)$ the normaliser quotients, with $N(P,J)$ the image of $P\cap\operatorname{Norm}_A(A_J)$ in $N(A,J)$. Put $E=\Theta_J$, let $\mathcal H^J$ be the relative hyperplane arrangement, and put $X=\mathcal X_J^{\mathbb C}$.

Choose the finite Salvetti CW model $K=\operatorname{Sal}(E,\mathcal H^J)$ to be the weak geometric realization of the order complex of the incident-facet/chamber poset. It admits a $G$-equivariant homotopy equivalence $f:K\to X$. The induced map $\bar f:K/G\to X/G$ is a homotopy equivalence and its source is a finite CW complex. Here equivariance means $f(gk)=g f(k)$; the homotopy equivalences are ordinary homotopy equivalences and orbit spaces have the quotient topology. Consequently $K$ and $K/G$ are finite classifying-space models for $N(P,J)$ and $N(A,J)$ respectively. A finite CW complex has finitely many cells, and a $K(H,1)$ is a nonempty path-connected space with fundamental group isomorphic to $H$ and trivial homotopy groups in degrees at least two.

[Statement; finite incident-facet/chamber order complex and its quotient](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-rem-finite-classifying-complexes-artin-tits-normalisers)

### Lean translation

Translation source: article. Original endpoint: https://arxiv.org/pdf/2509.21915v3, Remark 6.15, PDF p.27, and the paragraph after Theorem 1.8, PDF p.3. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None marks the spherical statement of Remark 6.15 defective. Finding pdf-unrestricted-finite-cw concerns the unrestricted assertion in Remark 3.27, PDF p.13; its correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” The selected spherical endpoint is therefore retained as article. The user direction to treat the report as the original source for the four new results does not replace this existing article prerequisite. Both finite rank and finiteness of the actual Coxeter group are explicit. The imported geometric declarations specify the canonical relative subspace, retained roots, complement and induced contragredient normalizer-quotient action. Sign fibers over all retained roots define precisely the facets of the distinct proper restricted arrangement; proportional root equations do not create extra facets. P is the incident facet/chamber poset, ordered by facet incidence and inclusion of localized chambers. K consists of finite-support barycentric functions on its chains; the displayed open-set condition specifies the weak geometric-realization topology using its Euclidean simplices. The action transports both facets and chambers and permutes barycentric coordinates. Both homotopy equivalences are ordinary homotopy equivalences, the first is G-equivariant, and the displayed square identifies the second as its induced orbit map. The orbit space has the quotient topology. Both actual CW structures are finite, and both classifying-space assertions include a basepoint, path connectedness, the specified fundamental group and all higher homotopy groups trivial, through the existing TauCeti predicate. Choice is available in the ambient Lean foundations. No nonspherical finiteness assertion is included. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SphericalFiniteEquivariantSalvettiModels : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S)
  [Finite (CoxeterMatrix.Group M)] (J : Set S),
let E := ArtinNormalisers.Theorem18.relativeSubspace J;
let R := ArtinNormalisers.Theorem18.retainedRoots M J;
let sign : Real → Int := fun t => if t < 0 then -1 else if t = 0 then 0 else 1;
let facet : Set E → Prop := fun F =>
  ∃ x : E, F = {y : E | ∀ r ∈ R, sign (y.val r) = sign (x.val r)};
let chamber : Set E → Prop := fun C =>
  facet C ∧ ∀ x ∈ C, ∀ r ∈ R, x.val r ≠ 0;
let localized : Set E → Set E → Set E := fun F C =>
  {x : E | ∀ r ∈ R, (∀ y ∈ F, y.val r = 0) →
    ∀ y ∈ C, sign (x.val r) = sign (y.val r)};
let P : Type := {p : Set E × Set E //
  facet p.1 ∧ chamber p.2 ∧ p.1 ⊆ closure p.2};
let order : P → P → Prop := fun p q =>
  p.val.1 ⊆ closure q.val.1 ∧
  localized p.val.1 p.val.2 ⊆ localized q.val.1 q.val.2;
let chain : Finset P → Prop := fun σ =>
  ∀ p ∈ σ, ∀ q ∈ σ, order p q ∨ order q p;
let K : Type := {a : P → Real //
  (Function.support a).Finite ∧ (∀ p : P, 0 ≤ a p) ∧ finsum a = 1 ∧
  ∀ p q : P, a p ≠ 0 → a q ≠ 0 → order p q ∨ order q p};
let simplex : Finset P → Type := fun σ =>
  {a : P → Real // (∀ p : P, p ∉ σ → a p = 0) ∧
    (∀ p : P, 0 ≤ a p) ∧ finsum a = 1};
let G := ArtinNormalisers.Artin.coxeterNormalizerQuotient M J;
let X := ArtinNormalisers.Theorem18.Complement M J;
let Y := ArtinNormalisers.Theorem18.OrbitSpace M J;
let ρ := ArtinNormalisers.Theorem18.quotientRepresentation M J;
∃ tK : TopologicalSpace K,
  letI : TopologicalSpace K := tK;
  (∀ U : Set K, IsOpen U ↔
    ∀ σ : Finset P, chain σ →
      IsOpen {a : simplex σ | ∃ k : K, k.val = a.val ∧ k ∈ U}) ∧
  ∃ action : MulAction G K,
    letI : MulAction G K := action;
    (∀ (g : G) (k : K) (p q : P),
      q.val.1 = (ρ g) '' p.val.1 →
      q.val.2 = (ρ g) '' p.val.2 → (g • k).val q = k.val p) ∧
    (∀ g : G, Continuous (fun k : K => g • k)) ∧
    ∃ cK : Topology.CWComplex (Set.univ : Set K),
      letI : Topology.CWComplex (Set.univ : Set K) := cK;
      Topology.CWComplex.Finite (Set.univ : Set K) ∧
      ∃ f : ContinuousMap.HomotopyEquiv K X,
        (∀ (g : G) (k : K), f (g • k) = g • f k) ∧
        let Q := Quotient (MulAction.orbitRel G K);
        ∃ cQ : Topology.CWComplex (Set.univ : Set Q),
          letI : Topology.CWComplex (Set.univ : Set Q) := cQ;
          Topology.CWComplex.Finite (Set.univ : Set Q) ∧
          ∃ fbar : ContinuousMap.HomotopyEquiv Q Y,
            (∀ k : K,
              fbar (Quotient.mk (MulAction.orbitRel G K) k) =
                ArtinNormalisers.Theorem18.orbitProjection M J (f k)) ∧
            (∃ k : K, TauCeti.IsEilenbergMacLaneSpaceOne
              (ArtinNormalisers.Artin.pureNormalizerImage M J) K k) ∧
            (∃ q : Q, TauCeti.IsEilenbergMacLaneSpaceOne
              (ArtinNormalisers.Artin.normalizerQuotient M J) Q q)
```

Immediate internal dependencies: RelativeProductConeComplement, SphericalNormalizerModels, FiniteArrangementEquivariantSalvettiComparison.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SphericalFiniteEquivariantSalvettiModels.json), [proof](ResearchProofs/SphericalFiniteEquivariantSalvettiModels.lean), [compilation evidence](evidence/SphericalFiniteEquivariantSalvettiModels-compile.json).

## OrlikSolomonAlgebra: Rational Orlik–Solomon algebra and normalizer action

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For a finite central arrangement A of distinct proper hyperplanes in a finite-dimensional real vector space, let OS_Q(A)=Λ_Q(e_H:H∈A)/I, where I is generated by exterior boundaries ∂(e_H1⋯e_Hp) for dependent selections, dependence meaning codim(⋂H_i)<p. A linear arrangement automorphism g acts by e_H↦e_{gH}. For a group G of such automorphisms, OS_Q(A)^G denotes the fixed graded subalgebra.

[Research insight 01 · Normalizer cohomology from the restricted intersection lattice, Immediate dependencies D-os-definition and Insight](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected item OrlikSolomonAlgebra has item.article = null: no original frozen-v3 article endpoint is supplied. The user explicitly directs the portal for results absent from the article. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, immediate dependency D-os-definition and the stated normalizer action/fixed-algebra convention. Checked input.defectReport at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects using its complete local report: none of its ten findings concerns this definition, so no statement correction is invoked. The definition is expressed as a presentation predicate on a rational graded algebra B, its surjective generator map q, grading, automorphism action and fixed graded subalgebra: the kernel is exactly the two-sided ideal generated by all alternating exterior boundaries with intersection codimension smaller than the selection length. Thus it specifies the quotient up to its canonical presentation isomorphism, including its induced grading and action. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
def OrlikSolomonAlgebra : (V : Type _) → [AddCommGroup V] → [Module Real V] →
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
  Subalgebra Rat B → Prop := fun V _ _ _ A _ _ G _ ρ hρ B _ _ q degree action fixed =>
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
  Nonempty (GradedAlgebra (fun n : Nat => Submodule.comap fixed.val.toLinearMap (degree n)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: Mathlib_ExteriorAlgebra, Mathlib_ExteriorAlgebra_ι, Mathlib_ExteriorAlgebra_exteriorPower, Mathlib_Finsupp_single, Mathlib_Finset_sum, Mathlib_Finset_univ, Mathlib_Module_finrank, Mathlib_TwoSidedIdeal, Mathlib_TwoSidedIdeal_span, Mathlib_TwoSidedIdeal_ker, Mathlib_Submodule_map, Mathlib_Submodule_comap, Mathlib_GradedAlgebra, Lean_List_eraseIdx, Lean_List_prod, Lean_List_map, Lean_List_get (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/OrlikSolomonAlgebra.json), [proof](ResearchProofs/OrlikSolomonAlgebra.lean), [compilation evidence](evidence/OrlikSolomonAlgebra-compile.json).

## ComplexOrlikSolomonComparison: Finite-arrangement complex logarithmic cohomology comparison

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For a finite complex central hyperplane arrangement A with complement M, the logarithmic map OS_C(A)→H*(M;C), e_H↦[dα_H/(2πi α_H)] for ker α_H=H, is a graded-algebra isomorphism. For a linear arrangement automorphism use the left cohomological action g·u=(g⁻¹)*u; then g sends the generator for H to that for gH. This is the classical complex comparison; rational descent is a separate requested result.

[Research insight 01, Immediate dependencies D-os-comparison; Orlik–Solomon §5, Theorem 5.2, printed p.185, and Corollary 5.7, p.186](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. ComplexOrlikSolomonComparison has item.article = null: there is no selected original frozen-v3 article statement. The user explicitly directs: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Immediate dependencies D-os-comparison; the cited classical endpoint is Orlik–Solomon §5, Theorem 5.2, printed p.185, and Corollary 5.7, p.186. Checked all ten findings in the local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this comparison statement, so no correction is invoked. The target B is ordinary complex singular cohomology, specified by its exact cocycle quotients, internal graded direct sum, constant unit and Alexander–Whitney cup product. The normalized logarithmic class is specified by logarithm-lift increments divided by 2πi; this is the singular representative of dα_H/(2πi α_H), with positive-circle period one. The quotient source uses the complex exterior-boundary presentation, including the full codimension dependence convention. The displayed algebra equivalence preserves every degree, and each arrangement automorphism acts by inverse pullback and sends the H generator to the gH generator. Rational descent is not asserted. The rational real-arrangement prerequisite OrlikSolomonAlgebra is not silently substituted for the general complex-arrangement presentation. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ComplexOrlikSolomonComparison : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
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
let F := A →₀ Complex;
let E := ExteriorAlgebra Complex F;
let e : A → E := fun H => ExteriorAlgebra.ι Complex (Finsupp.single H (1 : Complex));
let boundary : List A → E := fun hs =>
  Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
    ((-1 : Complex) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)));
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
let I : TwoSidedIdeal E := TwoSidedIdeal.span
  {x : E | ∃ hs : List A, dependent hs ∧ boundary hs = x};
let rel : E → E → Prop := fun x y => x - y ∈ I;
let OS := RingQuot rel;
let π : E →ₐ[Complex] OS := RingQuot.mkAlgHom Complex rel;
let OSdegree : Nat → Submodule Complex OS := fun n =>
  Submodule.map π.toLinearMap (ExteriorAlgebra.exteriorPower Complex n F);
∃ (B : Type) (_ : Ring B) (_ : Algebra Complex B)
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) ∧
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) ∧
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) ∧
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) ∧
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) ∧
  ∃ Φ : OS ≃ₐ[Complex] B,
    (∀ n : Nat, Submodule.map Φ.toLinearMap (OSdegree n) = LinearMap.range (cl n)) ∧
    (∀ H : A, ∃ ω : Z 1,
      Φ (π (e H)) = cl 1 ω ∧
      ∀ σ : simplex 1,
        (∃ L : ContinuousMap (Δ 1) Complex,
          ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
        ∀ L : ContinuousMap (Δ 1) Complex,
          (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
          ω.val σ =
            (L (Convexity.StdSimplex.single (1 : Fin 2)) -
             L (Convexity.StdSimplex.single (0 : Fin 2))) /
            (2 * (Real.pi : Complex) * Complex.I)) ∧
    (∀ (g : V ≃L[Complex] V) (p : Equiv.Perm A)
       (hp : ∀ H : A, (p H).val = Submodule.map g.toLinearMap H.val),
      let invM : ContinuousMap M M :=
        ⟨fun z => ⟨g.symm z.val, fun H hz =>
          z.property (p H) (by
            rw [hp H]
            exact ⟨g.symm z.val, hz, by simp⟩)⟩,
         by
           apply Continuous.subtype_mk
           exact Continuous.comp g.symm.continuous continuous_subtype_val⟩;
      ∃ T : B ≃ₐ[Complex] B,
        (∀ (n : Nat) (c : Z n), ∃ c' : Z n,
          (∀ σ : simplex n, c'.val σ = c.val (ContinuousMap.comp invM σ)) ∧
          T (cl n c) = cl n c') ∧
        (∀ H : A, T (Φ (π (e H))) = Φ (π (e (p H)))))
```

Immediate internal dependencies: OrlikSolomonAlgebra, SingularComplexCupAlgebra, NormalizedLogarithmicSingularCocycles, BrieskornSingularGenerationRelations, ArrangementNBCSingularIndependence.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRingQuotMkAlgHom, MathlibRingQuotLiftAlgHom, MathlibRingQuotLiftApply, MathlibRingQuotSurjective, MathlibRingQuotRel, MathlibAlgEquivOfBijective, MathlibTwoSidedIdeal, MathlibRingQuot, MathlibSubmoduleMap, MathlibAlgHomToLinearMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ComplexOrlikSolomonComparison.json), [proof](ResearchProofs/ComplexOrlikSolomonComparison.lean), [compilation evidence](evidence/ComplexOrlikSolomonComparison-compile.json).

## ArrangementLatticeCharacter: Fixed-lattice cohomological trace formula

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For a finite central complex arrangement A, let M be its complement, L its reverse-inclusion intersection lattice and g a linear arrangement automorphism. The character formula is Σ_k tr(g|H^k(M;C))t^k = Σ_{X∈L^g} μ_{L^g}(0̂,X)(−t)^{r_L(X)}. Möbius values are computed in the fixed poset L^g, and ranks in the full lattice L. For g=1 it gives the usual Poincaré polynomial. The rational specialization in insight 01 requires its rational equivariant comparison; it is not assumed as an additional input.

[Research insight 01, Immediate dependencies D-lattice-character; Orlik–Solomon Theorem 4.8 and Remark 4.9, printed p.182; Corollary 5.7, p.186](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. ArrangementLatticeCharacter has item.article = null, so there is no original frozen-v3 article statement for this selected result. The user explicitly directs the portal for results absent from the article. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Immediate dependencies D-lattice-character; its cited classical source is Orlik–Solomon, Theorem 4.8 and Remark 4.9, printed p.182, and Corollary 5.7, p.186. Checked the complete local copy of input.defectReport at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this character formula, so no statement correction is invoked. The arrangement is a finite set of distinct codimension-one complex linear subspaces, without an essentiality or finite-order hypothesis. H is ordinary complex singular cohomology specified by cocycles modulo coboundaries; T is induced by inverse pullback. L and Lg have reverse-inclusion order; the character formula uses IncidenceAlgebra.mu on Lg and ambient complex codimensions from L. Formal power-series equality states the displayed generating-function identity in every degree. The final conjunct is its identity-element Poincaré specialization using the full lattice. No rational equivariant comparison is assumed or asserted. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ArrangementLatticeCharacter : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(g : V ≃L[Complex] V) →
(hg : ∀ H : A, Submodule.map g.toLinearMap H.val ∈ A) →
letI : (p : Prop) → Decidable p := Classical.propDecidable;
letI : DecidableEq (Submodule Complex V) := Classical.decEq _;
letI : Fintype A := Fintype.ofFinite A;
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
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
let H := fun n : Nat => Z n ⧸ boundaries n;
let invM : ContinuousMap M M :=
  ⟨fun z => ⟨g.symm z.val, fun K hz =>
    z.property ⟨Submodule.map g.toLinearMap K.val, hg K⟩
      ⟨g.symm z.val, hz, by simp⟩⟩,
   by
     apply Continuous.subtype_mk
     exact Continuous.comp g.symm.continuous continuous_subtype_val⟩;
let flats : Finset (Submodule Complex V) :=
  Finset.image (fun S : Finset A => iInf (fun K : S => K.val.val)) Finset.univ;
let fixed : Finset (Submodule Complex V) :=
  Finset.filter (fun X => Submodule.map g.toLinearMap X = X) flats;
let L := OrderDual {X : Submodule Complex V // X ∈ flats};
let Lg := OrderDual {X : Submodule Complex V // X ∈ fixed};
letI : Fintype L := Fintype.ofFinset flats (fun _ => Iff.rfl);
letI : Fintype Lg := Fintype.ofFinset fixed (fun _ => Iff.rfl);
letI : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder;
letI : LocallyFiniteOrder Lg := Fintype.toLocallyFiniteOrder;
let zeroL : L := ⟨⊤, by
  apply Finset.mem_image.mpr
  exact ⟨∅, Finset.mem_univ _, by simp⟩⟩;
let zeroLg : Lg := ⟨⊤, by
  apply Finset.mem_filter.mpr
  exact ⟨zeroL.property, by simp⟩⟩;
let rank := fun X : Submodule Complex V => Module.finrank Complex (V ⧸ X);
let poincare : PowerSeries Complex := PowerSeries.mk
  (fun n => ((Module.finrank Complex (H n) : Nat) : Complex));
(∀ n : Nat, FiniteDimensional Complex (H n)) ∧
(∃ T : (n : Nat) → H n ≃ₗ[Complex] H n,
  (∀ (n : Nat) (c : Z n), ∃ c' : Z n,
    (∀ σ : simplex n, c'.val σ = c.val (ContinuousMap.comp invM σ)) ∧
    T n ((boundaries n).mkQ c) = (boundaries n).mkQ c') ∧
  (PowerSeries.mk (fun n => LinearMap.trace Complex (H n) (T n).toLinearMap) :
    PowerSeries Complex) =
    Finset.sum (Finset.univ : Finset Lg)
      (fun X => PowerSeries.C ((IncidenceAlgebra.mu Int zeroLg X : Int) : Complex) *
        (-(PowerSeries.X : PowerSeries Complex)) ^ rank X.val)) ∧
poincare = Finset.sum (Finset.univ : Finset L)
  (fun X => PowerSeries.C ((IncidenceAlgebra.mu Int zeroL X : Int) : Complex) *
    (-(PowerSeries.X : PowerSeries Complex)) ^ rank X.val)
```

Immediate internal dependencies: OrlikSolomonAlgebra, ComplexOrlikSolomonComparison.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ArrangementLatticeCharacter.json), [proof](ResearchProofs/ArrangementLatticeCharacter.lean), [compilation evidence](evidence/ArrangementLatticeCharacter-compile.json).

## ClassifyingSpaceRationalCohomology: Multiplicative group/classifying-space cohomology and scalar extension

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For a group Λ and an actual classifying CW model BΛ, group cohomology with trivial Q coefficients is naturally its singular cohomology as a graded rational algebra, with the matching cup-product diagonal. On a finite CW homotopy model rational cohomology is finite-dimensional and bounded, and extension Q→C commutes with cohomology. For C* choose the rational winding class evaluating to 1 on a positive circle; its complex image is dz/(2πiz). These hypotheses are needed to use the complex arrangement comparison rationally.

[Research insight 01, Immediate dependencies D-group-cohomology, D-cohomology-basics and D-circle-generator](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. Portal endpoint: item.article is null, and input.request explicitly directs: 'Treat the report as the original statement for new results; cite direct report URL and precise section/entry names.' Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Immediate dependencies D-group-cohomology, D-cohomology-basics and D-circle-generator. The available local copy of input.defectReport (https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects) was checked; none of its ten findings reports this endpoint's statement defective. Group cohomology is expressed by ordinary bar-nerve cochains with trivial rational coefficients, using the same front/back cup formula as singular cochains. MulOpposite on mathlib's fundamental group preserves first-path-first multiplication. The normalized logarithmic class is specified by continuous logarithm increments, representing dz/(2*pi*i*z). [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassifyingSpaceRationalCohomology : let simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n);
let front := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact h } : Fin (p + 1) →o Fin (p + q + 1));
let back := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact Nat.add_le_add_left h p } :
      Fin (q + 1) →o Fin (p + q + 1));
let cup := fun (K : Type) [Field K] (S : SSet.{0}) (p q : ℕ)
  (a : cochains K S p) (b : cochains K S q) =>
  fun s : simplices S (p + q) =>
    a (S.map (Opposite.op (front p q)) s) * b (S.map (Opposite.op (back p q)) s);
let multiplicative := fun (S T : SSet.{0})
  (e : ∀ n : ℕ, cohomology ℚ S n ≃ₗ[ℚ] cohomology ℚ T n) =>
  (∃ (a : cycles ℚ S 0) (b : cycles ℚ T 0),
    (∀ s, a.val s = 1) ∧ (∀ t, b.val t = 1) ∧
    e 0 (classOf ℚ S 0 a) = classOf ℚ T 0 b) ∧
  (∀ (p q : ℕ) (a : cycles ℚ S p) (b : cycles ℚ S q)
      (a' : cycles ℚ T p) (b' : cycles ℚ T q),
    e p (classOf ℚ S p a) = classOf ℚ T p a' →
    e q (classOf ℚ S q b) = classOf ℚ T q b' →
    ∃ (c : cycles ℚ S (p + q)) (c' : cycles ℚ T (p + q)),
      c.val = cup ℚ S p q a.val b.val ∧
      c'.val = cup ℚ T p q a'.val b'.val ∧
      e (p + q) (classOf ℚ S (p + q) c) = classOf ℚ T (p + q) c');
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X;
(∃ comparison : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
    TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
    (MulOpposite (FundamentalGroup B b) ≃* G) →
    ∀ n : ℕ, cohomology ℚ (groupNerve G) n ≃ₗ[ℚ] cohomology ℚ (singular B) n,
  (∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
     (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
     (e : MulOpposite (FundamentalGroup B b) ≃* G),
     multiplicative (groupNerve G) (singular B) (comparison G B b h cw e)) ∧
  (∀ (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
     (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
     (cwB : Topology.CWComplex (Set.univ : Set B))
     (cwC : Topology.CWComplex (Set.univ : Set C))
     (eB : MulOpposite (FundamentalGroup B b) ≃* G) (eC : MulOpposite (FundamentalGroup C c) ≃* H)
     (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
     eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) = a.comp eB.toMonoidHom →
     ∀ (n : ℕ) (u : cycles ℚ (groupNerve H) n) (v : cycles ℚ (singular C) n),
       comparison H C c hC cwC eC n (classOf ℚ (groupNerve H) n u) =
         classOf ℚ (singular C) n v →
       ∃ (u' : cycles ℚ (groupNerve G) n) (v' : cycles ℚ (singular B) n),
         u'.val = (fun s => u.val
           ((CategoryTheory.nerveMap
             (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H)
               (MonoidHom.op a))).app (Opposite.op (SimplexCategory.mk n)) s)) ∧
         v'.val = (fun s => v.val
           ((TopCat.toSSet.map (TopCat.ofHom f)).app
             (Opposite.op (SimplexCategory.mk n)) s)) ∧
         comparison G B b hB cwB eB n (classOf ℚ (groupNerve G) n u') =
           classOf ℚ (singular B) n v')) ∧
(∀ X : TopCat.{0},
  (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)) →
  (∀ n : ℕ, FiniteDimensional ℚ (cohomology ℚ (singular X) n)) ∧
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cohomology ℚ (singular X) n)) ∧
  (∃ extension : ∀ n : ℕ,
      TensorProduct ℚ ℂ (cohomology ℚ (singular X) n) ≃ₗ[ℂ]
        cohomology ℂ (singular X) n,
    ∀ (n : ℕ) (a : cycles ℚ (singular X) n),
      ∃ b : cycles ℂ (singular X) n,
        b.val = (fun s => (a.val s : ℂ)) ∧
        ∀ z : ℂ,
          extension n (TensorProduct.tmul ℚ z (classOf ℚ (singular X) n a)) =
            z • classOf ℂ (singular X) n b)) ∧
(let Cstar := TopCat.of { z : ℂ // z ≠ 0 };
 let S := singular Cstar;
 let simplex := TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1));
 ∃ (positiveCircle : simplices S 1) (winding : cycles ℚ S 1)
   (complexWinding logarithmic : cycles ℂ S 1),
   (∀ t : Convexity.StdSimplex ℝ (Fin 2),
     (simplex positiveCircle t).val =
       Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ))) ∧
   winding.val positiveCircle = 1 ∧
   classOf ℚ S 1 winding ≠ 0 ∧
   (∀ a : cycles ℚ S 1,
     classOf ℚ S 1 a = (a.val positiveCircle) • classOf ℚ S 1 winding) ∧
   complexWinding.val = (fun s => (winding.val s : ℂ)) ∧
   classOf ℂ S 1 complexWinding = classOf ℂ S 1 logarithmic ∧
   (∀ s : simplices S 1,
     ∃ L : ContinuousMap (Convexity.StdSimplex ℝ (Fin 2)) ℂ,
       (∀ t, Complex.exp (L t) = (simplex s t).val) ∧
       logarithmic.val s =
         (L (Convexity.StdSimplex.single (1 : Fin 2)) -
          L (Convexity.StdSimplex.single (0 : Fin 2))) /
           (2 * (Real.pi : ℂ) * Complex.I)))
```

Immediate internal dependencies: AsphericalSingularNerveComparison, FiniteCWSingularCohomologyPairing, PuncturedComplexLineDegreeOneExactness.

Existing repository dependencies: none.

Immediate external dependencies: MathlibFinSumUnivTwo, CSRC-Batteries-326acdf3e624b9, CSRC-Batteries-87bb40543d2e20, CSRC-TauCeti-d764e0f4982771, SourceBundle-44dd52d1c6ccb99b, SourceBundle-663a929da672d5f2 (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ClassifyingSpaceRationalCohomology.json), [proof](ResearchProofs/ClassifyingSpaceRationalCohomology.lean), [compilation evidence](evidence/ClassifyingSpaceRationalCohomology-compile.json).

## FiniteHomologyEulerInterfaces: Finite-model homology, Mayer–Vietoris and ordinary Euler characteristic

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Singular homology with Q coefficients is functorial and homotopy invariant. A finite CW model gives finite-dimensional homology zero above a finite degree. For an open cover by A and B, Mayer–Vietoris uses the inclusion map (i_*,-j_*) from their intersection. For a finite CW complex χ is the alternating cell count and alternating rational Betti sum, invariant under homotopy. For a group admitting a finite K(Λ,1), χ(Λ) means this ordinary Euler characteristic. These statements do not imply finite CW type merely from local finiteness or from being a retract.

[Research insight 02 · Vanishing Euler characteristic outside the zero-dimensional case, Immediate dependencies homology-functoriality-and-finiteness, mayer-vietoris, euler-characteristic and betti-polynomial-convention](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected item FiniteHomologyEulerInterfaces has no original article endpoint (item.article is null). The user explicitly directs use of the Alphabeta report as the original source for new results: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependencies homology-functoriality-and-finiteness, mayer-vietoris, euler-characteristic and betti-polynomial-convention. Checked input.defectReport at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: finding pdf-unrestricted-finite-cw, Remark 3.27 (PDF p.13), rejects the inference from local finiteness to finite CW type. Its exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” The translation therefore requires an actual finite CW homotopy model for the homological finiteness conclusion and makes no finite-CW inference from local finiteness or from being a retract. The group Euler convention is expressed by the unique integer shared by all finite classifying models; the homology and polynomial conventions are ordinary, unreduced ones, with H_{-1}=0. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteHomologyEulerInterfaces : let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj (ModuleCat.of Rat Rat);
let bounded : TopCat.{0} → Prop := fun X =>
  (∀ n : Nat, Module.Finite Rat ((H n).obj X)) ∧
  ∃ N : Nat, ∀ n : Nat, N < n → CategoryTheory.Limits.IsZero ((H n).obj X);
let finiteModel : TopCat.{0} → Prop := fun X =>
  ∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
    letI : Topology.CWComplex (Set.univ : Set K) := c;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X K);
let betti : TopCat.{0} → Nat → Nat :=
  fun X n => Module.finrank Rat ((H n).obj X);
let poincare : TopCat.{0} → Polynomial Int :=
  fun X => finsum (fun n : Nat => Polynomial.monomial n (Int.ofNat (betti X n)));
let euler : TopCat.{0} → Int :=
  fun X => finsum (fun n : Nat => (-1 : Int) ^ n * Int.ofNat (betti X n));
let isKOne := fun (G : Type) [Group G] (X : TopCat.{0}) =>
  PathConnectedSpace X ∧ ∃ x : X,
    Nonempty (MulEquiv (FundamentalGroup X x) G) ∧
    ∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x);
((∀ (n : Nat) (X : TopCat.{0}),
    (H n).map (CategoryTheory.CategoryStruct.id X) =
      CategoryTheory.CategoryStruct.id ((H n).obj X)) ∧
 (∀ (n : Nat) (X Y Z : TopCat.{0}) (f : TopCat.Hom X Y) (g : TopCat.Hom Y Z),
    (H n).map (CategoryTheory.CategoryStruct.comp f g) =
      CategoryTheory.CategoryStruct.comp ((H n).map f) ((H n).map g)) ∧
 (∀ (n : Nat) (X Y : TopCat.{0}) (f g : TopCat.Hom X Y),
    Nonempty (TopCat.Homotopy f g) → (H n).map f = (H n).map g) ∧
 (∀ (n : Nat) (X Y : TopCat.{0}) (e : ContinuousMap.HomotopyEquiv X Y),
    CategoryTheory.IsIso ((H n).map (TopCat.ofHom e.toFun)))) ∧
(∀ X : TopCat.{0}, finiteModel X → bounded X) ∧
(∀ (X : TopCat.{0}) (A B : Set X),
  IsOpen A → IsOpen B → A ∪ B = Set.univ →
  let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B};
  let TA : TopCat.{0} := TopCat.of A;
  let TB : TopCat.{0} := TopCat.of B;
  let i : TopCat.Hom I TA := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left);
  let j : TopCat.Hom I TB := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right);
  let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let alpha := fun n : Nat =>
    LinearMap.prod (ModuleCat.Hom.hom ((H n).map i)) (-(ModuleCat.Hom.hom ((H n).map j)));
  let beta := fun n : Nat =>
    LinearMap.coprod (ModuleCat.Hom.hom ((H n).map a)) (ModuleCat.Hom.hom ((H n).map b));
  ∃ delta : (n : Nat) → ((H (n + 1)).obj X) →ₗ[Rat] ((H n).obj I),
    Function.Surjective (beta 0) ∧
    ∀ n : Nat,
      LinearMap.range (alpha n) = LinearMap.ker (beta n) ∧
      LinearMap.range (beta (n + 1)) = LinearMap.ker (delta n) ∧
      LinearMap.range (delta n) = LinearMap.ker (alpha n)) ∧
(∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
    euler X = finsum (fun n : Nat =>
      (-1 : Int) ^ n * Int.ofNat (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set X) n)))) ∧
(∀ (X Y : TopCat.{0}), finiteModel X → finiteModel Y →
  Nonempty (ContinuousMap.HomotopyEquiv X Y) → euler X = euler Y) ∧
(∀ X : TopCat.{0}, bounded X →
  (∀ n : Nat, AddMonoidAlgebra.coeff (poincare X) n = Int.ofNat (betti X n)) ∧
  Polynomial.eval (-1 : Int) (poincare X) = euler X) ∧
(let Hextended : Int → TopCat.{0} → ModuleCat.{0} Rat := fun k X =>
    match k with
    | Int.ofNat n => (H n).obj X
    | Int.negSucc _ => ModuleCat.of Rat (Fin 0 → Rat);
  ∀ X : TopCat.{0}, CategoryTheory.Limits.IsZero (Hextended (-1) X)) ∧
(∀ (G : Type) [Group G],
  (∃ X : TopCat.{0}, finiteModel X ∧ isKOne G X) →
  ∃! c : Int, ∀ X : TopCat.{0}, finiteModel X → isKOne G X → euler X = c)
```

Immediate internal dependencies: FiniteCWSingularHomologyEuler, SingularOpenCoverMayerVietoris, FiniteKOneRationalHomologyComparison.

Existing repository dependencies: none.

Immediate external dependencies: FiniteHomologyEulerInterfaces-source-83755fec04d3, FiniteHomologyEulerInterfaces-source-4507d3dee689 (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteHomologyEulerInterfaces.json), [proof](ResearchProofs/FiniteHomologyEulerInterfaces.lean), [compilation evidence](evidence/FiniteHomologyEulerInterfaces-compile.json).

## AffinePositiveRadical: Positive radical and spherical proper affine parabolics

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite, M a Coxeter matrix, Γ its connected diagram, and B its canonical real symmetric Coxeter form with diagonal 1 and nonpositive off-diagonal entries. Assume B is positive semidefinite and has nonzero radical. Then rad(B)=Rδ for a vector δ whose simple-root coefficients are all strictly positive; in particular the corank is one. Every proper principal submatrix is positive definite and every proper standard parabolic W_T is finite, including T=∅. These are clauses (1)–(2) used by the report; the separate diagram-domination clause is not needed for the four endpoints.

[Statement (1)–(2), with its raw connected positive-semidefinite singular hypotheses; Research question 01, immediate dependency of the same name](https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions)

### Lean translation

Translation source: portal. AffinePositiveRadical has item.article = null, so there is no original article statement to translate. The user also explicitly directs: “Treat the report as the original statement for new results”. Source: https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions, Statement (1) Positive radical and corank one, and (2) Proper principal submatrices and parabolics; Research question 01, immediate dependency of the same name, at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this endpoint, so no defect correction is invoked. The canonical CoxeterMatrix.geometricForm is symmetric with diagonal 1 and entries −cos(π/m); the Coxeter matrix entry 0 denotes infinity and gives −1. Diagram connectedness is expressed by nonemptiness and finite edge-path reachability, with edges exactly between distinct indices whose label differs from 2. LinearMap.ker B is the radical. The conclusions include full support of every nonzero radical vector, a positive spanning vector, exactly its positive scalar multiples as the positive radical vectors, and radical dimension one. Positivity on every nonzero vector supported in T states positive definiteness of the proper principal submatrix; this is vacuous for T empty. Finiteness uses the actual generated standard parabolic ArtinNormalisers.Artin.coxeterParabolic and includes T empty. Finite S does not assume finite W. Only selected clauses (1)–(2) are translated; the separate domination clause is outside this endpoint. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffinePositiveRadical : (S : Type) → [Finite S] → (M : CoxeterMatrix S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
let R : Submodule Real V := LinearMap.ker B;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ s t : S, s ≠ t → B (Finsupp.single s 1) (Finsupp.single t 1) ≤ 0) →
(∀ v : V, 0 ≤ B v v) →
R ≠ ⊥ →
(∀ x : V, x ∈ R → x ≠ 0 → ∀ s : S, x s ≠ 0) ∧
(∃ δ : V,
  (∀ s : S, 0 < δ s) ∧
  δ ∈ R ∧
  R = Submodule.span Real ({δ} : Set V) ∧
  Module.finrank Real R = 1 ∧
  (∀ x : V,
    (x ∈ R ∧ ∀ s : S, 0 < x s) ↔
    ∃ a : Real, 0 < a ∧ x = a • δ)) ∧
(∀ T : Set S, T ⊂ (Set.univ : Set S) →
  (∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) ∧
  Finite (ArtinNormalisers.Artin.coxeterParabolic M T))
```

Immediate internal dependencies: RelativeProductConeComplement, PositiveDefiniteCoxeterParabolicFinite.

Existing repository dependencies: none.

Immediate external dependencies: AffineRadical_e2b429e318154b6b, AffineRadical_f92fe304260de72b, AffineRadical_32e6fb8f772de4d0, AffineRadical_1e2da8595906f6fa, AffineRadical_5f75f37de611e939, AffinePositiveRadical-source-827cf7650d14, AffinePositiveRadical-source-5d278762bced, AffineRadical_0f0e7b832b84e04b, AffineRadical_ff6ad42843fa55f1 (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffinePositiveRadical.json), [proof](ResearchProofs/AffinePositiveRadical.lean), [compilation evidence](evidence/AffinePositiveRadical-compile.json).

## AffineSliceRealization: Canonical affine slice realization and alcove tiling

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite and Γ the connected diagram of a canonical Coxeter form B that is positive semidefinite of corank one. Let δ=Σδ_sα_s span rad(B) with all δ_s>0, and let W act contragrediently on the affine slice Eδ={f∈V*:f(δ)=1}. This is a faithful Euclidean simplex reflection realization, matching the standard affine type. The closed fundamental alcove is the simplex cut out by f(α_s)≥0; its W-translates tile Eδ with disjoint alcove interiors. The supplied source also identifies the matching affine Weyl realization. The tiling and canonical realization comparison are the clauses used here, not an Artin-normaliser conclusion.

[Statement (2)–(3), with the connected affine hypotheses of (1); report Research question 01, immediate dependency of the same name](https://alphabetamath.cc/item/thm-cg-affine-gram-classification-and-euclidean-realization)

### Lean translation

Translation source: portal. AffineSliceRealization has item.article = null, so there is no selected original article statement. The user explicitly directs: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. The selected portal endpoint is https://alphabetamath.cc/item/thm-cg-affine-gram-classification-and-euclidean-realization, Statement (2)–(3), under the connected positive-semidefinite corank-one hypotheses of (1). Its report attribution is https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research question 01, Immediate dependencies, math:thm-cg-affine-gram-classification-and-euclidean-realization. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none marks this endpoint defective, so no defect correction is invoked. Finite S means finite rank; no finiteness of W is assumed. CoxeterMatrix.geometricForm is the canonical form, with matrix entry 0 denoting infinity and off-diagonal value −1 in that case. The slice has the inherited canonical dual-coordinate topology, and act is required to be exactly ArtinNormalisers.Theorem18.dualAction, hence contragredient with the inverse element. The map j and its inner-product identity specify precisely the Euclidean metric dual to the radical-quotient form: Bx represents a slice direction and its pairing with By is B(x,y). The coordinate vertices, affine independence, all facets, unit-normal Gram matrix, generator reflections, affine relation, alcove intersections, tiling, strict fundamental domain, simple transitivity on alcoves, proper discontinuity, cocompactness through a compact covering domain, and separating-wall length formula are included. Support is defined intrinsically by membership in standard parabolics, and separating walls form a set of distinct hyperplanes. The matching crystallographic realization is specified intrinsically by a finite irreducible reduced crystallographic root system, its simple basis and highest root, the actual integer-level affine reflections, and a facet-labelled similarity intertwining the canonical action with a group isomorphism onto its affine Weyl group. The reflection-product orders and inward-normal Gram matrix equal the original Coxeter matrix and canonical form; this expresses matching affine type without requiring extra unprovided declarations for diagram names. Q is the algebraically generated coroot lattice, and the unique translation–finite-Weyl decomposition specifies Q∨ ⋊ W(Φ). The selected clauses (2)–(3) are translated as one theorem endpoint, using the internal declaration name AffineSliceRealization; no proof steps or Artin-normaliser assertion are supplied. The type expression was checked with the configured Lean toolchain and the four configured imports. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffineSliceRealization : (S : Type) → [Finite S] → (M : CoxeterMatrix S) →
letI : DecidableEq S := Classical.typeDecidableEq S;
let V := Finsupp S Real;
let D := ArtinNormalisers.Theorem18.Dual S;
let B := CoxeterMatrix.geometricForm M;
let W := CoxeterMatrix.Group M;
let α : S → V := fun s => Finsupp.single s 1;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ x : V, 0 ≤ B x x) →
Module.finrank Real (LinearMap.ker B) = 1 →
(δ : V) → (∀ s : S, 0 < δ s) →
LinearMap.ker B = Submodule.span Real ({δ} : Set V) →
let E := {f : D // f δ = 1};
let F := EuclideanSpace Real (Fin (Nat.card S - 1));
let H : S → Set E := fun s => {f | f.val (α s) = 0};
let A : Set E := {f | ∀ s : S, 0 < f.val (α s)};
let C : Set E := {f | ∀ s : S, 0 ≤ f.val (α s)};
let support : W → Set S := fun w =>
  {s | ∀ J : Set S, w ∈ ArtinNormalisers.Artin.coxeterParabolic M J → s ∈ J};
∃ (act : MonoidHom W (Equiv.Perm E))
  (j : AffineMap Real D F) (e : Homeomorph E F)
  (normal : S → F) (vertex : S → E),
  (∀ (w : W) (f : E),
    (act w f).val = ArtinNormalisers.Theorem18.dualAction M w f.val) ∧
  Function.Injective act ∧
  (∀ f : E, e f = j f.val) ∧
  (∀ x y : V,
    Inner.inner Real (j.linear (B x)) (j.linear (B y)) = B x y) ∧
  (∀ w : W, ∃ g : AffineIsometryEquiv Real F F,
    ∀ f : E, e (act w f) = g (e f)) ∧
  (∀ s : S, normal s = j.linear (B (α s))) ∧
  (∀ s t : S, Inner.inner Real (normal s) (normal t) = B (α s) (α t)) ∧
  (∀ (s : S) (f : E),
    e (act (CoxeterMatrix.simple M s) f) =
      e f - (2 * f.val (α s)) • normal s) ∧
  (∀ (s : S) (f : E), act (CoxeterMatrix.simple M s) f = f ↔ f ∈ H s) ∧
  (∀ (w : W) (s : S),
    Set.image (act w) (H s) =
      {f : E | f.val
        (CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem M) w (α s)) = 0}) ∧
  (∀ f : E, Finsupp.sum δ (fun s a => a * f.val (α s)) = 1) ∧
  (∀ s t : S, (vertex s).val (α t) = if t = s then (δ s)⁻¹ else 0) ∧
  (∀ s : S, ∃! f : E, ∀ t : S, t ≠ s → f.val (α t) = 0) ∧
  AffineIndependent Real (fun s : S => e (vertex s)) ∧
  Set.image e C = convexHull Real (Set.range (fun s : S => e (vertex s))) ∧
  (∀ s : S, Set.image e (C ∩ H s) =
    convexHull Real (Set.range (fun t : {t : S // t ≠ s} => e (vertex t.val)))) ∧
  closure A = C ∧ interior C = A ∧ Set.Nonempty A ∧ IsCompact C ∧
  (∀ (w : W) (f : E), f ∈ A → act w f = f → w = 1) ∧
  (∀ w u : W, w ≠ u →
    Disjoint (Set.image (act w) A) (Set.image (act u) A)) ∧
  (∀ w : W, Set.image (act w) C ∩ C =
    {f : E | f ∈ C ∧ ∀ s : S, s ∈ support w → f.val (α s) = 0}) ∧
  (∀ x : E, ∃ (w : W) (f : E), f ∈ C ∧ act w f = x) ∧
  (∀ (x y : E), x ∈ C → y ∈ C →
    (∃ w : W, act w x = y) → x = y) ∧
  Function.Injective (fun w : W => Set.image (act w) A) ∧
  (∀ K : Set E, IsCompact K →
    Set.Finite {w : W | Set.Nonempty (Set.image (act w) K ∩ K)}) ∧
  (let walls : Set (Set E) :=
      {L | ∃ (w : W) (s : S), L = Set.image (act w) (H s)};
   let separating : W → Set (Set E) := fun w =>
      {L | ∃ (v : W) (s : S),
        L = Set.image (act v) (H s) ∧
        (((∀ f : E, f ∈ A → 0 < (act v⁻¹ f).val (α s)) ∧
          (∀ f : E, f ∈ Set.image (act w) A → (act v⁻¹ f).val (α s) < 0)) ∨
         ((∀ f : E, f ∈ A → (act v⁻¹ f).val (α s) < 0) ∧
          (∀ f : E, f ∈ Set.image (act w) A → 0 < (act v⁻¹ f).val (α s))))};
   (∀ w : W, Set.Finite (separating w) ∧
     Nat.card {L : Set E // L ∈ separating w} =
       CoxeterSystem.length (CoxeterMatrix.toCoxeterSystem M) w) ∧
   (let O : Set E := {f | ∀ L : Set E, L ∈ walls → f ∉ L};
    ∀ (w : W) (f : E), f ∈ Set.image (act w) A →
      connectedComponentIn O f = Set.image (act w) A)) ∧
  ∃ (Φ : Set F) (s₀ : S)
    (β : Module.Basis {s : S // s ≠ s₀} Real F) (θ : F),
    Set.Finite Φ ∧ Set.Nonempty Φ ∧ (0 : F) ∉ Φ ∧
    Submodule.span Real Φ = ⊤ ∧
    (∀ a b : F, a ∈ Φ → b ∈ Φ →
      b - (2 * Inner.inner Real b a / Inner.inner Real a a) • a ∈ Φ) ∧
    (∀ a b : F, a ∈ Φ → b ∈ Φ →
      ∃ k : Int, 2 * Inner.inner Real b a / Inner.inner Real a a = (k : Real)) ∧
    (∀ a b : F, a ∈ Φ → b ∈ Φ → ∀ c : Real,
      b = c • a → c = 1 ∨ c = -1) ∧
    (∀ a b : Φ, Relation.ReflTransGen
      (fun x y : Φ => Inner.inner Real x.val y.val ≠ 0) a b) ∧
    (∀ i : {s : S // s ≠ s₀}, β i ∈ Φ) ∧
    (let positive : F → Prop := fun x =>
      ∃ c : Finsupp {s : S // s ≠ s₀} Int,
        (∀ i, 0 ≤ c i) ∧
        x = Finsupp.sum c (fun i k => (k : Real) • β i);
     θ ∈ Φ ∧ positive θ ∧
     (∀ a : F, a ∈ Φ → positive a ∨ positive (-a)) ∧
     (∀ a : F, a ∈ Φ → positive a → positive (θ - a))) ∧
    (let coroot : F → F := fun a => (2 / Inner.inner Real a a) • a;
     let reflection : F → Int → F → F := fun a k x =>
       x - (Inner.inner Real x a - (k : Real)) • coroot a;
     let Wfin : Subgroup (Equiv.Perm F) :=
       Subgroup.closure {g | ∃ a : F, a ∈ Φ ∧ ∀ x : F, g x = reflection a 0 x};
     let Wa : Subgroup (Equiv.Perm F) :=
       Subgroup.closure {g | ∃ a : F, a ∈ Φ ∧
         ∃ k : Int, ∀ x : F, g x = reflection a k x};
     let Q : AddSubgroup F := AddSubgroup.closure (Set.image coroot Φ);
     let AΦ : Set F := {x | (∀ i : {s : S // s ≠ s₀},
       0 < Inner.inner Real x (β i)) ∧ Inner.inner Real x θ < 1};
     let CΦ : Set F := {x | (∀ i : {s : S // s ≠ s₀},
       0 ≤ Inner.inner Real x (β i)) ∧ Inner.inner Real x θ ≤ 1};
     Set.Finite (Wfin : Set (Equiv.Perm F)) ∧
     (∀ g : Equiv.Perm F, g ∈ Wa ↔
       ∃! qu : Q × Wfin, ∀ x : F, g x = qu.1.val + qu.2.val x) ∧
     ∃ (h : AffineEquiv Real F F) (c : Real) (φ : MulEquiv W Wa),
       0 < c ∧
       (∀ x y : F, Dist.dist (h x) (h y) = c * Dist.dist x y) ∧
       (∀ (w : W) (f : E), h (e (act w f)) = (φ w).val (h (e f))) ∧
       Set.image h (Set.image e A) = AΦ ∧
       Set.image h (Set.image e C) = CΦ ∧
       (∀ s : S, Set.image h (Set.image e (H s)) =
         if hs : s = s₀ then {x : F | Inner.inner Real x θ = 1}
         else {x : F | Inner.inner Real x (β ⟨s, hs⟩) = 0}) ∧
       (∀ (s : S) (x : F), (φ (CoxeterMatrix.simple M s)).val x =
         if hs : s = s₀ then reflection θ 1 x else reflection (β ⟨s, hs⟩) 0 x) ∧
       (∀ s t : S,
         orderOf ((φ (CoxeterMatrix.simple M s)) * (φ (CoxeterMatrix.simple M t))) = M s t) ∧
       (let u : S → F := fun s =>
          if hs : s = s₀ then -(Norm.norm θ)⁻¹ • θ
          else (Norm.norm (β ⟨s, hs⟩))⁻¹ • β ⟨s, hs⟩;
        ∀ s t : S, Inner.inner Real (u s) (u t) = B (α s) (α t)))
```

Immediate internal dependencies: AffinePositiveRadical, AffineSliceEuclideanSimplex, AffineCrystallographicAlcoveModel, CrystallographicAffineAlcoveGeometry, FacetNormalGramSimplexSimilarity.

Existing repository dependencies: none.

Immediate external dependencies: AffineSliceGeometricRepresentation, ExistingDualAction, ExistingDominantStabilizer, AffineSliceDominantOrbitUniqueness (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffineSliceRealization.json), [proof](ResearchProofs/AffineSliceRealization.lean), [compilation evidence](evidence/AffineSliceRealization-compile.json).

## ChamberPointStabilizers: Canonical dual chamber stabilizers

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite, M a Coxeter matrix, W its Coxeter group, V the canonical real root space, and C={f∈V*: f(α_s)≥0 for all s∈S} its closed dual chamber. For every f∈C, Stab_W(f)=W_{S(f)}, where S(f)={s:f(α_s)=0}. If f=w f₀ with f₀∈C, then Stab_W(f)=w W_{S(f₀)} w⁻¹. No finite-W hypothesis is imposed. The existing Lean declaration dominant_fixed_iff actually has arbitrary index type and requires only the explicitly supplied nonnegative simple-root evaluations of f; use that proved declaration rather than the finite-W regular-point criterion.

[Statement, especially (4): Stab_W(f)=W_{S(f)} for f in the closed fundamental chamber](https://alphabetamath.cc/item/thm-cg-dual-chamber-intersections-and-point-stabilizers)

### Lean translation

Translation source: portal. ChamberPointStabilizers has item.article = null. The user explicitly directs the Alphabeta endpoint when no original article statement exists. Source: https://alphabetamath.cc/item/thm-cg-dual-chamber-intersections-and-point-stabilizers, Statement (4), Point stabilizers, with its Facts & Assumptions. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this endpoint, so no correction is invoked. The finite-rank hypothesis is retained; finite W is not assumed. The canonical dual action is contragredient, and zeroIndices f₀ is exactly the set of simple roots on which f₀ vanishes. The two pointwise membership equivalences express Stab_W(f₀) = W_{S(f₀)} and Stab_W(w f₀) = w W_{S(f₀)} w⁻¹. The first is precisely ArtinNormalisers.Landmark1.dominant_fixed_iff, whose actual scope allows arbitrary S and requires only the displayed nonnegative evaluations; the second uses the same action and conjugation convention. No finite-W regular-point criterion is substituted. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ChamberPointStabilizers : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S)
  (f₀ : ArtinNormalisers.Theorem18.Dual S),
  (∀ s : S, 0 ≤ f₀ (ArtinNormalisers.Theorem18.simpleRoot s)) →
  (∀ g : CoxeterMatrix.Group M,
    ArtinNormalisers.Theorem18.dualAction M g f₀ = f₀ ↔
      g ∈ ArtinNormalisers.Artin.coxeterParabolic M
        (ArtinNormalisers.Landmark1.zeroIndices f₀)) ∧
  (∀ w g : CoxeterMatrix.Group M,
    ArtinNormalisers.Theorem18.dualAction M g
        (ArtinNormalisers.Theorem18.dualAction M w f₀) =
      ArtinNormalisers.Theorem18.dualAction M w f₀ ↔
    w⁻¹ * g * w ∈ ArtinNormalisers.Artin.coxeterParabolic M
      (ArtinNormalisers.Landmark1.zeroIndices f₀))
```

Immediate internal dependencies: RelativeProductConeComplement.

Existing repository dependencies: none.

Immediate external dependencies: ExistingDominantStabilizer, ExistingDualAction, ExistingDominantChamber, ExistingZeroIndices, ExistingDualSpace, ExistingSimpleRoot, ExistingCoxeterParabolic, MathlibCoxeterGroup, MathlibMapMul, MathlibMapOne, MathlibMulApplyEqComp, MathlibOneApplyEqSelf, MathlibInvMulCancel, MathlibMulAssoc, MathlibMulInvCancelLeft (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ChamberPointStabilizers.json), [proof](ResearchProofs/ChamberPointStabilizers.lean), [compilation evidence](evidence/ChamberPointStabilizers-compile.json).

## PuncturedDiskAsphericity: Finitely punctured disks are wedges of circles

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let $k\in\mathbb N$, let $\operatorname{int}D^2=\{z\in\mathbb C:|z|<1\}$ be
the open unit disc and let $Q\subseteq\operatorname{int}D^2$ be a set of
$k$ distinct points. Then $\operatorname{int}D^2\setminus Q$ is homotopy
equivalent to a wedge of $k$ circles, and for each puncture there is a
positively oriented meridian loop such that these $k$ meridian classes form a
free basis of the fundamental group. Moreover $\pi_j(\operatorname{int}D^2
\setminus Q)=0$ for every $j\ge2$. For $k=0$ the wedge is a point and
$\operatorname{int}D^2$ is contractible. The same conclusions hold for
$\mathbb C$ minus $k$ points under the explicit radial homeomorphism
$h:\mathbb C\to\operatorname{int}D^2$, $h(w)=w/(1+|w|)$. No choice axiom is
used.

[Statement, including zero punctures and all higher homotopy groups](https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles)

### Lean translation

Translation source: portal. PuncturedDiskAsphericity has item.article = null. The user explicitly directs the Alphabeta endpoint when no original article statement exists. Source: https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles, Statement and Facts & Assumptions (the open disk, meridian orientations, zero-puncture convention, and radial map with its inverse). Checked all ten findings in input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, using its complete local Markdown copy; none concerns this result, so no defect correction is applied. An injective Fin k-indexed configuration expresses exactly k distinct punctures. The wedge is the topological quotient of k copies of Real/Int (AddCircle 1) and one basepoint, identifying precisely their basepoints; for k = 0 it is a point. Positive meridians are specified by counterclockwise small circles enclosing only the indexed puncture, transported to a common basepoint by paths; their classes are the images of the free generators under a group isomorphism. Higher homotopy vanishing is required at every basepoint. Both disk and plane conclusions, zero-puncture contractibility, and the radial homeomorphism restricted to punctured complements are included. The source restriction that no choice axiom is used is a requirement on an eventual proof, not an additional mathematical hypothesis; this endpoint translation provides no proof or claim about its axioms. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem PuncturedDiskAsphericity : let D : Type := {z : Complex // Norm.norm z < (1 : Real)};
∃ h : Homeomorph Complex D,
  (∀ w : Complex, (h w).val =
    w / Complex.ofReal (1 + Norm.norm w)) ∧
  (∀ z : D, h.symm z =
    z.val / Complex.ofReal (1 - Norm.norm z.val)) ∧
  ∀ k : Nat,
    let A : Type := Sum Unit (Fin k × AddCircle (1 : Real));
    let isBase : A → Prop := fun a =>
      match a with
      | Sum.inl _ => True
      | Sum.inr v => v.2 = 0;
    let W : Type := Quot (fun a b : A =>
      a = b ∨ (isBase a ∧ isBase b));
    let conclusions : Set Complex → (Fin k → Complex) → Prop := fun U p =>
      let X : Type := {z : Complex // z ∈ U ∧ z ∉ Set.range p};
      Nonempty (ContinuousMap.HomotopyEquiv X W) ∧
      (∃ b : X, ∃ e : MulEquiv (FreeGroup (Fin k)) (FundamentalGroup X b),
        ∀ i : Fin k, ∃ r : Real, 0 < r ∧
          (∀ z : Complex, Norm.norm (z - p i) ≤ r →
            z ∈ U ∧ ∀ j : Fin k, z = p j → j = i) ∧
          ∃ a : X, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path b a, ∃ c : Path a a,
            (∀ t : unitInterval,
              (c t).val = p i + Complex.ofReal r *
                Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
            e (FreeGroup.of i) =
              FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk
                  (Path.trans (Path.trans α c) (Path.symm α)))) ∧
      (∀ (x : X) (j : Nat), 2 ≤ j →
        Subsingleton (HomotopyGroup.Pi j X x)) ∧
      (k = 0 → ContractibleSpace X);
    (k = 0 → Nonempty (Homeomorph W Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i : Fin k, Norm.norm (p i) < (1 : Real)) →
      conclusions {z : Complex | Norm.norm z < (1 : Real)} p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      conclusions (Set.univ : Set Complex) p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph
        {z : Complex // z ∉ Set.range p}
        {z : Complex // Norm.norm z < (1 : Real) ∧
          z ∉ Set.range (fun i : Fin k => (h (p i)).val)},
        ∀ z : {z : Complex // z ∉ Set.range p},
          (hQ z).val = (h z.val).val)
```

Immediate internal dependencies: FinitePlanarRoundMeridianBouquetComparison.

Existing repository dependencies: none.

Immediate external dependencies: PuncturedProofExternal0001, PuncturedProofExternal0002, PuncturedProofExternal0003, PuncturedProofExternal0004, PuncturedProofExternal0909, PuncturedNumberedProofInspiration, PuncturedDiskAsphericity-source-d0b1c3e54677, PuncturedDiskAsphericity-source-2027cd590766, PuncturedDiskAsphericity-source-ae0224656a1d, PuncturedSquareBoundaryAdaptation, PuncturedGraphModule01, PuncturedGraphModule02, PuncturedGraphModule03, PuncturedGraphModule04, PuncturedGraphModule05, PuncturedGraphModule06, PuncturedGraphModule07, PuncturedGraphModule08, PuncturedFundamentalGroupHomotopyInvariance (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/PuncturedDiskAsphericity.json), [proof](ResearchProofs/PuncturedDiskAsphericity.lean), [compilation evidence](evidence/PuncturedDiskAsphericity-compile.json).

## ClassicalArtinCoverComparison: Classical product-complement covering and canonical realization comparison

Prerequisite; pending.

### Article

For J=∅ the ordinary arrangement complement has a free properly discontinuous W-action and the fundamental-group covering sequence identifies with 1→P→A→W→1.

[Introduction, (1.1), PDF p.1; §2.2, (2.2)–(2.4) and Artin/pure group discussion, PDF p.5](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

For a finite-rank Vinberg Coxeter realization, the ordinary product-complement covering identifies its π₁ sequence with 1→P→A→W→1 for the presentation-defined Artin and Coxeter groups, over the identity of W. The canonical dual reflection representation is a Vinberg realization. The Coxeter-system Salvetti comparison is W-equivariant and compares quotient homotopy types, so the ordinary spaces and quotients depend only on the Coxeter graph. This contains no nonempty-J normalizer comparison.

[Potential solution 01, Immediate dependency D-classical; Paris, printed pp.368–369, Theorem 1.2; Theorem 2.5, p.379; Corollaries 3.4–3.5, p.394](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: article. The original endpoint exists: https://arxiv.org/pdf/2509.21915v3, Introduction (1.1), PDF p.1, and §2.2, (2.2)–(2.4) and the Artin/pure-group discussion, PDF p.5. I checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings marks this classical J = ∅ statement defective. The finding pdf-normaliser-surjectivity-proof concerns the omitted proof argument for Lemma 2.8, not this endpoint or a defective theorem statement; pdf-unrestricted-finite-cw concerns Remark 3.27, and no finite-CW assertion is included here. Therefore the original article endpoint is selected. Finite S implements the user-directed finite-rank geometric convention and does not assume finite W. The standard geometric representation, its contragredient dual, the closed dominant chamber, the interior of the Tits cone, and the inherited product-complement topology are used explicitly. The existential action is pinned down by its diagonal dual-action formula. The orbit space has the quotient topology and its map is an actual quotient covering. Both rows are short exact and both comparison squares commute over the identity of the presentation-defined Coxeter group W, with P the kernel of the standard Artin projection. MulOpposite of mathlib FundamentalGroup implements the article’s left-to-right composition convention (§2.4, PDF p.6); the terminal homomorphism is the actual lifted-endpoint monodromy, with double opposite removed and without inverting its W label. The broader portal claims concerning arbitrary Vinberg realizations and Salvetti homotopy comparisons are not part of the selected original endpoint. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassicalArtinCoverComparison : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let W := CoxeterMatrix.Group M;
  let A := ArtinNormalisers.Artin.Group M;
  let P := ArtinNormalisers.Artin.pure M;
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {f | ∃ (w : W) (g : E), g ∈ C ∧
    ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set E := interior U;
  let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
    ∀ r ∈ ArtinNormalisers.Theorem18.roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)};
  ∃ action : MulAction W X,
    letI : MulAction W X := action;
    (∀ (w : W) (x : X),
      (w • x).val =
        (ArtinNormalisers.Theorem18.dualAction M w x.val.1,
         ArtinNormalisers.Theorem18.dualAction M w x.val.2)) ∧
    (∀ (w : W) (x : X), w • x = x → w = 1) ∧
    ProperlyDiscontinuousSMul W X ∧
    PathConnectedSpace X ∧
    let Q := Quotient (MulAction.orbitRel W X);
    let q : X → Q := Quotient.mk (MulAction.orbitRel W X);
    ∃ hp : IsQuotientCoveringMap q W,
      ∀ x : X,
        let inclusion : MulOpposite (FundamentalGroup X x) →*
            MulOpposite (FundamentalGroup Q (q x)) :=
          MonoidHom.op (FundamentalGroup.map ⟨q, Topology.IsQuotientMap.continuous (IsQuotientCoveringMap.toIsQuotientMap hp)⟩ x);
        let monodromy : MulOpposite (FundamentalGroup Q (q x)) →* W :=
          MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.opOp W)))
            (MonoidHom.op
              (IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x, rfl⟩));
        (Function.Injective (Subgroup.subtype P) ∧
          MonoidHom.range (Subgroup.subtype P) =
            MonoidHom.ker (ArtinNormalisers.Artin.projection M) ∧
          Function.Surjective (ArtinNormalisers.Artin.projection M)) ∧
        (Function.Injective inclusion ∧
          MonoidHom.range inclusion = MonoidHom.ker monodromy ∧
          Function.Surjective monodromy) ∧
        ∃ (eP : P ≃* MulOpposite (FundamentalGroup X x))
          (eA : A ≃* MulOpposite (FundamentalGroup Q (q x))),
          (∀ p : P, inclusion (eP p) = eA p.val) ∧
          (∀ a : A, monodromy (eA a) = ArtinNormalisers.Artin.projection M a)
```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, FiniteRankTitsCompactChambers, ClassicalTitsComplementPathConnected, ClassicalSalvettiPresentationComparison.

Existing repository dependencies: none.

Immediate external dependencies: CanonicalGeometricRepresentationUpstream, TauCetiArtinProjectionSurjective, TauCetiTransportFormula, ClassicalArtinCoverComparison-source-349b741e66ab, ClassicalArtinCoverComparison-source-16e0d64b631f (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ClassicalArtinCoverComparison.json), [proof](ResearchProofs/ClassicalArtinCoverComparison.lean), [compilation evidence](evidence/ClassicalArtinCoverComparison-compile.json).

## ClassicalAffineAsphericity: Classical irreducible affine orbit spaces are K(A,1)

Prerequisite; pending.

### Article

The classical K(π,1) conjecture for the ordinary Artin arrangement is known for affine types [27]. This is an ordinary, empty-J assertion.

[Introduction §1.1, PDF p.1, paragraph after (1.1); reference [27] on PDF p.32](https://arxiv.org/pdf/2509.21915v3)

### Alphabeta Math

For an irreducible affine Coxeter group, the ordinary complex affine-arrangement orbit configuration space is a classifying space for its Artin group. The affine height/realization identification is required to transfer this to the article product-cone convention. This supplies J=∅ only; no relative nonempty-J assertion is part of the input.

[Potential solution 01, Immediate dependency D-affine; Research question 01, classical-affine-asphericity; Paolini–Salvetti, §2.1 and §8, Theorems 8.14–8.15](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: article. Original endpoint: https://arxiv.org/pdf/2509.21915v3, Introduction §1.1, PDF p.1, the ordinary K(π,1) assertion for affine types citing [27], Paolini–Salvetti, bibliography PDF p.32. Checked all ten findings in input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, using its complete local Markdown copy: none marks this original affine statement defective. In particular, pdf-unrestricted-finite-cw concerns Remark 3.27's finite-CW assertion, not ordinary affine asphericity. Thus the article endpoint is retained. This selected irreducible affine case uses the user-directed finite-rank convention: S is finite, the Coxeter diagram is connected, and the canonical geometric form is positive semidefinite with one-dimensional radical. Matrix entry zero denotes infinity. J is explicitly empty. U is the canonical dual Tits cone, and both real and imaginary coordinates are required to lie in its interior. X uses the existing root-hyperplane complement with these cone conditions imposed; it is not the unrestricted full-space complement. R is the restriction of the existing diagonal normalizer-quotient orbit relation, which at J empty is precisely the W-orbit relation; Y has the quotient topology. The conclusion gives nonemptiness, path connectedness, every higher homotopy group trivial, the Artin fundamental group, and CW homotopy type. MulOpposite expresses first-path-first multiplication. No finite CW model or nonempty-J relative normalizer conclusion is asserted. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassicalAffineAsphericity : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  (∀ i j : S,
    Relation.ReflTransGen (fun a b : S => a ≠ b ∧ M a b ≠ 2) i j) →
  (∀ v : ArtinNormalisers.Theorem18.Vector S,
    0 ≤ CoxeterMatrix.geometricForm M v v) →
  Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1 →
  let J : Set S := ∅;
  let U : Set (ArtinNormalisers.Theorem18.Dual S) :=
    {f | ∃ (w : CoxeterMatrix.Group M)
        (g : ArtinNormalisers.Theorem18.Dual S),
      ArtinNormalisers.Landmark1.IsDominant g ∧
      ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set (ArtinNormalisers.Theorem18.Dual S) := interior U;
  let X := {p : ArtinNormalisers.Theorem18.Complement M J //
    p.val.1.val ∈ I ∧ p.val.2.val ∈ I};
  let R : Setoid X := Setoid.comap
    (fun p : X => p.val)
    (MulAction.orbitRel
      (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J)
      (ArtinNormalisers.Theorem18.Complement M J));
  let Y := Quotient R;
  (∃ y : Y,
    TauCeti.IsAspherical Y y ∧
    Nonempty (MulEquiv (MulOpposite (FundamentalGroup Y y))
      (ArtinNormalisers.Artin.Group M))) ∧
  (∃ (K : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set K)),
    Nonempty (ContinuousMap.HomotopyEquiv Y K))
```

Immediate internal dependencies: NormalizerQuotients, AffineNormalizedOrbitTopology.

Existing repository dependencies: none.

Immediate external dependencies: ExistingRetainedRootsEmpty, ExistingRelativeSubspaceEmpty, ExistingComplementSet, ExistingFullComplement, ExistingCanonicalDual, ExistingRelativeSubspace, ExistingCanonicalRoots, ExistingCanonicalVector, MathlibFinrankZeroSubsingleton, MathlibNotNonemptyIff, MathlibHomeomorph, MathlibSetMemOfPred (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ClassicalAffineAsphericity.json), [proof](ResearchProofs/ClassicalAffineAsphericity.lean), [compilation evidence](evidence/ClassicalAffineAsphericity-compile.json).

## CoveringAndProductHomotopyInterfaces: Actual covering lifts, product homotopy groups and K(G,1) conventions

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Actual coverings have unique homotopy lifting; a path-connected covering of an aspherical base is aspherical, and a surjective covering from an aspherical total space has aspherical base. Based loops and homotopies into finite products are coordinatewise, yielding natural product π₁ isomorphisms and π_n(∏Z_i)=∏π_n(Z_i) for n≥2. The existing TauCeti K(G,1) predicate is actual path-connectedness, higher vanishing and a π₁≅G witness. The report Potential solution 01 additionally requires a CW homotopy model; that requirement is discharged separately.

[Potential solution 01, Immediate dependencies D-topology, D-homotopy-lifting and D-K](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. CoveringAndProductHomotopyInterfaces has item.article = null, so there is no original article endpoint. The user explicitly directs the Alphabeta endpoint when no original article statement exists. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, Immediate dependencies D-topology, D-homotopy-lifting and D-K; the homotopy-lifting supplier is https://alphabetamath.cc/item/thm-homotopy-lifting-for-covering-maps, Statement and Facts & Assumptions. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this selected endpoint, so no statement correction is invoked. Homotopy lifting uses an actual IsCoveringMap and a continuous initial lift, with no connectedness or local connectedness hypothesis on the homotopy parameter space. Asphericity ascends with path connectedness of the total space and descends with surjectivity of the covering. Finite products carry their ordinary product topology, including the empty product. The path and homotopy equivalences are characterized pointwise; the fundamental and higher homotopy group isomorphisms are characterized by the actual coordinate projection maps, specifying their canonical naturality. Degrees n + 2 cover precisely all higher degrees. The final equivalence expands the literal TauCeti.IsEilenbergMacLaneSpaceOne predicate, using its existing fundamental-group multiplication convention. As recorded by D-K, the report additionally requires a CW homotopy model; that separate obligation is not asserted here to follow from the TauCeti predicate. The type expression was elaborated successfully with the four imports listed in input.imports; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem CoveringAndProductHomotopyInterfaces : (∀ (E B Y : Type) [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] (p : E → B),
  IsCoveringMap p →
  ∀ (H : ContinuousMap (Y × unitInterval) B) (h₀ : ContinuousMap Y E),
    (∀ y : Y, p (h₀ y) = H (y, 0)) →
    ∃! L : ContinuousMap (Y × unitInterval) E,
      (∀ q : Y × unitInterval, p (L q) = H q) ∧
      (∀ y : Y, L (y, 0) = h₀ y)) ∧
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → PathConnectedSpace E →
  TauCeti.IsAspherical B (p e) → TauCeti.IsAspherical E e) ∧
(∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E),
  IsCoveringMap p → Function.Surjective p →
  TauCeti.IsAspherical E e → TauCeti.IsAspherical B (p e)) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z w : ∀ i : ι, Z i),
  ∃ paths : Equiv (Path z w) (∀ i : ι, Path (z i) (w i)),
    (∀ (γ : Path z w) (t : unitInterval) (i : ι),
      paths γ i t = γ t i) ∧
    (∀ γ δ : Path z w,
      ∃ homotopies : Equiv (Path.Homotopy γ δ)
          (∀ i : ι, Path.Homotopy (paths γ i) (paths δ i)),
        ∀ (H : Path.Homotopy γ δ) (q : unitInterval × unitInterval) (i : ι),
          homotopies H i q = H q i)) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (A : Type) [TopologicalSpace A]
    (f g : ContinuousMap A (∀ i : ι, Z i)),
  ∃ homotopies : Equiv (ContinuousMap.Homotopy f g)
      (∀ i : ι, ContinuousMap.Homotopy
        (ContinuousMap.comp (ContinuousMap.eval i) f)
        (ContinuousMap.comp (ContinuousMap.eval i) g)),
    ∀ (H : ContinuousMap.Homotopy f g) (q : unitInterval × A) (i : ι),
      homotopies H i q = H q i) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i),
  ∃ e : MulEquiv (FundamentalGroup (∀ i : ι, Z i) z)
      (∀ i : ι, FundamentalGroup (Z i) (z i)),
    ∀ (a : FundamentalGroup (∀ i : ι, Z i) z) (i : ι),
      e a i = FundamentalGroup.map (ContinuousMap.eval i) z a) ∧
(∀ (ι : Type) [Finite ι] (Z : ι → Type)
    [∀ i : ι, TopologicalSpace (Z i)] (z : ∀ i : ι, Z i) (n : Nat),
  ∃ e : MulEquiv (HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z)
      (∀ i : ι, HomotopyGroup.Pi (n + 2) (Z i) (z i)),
    ∀ (a : HomotopyGroup.Pi (n + 2) (∀ i : ι, Z i) z) (i : ι),
      e a i = HomotopyGroup.map (N := Fin (n + 2))
        (ContinuousMap.eval i) rfl a) ∧
(∀ (G X : Type) [Group G] [TopologicalSpace X] (x : X),
  TauCeti.IsEilenbergMacLaneSpaceOne G X x ↔
    PathConnectedSpace X ∧
    (∀ n : Nat, Subsingleton (HomotopyGroup.Pi (n + 2) X x)) ∧
    Nonempty (MulEquiv (FundamentalGroup X x) G))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: CoveringAndProductHomotopyInterfaces-source-6938005148f2, CoveringAndProductHomotopyInterfaces-source-7659b2c42433, CoveringAndProductHomotopyInterfaces-source-b64bc7aa1699, Mathlib_Topology_Homotopy_Lifting, TauCeti_AlgebraicTopology_EilenbergMacLane_Covering, ProductPaths, ProductPathHomotopies, TauCeti_AlgebraicTopology_FundamentalGroup_Product, TauCeti_Topology_Homotopy_HomotopyGroup_Product, TauCetiAsphericity, TauCetiKpiOne (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/CoveringAndProductHomotopyInterfaces.json), [proof](ResearchProofs/CoveringAndProductHomotopyInterfaces.lean), [compilation evidence](evidence/CoveringAndProductHomotopyInterfaces-compile.json).

## ReducedWordNormalForms: Reduced free words and free-group normal forms

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let $X$ be a set. The reduced words on $X\sqcup X^{-1}$ form a group when the
product of reduced words is their concatenation followed by free reduction. The
map sending $x\in X$ to the one-letter word $x$ has the universal property of
the free group on $X$.

[Statement; use with the two-generator infinite-dihedral Artin presentation](https://alphabetamath.cc/item/thm-reduced-words-form-the-free-group)

### Lean translation

Translation source: portal. ReducedWordNormalForms has item.article = null, so no original article statement exists. The selected endpoint is https://alphabetamath.cc/item/thm-reduced-words-form-the-free-group, Statement and Facts & Assumptions, with the reduced-word convention from def-alphabet-words-and-reduction. Checked all ten findings in input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects, using its local Markdown copy; none concerns this exact reduced-word theorem. The user explicitly directs the Alphabeta Math endpoint when no original statement exists. Formal inverse letters are encoded by X × Bool, with true denoting a positive letter. FreeGroup.IsReduced excludes adjacent inverse letters; multiplication is concatenation followed by FreeGroup.reduce. The existential group structure, empty-word identity, reversal-with-inversion, and unique homomorphism extending every function express the complete selected endpoint without a decidable-equality hypothesis. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ReducedWordNormalForms : ∀ (X : Type),
  letI : DecidableEq X := Classical.decEq X;
  let R : Type := {w : List (X × Bool) // FreeGroup.IsReduced w};
  let of : X → R := fun x => ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩;
  ∃ groupStructure : Group R,
    letI : Group R := groupStructure;
    (∀ r s : R, (r * s).val = FreeGroup.reduce (List.append r.val s.val)) ∧
    (1 : R).val = [] ∧
    (∀ r : R, r⁻¹.val = FreeGroup.invRev r.val) ∧
    (∀ (G : Type) [Group G] (u : X → G),
      ∃! h : R →* G, ∀ x : X, h (of x) = u x)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibReducedWordNormalForm, MathlibFreeGroupUniversalProperty (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ReducedWordNormalForms.json), [proof](ResearchProofs/ReducedWordNormalForms.lean), [compilation evidence](evidence/ReducedWordNormalForms-compile.json).

## SmoothTriangulationCwType: CW type of paracompact Hausdorff smooth manifolds

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

A finite-dimensional paracompact Hausdorff smooth manifold admits a Whitehead triangulation, hence has CW type. Compactness is not required. For its application one must prove the indicated local Euclidean, Hausdorff and paracompact hypotheses; this does not give a finite CW model of a noncompact arrangement complement.

[Potential solution 01, Immediate dependencies D-triangulation and D-manifold-convention; Lurie, Whitehead Triangulations (Lecture 3), PDF p.1, Definition 1 and assertion (1); Piecewise Linear Topology (Lecture 2), PDF p.1, Definitions 1–2](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. SmoothTriangulationCwType has item.article = null: no original article statement is supplied for this result. The user explicitly directs the Alphabeta endpoint when no original article statement exists. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, Immediate dependencies D-triangulation and D-manifold-convention. These cite https://www.math.ias.edu/~lurie/937notes/937Lecture3.pdf, PDF p.1, Definition 1 and Whitehead existence assertion (1), and https://www.math.ias.edu/~lurie/937notes/937Lecture2.pdf, PDF p.1, Definitions 1–2. Read these source passages and the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings reports this endpoint defective. In particular, pdf-unrestricted-finite-cw concerns the finite-CW claim in article Remark 3.27, not Whitehead triangulation existence. The statement quantifies every fixed finite dimension, including zero, with a smooth real manifold structure without boundary, Hausdorffness and paracompactness; compactness, second countability and connectedness are not assumed. A is a locally finite abstract simplicial complex, K its barycentric realization, and the open-set equivalence specifies its weak realization topology. The homeomorphism e is piecewise smooth with injective differential on every closed simplex, including its boundary: T is the zero-sum tangent space of its affine span, bary translates that space to barycentric coordinates, and F is a smooth local extension agreeing with e. This retains the PD-homeomorphism condition of Lecture 3, Definition 1. The final conjunct supplies an actual CW structure on K and a homotopy equivalence from M, hence CW type without any finiteness assertion. Application to an arrangement complement still requires establishing these manifold hypotheses; it is not asserted here. The type expression elaborates with exactly the four imports in input.imports; no proof steps or theorem proof are supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SmoothTriangulationCwType : ∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y) ∧
        (∃ _ : Topology.CWComplex (Set.univ : Set K),
          Nonempty (ContinuousMap.HomotopyEquiv M K))
```

Immediate internal dependencies: WhiteheadSmoothTriangulationExistence, LocallyFiniteWeakSimplicialRealizationCW.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SmoothTriangulationCwType.json), [proof](ResearchProofs/SmoothTriangulationCwType.lean), [compilation evidence](evidence/SmoothTriangulationCwType-compile.json).

## NormalizerCohomologyFromRestrictedLattice: Research insight 01: normaliser cohomology, Betti numbers and the complete D4 calculation

Main theorem; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Assume the Axiom of Choice. Let (W,S) be a finite-rank spherical Coxeter system (S finite and W finite), A its presentation-defined Artin–Tits group, π:A→W the standard projection, P=ker π, and J⊆S. Put G=Norm_W(W_J)/W_J, N(A,J)=Norm_A(A_J)/A_J, and N(P,J)=image(P∩Norm_A(A_J)→N(A,J)). Let E=Θ_J and let Arel=H^J be the set of distinct proper restricted root hyperplanes, with M=E_C∖⋃_{H∈Arel}H_C and Y=M/G. Then, as graded rational algebras,
H*(N(P,J);Q)≅OS_Q(Arel), and H*(N(A,J);Q)≅OS_Q(Arel)^G,
where g(e_H)=e_{gH}. The underlying comparison can be chosen as the rational winding-class isomorphism e_H↦α_H*η, with ker α_H=H_C and η evaluating to 1 on the positive circle; its complex image is dα_H/(2πiα_H), and it is G-equivariant for g·u=(g⁻¹)*u. Pullback for the finite regular G-cover M→Y identifies H*(Y;Q) with H*(M;Q)^G multiplicatively. In particular b₁(N(P,J))=|Arel| and b₁(N(A,J))=|Arel/G|, including the empty arrangement. Here b_k(Λ)=dim_Q H^k(Λ;Q), and P_Λ(t)=Σ_k b_k(Λ)t^k.

For the article's D₄ example with trivalent J={2}, use α₁=e₁−e₂, α₂=e₂−e₃, α₃=e₃−e₄, α₄=e₃+e₄, and B one-half the Euclidean dot product. W is the even signed permutation group of order 192, its roots are {±e_i±e_j:i<j}, the normaliser of W_J has order 16, and G has order 8. The mutually orthogonal roots β₁=α₁+α₂+α₃=e₁−e₄, β₂=α₁+α₂+α₄=e₁+e₄, β₃=α₃+α₂+α₄=e₂+e₃ lie orthogonal to α₂; their reflections give all of G. With X=f(α₁), Z=f(α₃), V=f(α₄), the seven restricted equations are X,Z,V,X+Z,X+V,Z+V,X+Z+V. In coordinates y₁=X+Z, y₂=X+V, y₃=Z+V, G acts by independent sign changes. Number the hyperplanes by the equations y₁,y₂,y₃,y₁+y₂+y₃,y₁+y₂−y₃,y₁−y₂+y₃,−y₁+y₂+y₃, respectively. Their orbit sizes are 1,1,1,4, so the first Betti numbers are 7 and 4.

The rank-two intersection incidences are the three double incidences {1,2},{1,3},{2,3} and six triple incidences {1,4,7},{1,5,6},{2,4,6},{2,5,7},{3,4,5},{3,6,7}. Thus the lattice rank counts are 1,7,9,1; its rank-one Möbius values are −1, a line in m planes has value m−1, and the origin has value −9. The two scalar sign changes have trace polynomial 1+7t+15t²+9t³; each of the six nonscalar sign changes has trace polynomial 1+3t+3t²+t³. For diag(1,1,−1), the fixed rank-two flats are the three axes and the two lines y₃=0, y₁=±y₂; their fixed-poset Möbius values are 1,1,1,0,0 and the origin's is −1, with ranks inherited from the full lattice. Consequently the complete group Poincaré polynomials are
P_{N(P,J)}(t)=1+7t+15t²+9t³ and P_{N(A,J)}(t)=1+4t+6t²+3t³.
The full quotient requires the arrangement lattice together with the induced G-action; no determination from an unlabelled lattice alone is asserted.

[§1, Research insight 01 · Normalizer cohomology from the restricted intersection lattice: Insight; Numbered argument 1–8, especially all D4 data in 5–8; Immediate dependencies D-choice through D-lattice-character; local source lines 13–97](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected endpoint NormalizerCohomologyFromRestrictedLattice has item.article = null: the frozen v3 article has no statement of these cohomology, Betti or complete D4 polynomial results. The user explicitly directs: "Treat the report as the original statement for new results; cite direct report URL and precise section/entry names." Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, §1, Research insight 01 · Normalizer cohomology from the restricted intersection lattice, Insight and the complete stated D4 data in Numbered argument 5–8 (local lines 13–97). Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. No finding marks this new endpoint defective. The relevant contextual finding pdf-d4-normaliser-freeness corrects the acting group exactly to N(W,J)=Norm_W(W_J)/W_J; this quotient, rather than the full normaliser, is used throughout. The finding pdf-unrestricted-finite-cw corrects Remark 3.27 to assert finiteness for a finite relative arrangement, in particular spherical type; the present endpoint retains both finite rank and finite W. The missing proof argument reported by pdf-normaliser-surjectivity-proof is not treated as a defective theorem statement. The expression uses the existing presentation-defined groups, pure normaliser image, relative subspace, distinct proper restricted arrangement, diagonal quotient action and orbit topology. OrlikSolomonAlgebra is the internal prerequisite declaration. Ordinary trivial-coefficient bar and singular cochains, with their front/back cup product, specify the graded rational algebra models; the winding-class coefficient image is specified by continuous logarithm increments divided by 2*pi*i. Classical Lean provides Choice. The D4 matrix uses zero-based Fin 4 indices, with the trivalent J={1} representing the source J={2}; hyperplane and coordinate indices are likewise shifted by one. Equality of power series states all coefficients of each complete Poincare or trace polynomial, including vanishing in every higher degree. Full-lattice ranks and fixed-poset Mobius values are distinguished explicitly. The quotient conclusion uses the induced action, and does not assert determination from an unlabelled lattice alone. This is one theorem endpoint with conjunctive conclusions, not separate proof-step translations. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem NormalizerCohomologyFromRestrictedLattice : let simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n);
let front := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact h } : Fin (p + 1) →o Fin (p + q + 1));
let back := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact Nat.add_le_add_left h p } :
      Fin (q + 1) →o Fin (p + q + 1));
let cup := fun (K : Type) [Field K] (S : SSet.{0}) (p q : ℕ)
  (a : cochains K S p) (b : cochains K S q) =>
  fun s : simplices S (p + q) =>
    a (S.map (Opposite.op (front p q)) s) * b (S.map (Opposite.op (back p q)) s);
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X;
let model := fun (S : SSet.{0}) (B : Type) [Ring B] [Algebra Rat B]
    (cl : (n : Nat) → cycles Rat S n →ₗ[Rat] B) =>
  (∀ n : Nat, LinearMap.ker (cl n) = coboundaries Rat S n) ∧
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) ∧
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) ∧
  (∃ u : cycles Rat S 0, (∀ s, u.val s = 1) ∧ cl 0 u = 1) ∧
  (∀ (p q : Nat) (a : cycles Rat S p) (b : cycles Rat S q),
    ∃ c : cycles Rat S (p + q), c.val = cup Rat S p q a.val b.val ∧
      cl (p + q) c = cl p a * cl q b);
let betti := fun (G : Type) [Group G] (n : Nat) =>
  Module.finrank Rat (cohomology Rat (groupNerve G) n);
let poincare := fun (G : Type) [Group G] =>
  PowerSeries.mk (fun n : Nat => (betti G n : Rat));
let p7 : PowerSeries Rat := 1 + 7 * PowerSeries.X +
  15 * PowerSeries.X ^ 2 + 9 * PowerSeries.X ^ 3;
let p4 : PowerSeries Rat := 1 + 4 * PowerSeries.X +
  6 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3;
let p3 : PowerSeries Rat := 1 + 3 * PowerSeries.X +
  3 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3;
((∀ (S : Type) [Finite S] (m : CoxeterMatrix S)
    [Finite (CoxeterMatrix.Group m)] (J : Set S),
  let E : Type := ArtinNormalisers.Theorem18.relativeSubspace J;
  letI : AddCommGroup E := inferInstance;
  letI : Module Real E := inferInstance;
  let A : Set (Submodule Real E) := ArtinNormalisers.Theorem18.restrictedArrangement m J;
  let G := ArtinNormalisers.Artin.coxeterNormalizerQuotient m J;
  let NP := ArtinNormalisers.Artin.pureNormalizerImage m J;
  let NA := ArtinNormalisers.Artin.normalizerQuotient m J;
  let M := ArtinNormalisers.Theorem18.Complement m J;
  let Y := ArtinNormalisers.Theorem18.OrbitSpace m J;
  let SM := singular (TopCat.of M);
  let SY := singular (TopCat.of Y);
  let SP := groupNerve NP;
  let SA := groupNerve NA;
  let q : ContinuousMap M Y :=
    ⟨ArtinNormalisers.Theorem18.orbitProjection m J,
      ArtinNormalisers.Theorem18.continuous_orbitProjection m J⟩;
  let Cstar := TopCat.of {z : Complex // z ≠ 0};
  let SC := singular Cstar;
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  (Finite G ∧ Finite A ∧
    IsCoveringMap q ∧ Function.Surjective q ∧
    (∀ (g : G) (z : M), g • z = z → g = 1)) ∧
  ∃ (hA : Finite A) (hE : FiniteDimensional Real E),
    letI : Finite A := hA;
    letI : FiniteDimensional Real E := hE;
    ∃ (ρ : G →* (E ≃ₗ[Real] E))
      (hρ : ∀ (g : G) (H : A), Submodule.map (ρ g).toLinearMap H.val ∈ A)
      (hc : ∀ H : A, Module.finrank Real (E ⧸ H.val) = 1),
      (∀ (g : G) (x : E), ρ g x =
        ArtinNormalisers.Theorem18.quotientRepresentation m J g x) ∧
      ∃ (B BP BA BM BY : Type)
        (_ : Ring B) (_ : Algebra Rat B)
        (_ : Ring BP) (_ : Algebra Rat BP)
        (_ : Ring BA) (_ : Algebra Rat BA)
        (_ : Ring BM) (_ : Algebra Rat BM)
        (_ : Ring BY) (_ : Algebra Rat BY)
        (π : ExteriorAlgebra Rat (A →₀ Rat) →ₐ[Rat] B)
        (degree : Nat → Submodule Rat B)
        (actionB : G →* (B ≃ₐ[Rat] B)) (fixedB : Subalgebra Rat B)
        (clP : (n : Nat) → cycles Rat SP n →ₗ[Rat] BP)
        (clA : (n : Nat) → cycles Rat SA n →ₗ[Rat] BA)
        (clM : (n : Nat) → cycles Rat SM n →ₗ[Rat] BM)
        (clY : (n : Nat) → cycles Rat SY n →ₗ[Rat] BY),
        OrlikSolomonAlgebra E A hc G ρ hρ B π degree actionB fixedB ∧
        model SP BP clP ∧ model SA BA clA ∧ model SM BM clM ∧ model SY BY clY ∧
        (∀ n : Nat,
          FiniteDimensional Rat (cohomology Rat SP n) ∧
          FiniteDimensional Rat (cohomology Rat SA n)) ∧
        (∃ N : Nat, ∀ n : Nat, N < n →
          Subsingleton (cohomology Rat SP n) ∧ Subsingleton (cohomology Rat SA n)) ∧
        ∃ (Φ : B ≃ₐ[Rat] BM) (eP : BP ≃ₐ[Rat] B)
          (eA : BA ≃ₐ[Rat] fixedB)
          (actionM : G →* (BM ≃ₐ[Rat] BM)) (fixedM : Subalgebra Rat BM)
          (pullback : BY ≃ₐ[Rat] fixedM),
          (∀ n : Nat, Submodule.map Φ.toLinearMap (degree n) = LinearMap.range (clM n)) ∧
          (∀ n : Nat, Submodule.map eP.toLinearMap (LinearMap.range (clP n)) = degree n) ∧
          (∀ n : Nat, Submodule.map eA.toLinearMap (LinearMap.range (clA n)) =
            Submodule.comap fixedB.val.toLinearMap (degree n)) ∧
          (∀ (g : G) (b : B), Φ (actionB g b) = actionM g (Φ b)) ∧
          (∀ b : BM, b ∈ fixedM ↔ ∀ g : G, actionM g b = b) ∧
          (∀ (g : G) (n : Nat) (c : cycles Rat SM n),
            ∃ (inv : ContinuousMap M M) (c' : cycles Rat SM n),
              (∀ z : M, inv z = g⁻¹ • z) ∧
              (∀ s : simplices SM n, c'.val s = c.val
                ((TopCat.toSSet.map (TopCat.ofHom inv)).app
                  (Opposite.op (SimplexCategory.mk n)) s)) ∧
              actionM g (clM n c) = clM n c') ∧
          (∀ n : Nat, Submodule.map pullback.toLinearMap (LinearMap.range (clY n)) =
            Submodule.comap fixedM.val.toLinearMap (LinearMap.range (clM n))) ∧
          (∀ (n : Nat) (c : cycles Rat SY n), ∃ c' : cycles Rat SM n,
            (∀ s : simplices SM n, c'.val s = c.val
              ((TopCat.toSSet.map (TopCat.ofHom q)).app
                (Opposite.op (SimplexCategory.mk n)) s)) ∧
            (pullback (clY n c)).val = clM n c') ∧
          betti NP 1 = Nat.card A ∧
          betti NA 1 = Nat.card (Quot (fun H K : A =>
            ∃ g : G, Submodule.map (ρ g).toLinearMap H.val = K.val)) ∧
          ∃ (α : A → E →L[Real] Real)
            (η : cycles Rat SC 1) (positiveCircle : simplices SC 1)
            (aMap : A → ContinuousMap M Cstar),
            (∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) ∧
            (∀ t : Convexity.StdSimplex Real (Fin 2),
              ((TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1)))
                positiveCircle t).val =
                  Complex.exp ((2 * (Real.pi : Complex) * Complex.I) * (t.weights 1 : Complex))) ∧
            η.val positiveCircle = 1 ∧
            (∀ (H : A) (z : M), (aMap H z).val =
              (α H z.val.1 : Complex) + Complex.I * (α H z.val.2 : Complex)) ∧
            (∀ H : A, ∃ (winding : cycles Rat SM 1) (ω : cycles Complex SM 1),
              (∀ s : simplices SM 1, winding.val s = η.val
                ((TopCat.toSSet.map (TopCat.ofHom (aMap H))).app
                  (Opposite.op (SimplexCategory.mk 1)) s)) ∧
              Φ (π (ExteriorAlgebra.ι Rat (Finsupp.single H (1 : Rat)))) = clM 1 winding ∧
              (∃ windingC : cycles Complex SM 1,
                windingC.val = (fun s => (winding.val s : Complex)) ∧
                classOf Complex SM 1 windingC = classOf Complex SM 1 ω) ∧
              (∀ s : simplices SM 1,
                let σ := (TopCat.toSSetObjEquiv (TopCat.of M)
                  (Opposite.op (SimplexCategory.mk 1))) s;
                (∃ L : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex,
                  ∀ t, Complex.exp (L t) = (aMap H (σ t)).val) ∧
                ∀ L : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex,
                  (∀ t, Complex.exp (L t) = (aMap H (σ t)).val) →
                  ω.val s = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
                    L (Convexity.StdSimplex.single (0 : Fin 2))) /
                      (2 * (Real.pi : Complex) * Complex.I))))
 ∧
(∀ m : CoxeterMatrix (Fin 4),
  (∀ i j : Fin 4, m i j =
    if i = j then 1 else if i = 1 ∨ j = 1 then 3 else 2) →
  let J : Set (Fin 4) := {1};
  let W := CoxeterMatrix.Group m;
  let N := ArtinNormalisers.Theorem18.CoxeterNormalizer m J;
  let G := ArtinNormalisers.Artin.coxeterNormalizerQuotient m J;
  let NP := ArtinNormalisers.Artin.pureNormalizerImage m J;
  let NA := ArtinNormalisers.Artin.normalizerQuotient m J;
  let E : Type := ArtinNormalisers.Theorem18.relativeSubspace J;
  letI : AddCommGroup E := inferInstance;
  letI : Module Real E := inferInstance;
  let A : Set (Submodule Real E) := ArtinNormalisers.Theorem18.restrictedArrangement m J;
  let V4 := Fin 4 → Real;
  let V3 := Fin 3 → Real;
  let u : Fin 4 → V4 := fun i j => if j = i then 1 else 0;
  let α : Fin 4 → V4 := ![u 0 - u 1, u 1 - u 2, u 2 - u 3, u 2 + u 3];
  let β : Fin 3 → V4 := ![u 0 - u 3, u 0 + u 3, u 1 + u 2];
  let dot : V4 → V4 → Real := fun v w => Finset.univ.sum (fun i => v i * w i);
  let aeval : Fin 4 → E →ₗ[Real] Real := fun i =>
    (Module.Dual.eval Real (Fin 4 →₀ Real)
      (ArtinNormalisers.Theorem18.simpleRoot i)).comp
        (ArtinNormalisers.Theorem18.relativeSubspace J).subtype;
  let raw : Fin 7 → E →ₗ[Real] Real :=
    ![aeval 0, aeval 2, aeval 3, aeval 0 + aeval 2,
      aeval 0 + aeval 3, aeval 2 + aeval 3, aeval 0 + aeval 2 + aeval 3];
  let l : Fin 3 → V3 →ₗ[Real] Real := fun i => LinearMap.proj i;
  let normals : Fin 7 → V3 →ₗ[Real] Real :=
    ![l 0, l 1, l 2, l 0 + l 1 + l 2, l 0 + l 1 - l 2,
      l 0 - l 1 + l 2, -l 0 + l 1 + l 2];
  let H : Fin 7 → Submodule Real V3 := fun i => LinearMap.ker (normals i);
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq (Submodule Real V3) := Classical.decEq _;
  let flats : Finset (Submodule Real V3) :=
    Finset.univ.image (fun I : Finset (Fin 7) => iInf (fun i : I => H i.val));
  let L := OrderDual {X : Submodule Real V3 // X ∈ flats};
  letI : Fintype L := Fintype.ofFinset flats (fun _ => Iff.rfl);
  letI : LocallyFiniteOrder L := Fintype.toLocallyFiniteOrder;
  let zeroL : L := ⟨⊤, by
    apply Finset.mem_image.mpr
    exact ⟨∅, Finset.mem_univ _, by simp⟩⟩;
  let rank := fun X : Submodule Real V3 => Module.finrank Real (V3 ⧸ X);
  let incidence : Finset (Finset (Fin 7)) :=
    {{0, 1}, {0, 2}, {1, 2}, {0, 3, 6}, {0, 4, 5},
      {1, 3, 5}, {1, 4, 6}, {2, 3, 4}, {2, 5, 6}};
  let D := {z : V3 × V3 // ∀ i : Fin 7, ¬(z.1 ∈ H i ∧ z.2 ∈ H i)};
  let SD := singular (TopCat.of D);
  Nat.card W = 192 ∧ Nat.card N = 16 ∧ Nat.card G = 8 ∧
  poincare NP = p7 ∧ poincare NA = p4 ∧
  betti NP 1 = 7 ∧ betti NA 1 = 4 ∧
  ∃ r : (Fin 4 →₀ Real) ≃ₗ[Real] V4,
    (∀ i : Fin 4, r (ArtinNormalisers.Theorem18.simpleRoot i) = α i) ∧
    (∀ v w : Fin 4 →₀ Real,
      CoxeterMatrix.geometricForm m v w = dot (r v) (r w) / 2) ∧
    Set.range (fun w : W =>
      r.toLinearMap.comp ((CoxeterMatrix.toCoxeterSystem m).geometricRepresentation w
        |>.comp r.symm.toLinearMap)) =
      {T : V4 →ₗ[Real] V4 | ∃ (p : Equiv.Perm (Fin 4)) (ε : Fin 4 → Real),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ Finset.univ.prod ε = 1 ∧
        ∀ (v : V4) (i : Fin 4), T v i = ε i * v (p.symm i)} ∧
    r '' ArtinNormalisers.Theorem18.roots m =
      {v : V4 | ∃ (i j : Fin 4) (a b : Real),
        i < j ∧ (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
        v = a • u i + b • u j} ∧
    β 0 = α 0 + α 1 + α 2 ∧
    β 1 = α 0 + α 1 + α 3 ∧
    β 2 = α 2 + α 1 + α 3 ∧
    (∀ i : Fin 3, dot (β i) (α 1) = 0) ∧
    (∀ i j : Fin 3, i ≠ j → dot (β i) (β j) = 0) ∧
    ∃ (b : Fin 3 → N) (y : E ≃ₗ[Real] V3)
      (signG : G ≃* (Fin 3 → Multiplicative (ZMod 2)))
      (σ : G →* (V3 ≃ₗ[Real] V3)),
      (∀ (k : Fin 3) (v : V4),
        r ((CoxeterMatrix.toCoxeterSystem m).geometricRepresentation
          (b k).val (r.symm v)) = v - (dot v (β k)) • β k) ∧
      Subgroup.closure (Set.range (fun k : Fin 3 =>
        QuotientGroup.mk' ((ArtinNormalisers.Artin.coxeterParabolic m J).subgroupOf N)
          (b k))) = ⊤ ∧
      (∀ f : E, y f = ![aeval 0 f + aeval 2 f,
        aeval 0 f + aeval 3 f, aeval 2 f + aeval 3 f]) ∧
      (∀ (f : E) (k : Fin 3), y f k = f.val (r.symm (β k))) ∧
      (∀ f : E,
        2 * aeval 0 f = y f 0 + y f 1 - y f 2 ∧
        2 * aeval 2 f = y f 0 + y f 2 - y f 1 ∧
        2 * aeval 3 f = y f 1 + y f 2 - y f 0) ∧
      A = Set.range (fun i : Fin 7 => LinearMap.ker (raw i)) ∧
      A = Set.range (fun i : Fin 7 => Submodule.comap y.toLinearMap (H i)) ∧
      (∀ (g : G) (v : V3) (i : Fin 3),
        σ g v i = (if Multiplicative.toAdd (signG g i) = 0 then 1 else -1) * v i) ∧
      (∀ (g : G) (f : E),
        y (ArtinNormalisers.Theorem18.quotientRepresentation m J g f) = σ g (y f)) ∧
      (∀ i : Fin 7,
        {j : Fin 7 | ∃ g : G, Submodule.map (σ g).toLinearMap (H i) = H j} =
          if i.val < 3 then {i} else {j | 3 ≤ j.val}) ∧
      (∀ i : Fin 7, Nat.card {j : Fin 7 //
          ∃ g : G, Submodule.map (σ g).toLinearMap (H i) = H j} =
        if i.val < 3 then 1 else 4) ∧
      (∀ X : Submodule Real V3, X ∈ flats ∧ rank X = 2 ↔
        ∃ I ∈ incidence, X = iInf (fun i : I => H i.val) ∧
          Finset.univ.filter (fun i : Fin 7 => X ≤ H i) = I) ∧
      (∀ I ∈ incidence,
        rank (iInf (fun i : I => H i.val)) = 2 ∧
        Finset.univ.filter (fun i : Fin 7 => (iInf (fun j : I => H j.val)) ≤ H i) = I) ∧
      (∀ n : Nat, Nat.card {X : L // rank X.val = n} =
        match n with | 0 => 1 | 1 => 7 | 2 => 9 | 3 => 1 | _ => 0) ∧
      (∀ X : L, rank X.val = 1 → IncidenceAlgebra.mu Int zeroL X = -1) ∧
      (∀ X : L, rank X.val = 2 → IncidenceAlgebra.mu Int zeroL X =
        (Finset.univ.filter (fun i : Fin 7 => X.val ≤ H i)).card - (1 : Int)) ∧
      (∀ X : L, X.val = ⊥ → IncidenceAlgebra.mu Int zeroL X = -9) ∧
      ∃ (a : G → ContinuousMap D D)
        (T : G → (n : Nat) → cohomology Rat SD n ≃ₗ[Rat] cohomology Rat SD n),
        (∀ (g : G) (z : D), (a g z).val = (σ g z.val.1, σ g z.val.2)) ∧
        (∀ (g : G) (n : Nat) (c : cycles Rat SD n),
          ∃ c' : cycles Rat SD n,
            c'.val = (fun s => c.val
              ((TopCat.toSSet.map (TopCat.ofHom (a g⁻¹))).app
                (Opposite.op (SimplexCategory.mk n)) s)) ∧
            T g n (classOf Rat SD n c) = classOf Rat SD n c') ∧
        (∀ n : Nat, FiniteDimensional Rat (cohomology Rat SD n)) ∧
        (∀ g : G,
          (PowerSeries.mk (fun n : Nat =>
            LinearMap.trace Rat (cohomology Rat SD n) (T g n).toLinearMap)) =
            if (∀ i j : Fin 3, signG g i = signG g j) then p7 else p3) ∧
        Nat.card {g : G // ∀ i j : Fin 3, signG g i = signG g j} = 2 ∧
        Nat.card {g : G // ¬∀ i j : Fin 3, signG g i = signG g j} = 6 ∧
        (∀ g : G,
          (∀ v : V3, σ g v = ![v 0, v 1, -v 2]) →
          let fixed : Finset (Submodule Real V3) :=
            flats.filter (fun X => Submodule.map (σ g).toLinearMap X = X);
          let Lg := OrderDual {X : Submodule Real V3 // X ∈ fixed};
          letI : Fintype Lg := Fintype.ofFinset fixed (fun _ => Iff.rfl);
          letI : LocallyFiniteOrder Lg := Fintype.toLocallyFiniteOrder;
          let zeroLg : Lg := ⟨⊤, by
            apply Finset.mem_filter.mpr
            exact ⟨zeroL.property, by simp⟩⟩;
          let axis : Fin 3 → Submodule Real V3 := fun i =>
            iInf (fun j : {j : Fin 3 // j ≠ i} => LinearMap.ker (l j.val));
          let extra : Bool → Submodule Real V3 := fun c =>
            LinearMap.ker (l 2) ⊓ LinearMap.ker
              (if c then l 0 - l 1 else l 0 + l 1);
          (∀ X : Submodule Real V3, X ∈ fixed ∧ rank X = 2 ↔
            (∃ i : Fin 3, X = axis i) ∨ ∃ c : Bool, X = extra c) ∧
          (∀ i : Fin 3, ∃ X : Lg,
            X.val = axis i ∧ rank X.val = 2 ∧ IncidenceAlgebra.mu Int zeroLg X = 1) ∧
          (∀ c : Bool, ∃ X : Lg,
            X.val = extra c ∧ rank X.val = 2 ∧ IncidenceAlgebra.mu Int zeroLg X = 0) ∧
          (∀ X : Lg, X.val = ⊥ → rank X.val = 3 ∧
            IncidenceAlgebra.mu Int zeroLg X = -1))))

```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, SphericalNormalizerModels, SphericalFiniteEquivariantSalvettiModels, OrlikSolomonAlgebra, ComplexOrlikSolomonComparison, ArrangementLatticeCharacter, ClassifyingSpaceRationalCohomology.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/NormalizerCohomologyFromRestrictedLattice.json), [proof](ResearchProofs/NormalizerCohomologyFromRestrictedLattice.lean), [compilation evidence](evidence/NormalizerCohomologyFromRestrictedLattice-compile.json).

## SphericalNormalizerEulerCharacteristic: Research insight 02: scalar splitting, polynomial factorization, Euler vanishing and boundary cases

Main theorem; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Assume the Axiom of Choice. Let (W,S) be a finite-rank Coxeter system with W finite, A its Artin–Tits group, P=ker(A→W), and J⊊S. Define N(P,J) as the image of P∩Norm_A(A_J) in N(A,J), and put E=Θ_J, M=X_J^C, G=N(W,J). Group Euler characteristic means the ordinary Euler characteristic of a finite classifying-space model. For any s∈S∖J let λ(f)=f(α_s), extend λ complex-linearly, and put F={z∈M:λ(z)=1}. The functional is nonzero on E and has no zeros on M. There is a homeomorphism M≅C*×F with maps z↦(λ(z),z/λ(z)) and (a,w)↦aw. F is nonempty and is a retract of M. Its rational homology is finite-dimensional in each degree and vanishes in sufficiently high degrees; no finite-CW claim about F is required.

With H_{−1}(F;Q)=0, there are short exact sequences 0→H_n(F;Q)→H_n(M;Q)→H_{n−1}(F;Q)→0, so b_n(M)=b_n(F)+b_{n−1}(F). Hence P_{N(P,J)}(t)=(1+t)P_F(t), where P_F(t)=Σ_{n≥0}dim_Q H_n(F;Q)t^n is a polynomial with nonnegative integer coefficients. The finite equivariant Salvetti order-complex models give χ(M)=|G|χ(M/G). Therefore χ(N(P,J))=χ(N(A,J))=0.

For the boundary case J=S, the relative complement is a point, both normaliser quotients (and N(P,J)) are trivial, and both Euler characteristics are 1. In the proper-J case with dim E=1, the distinct relative arrangement is the single hyperplane {0}, M=C*, F is a point, and P_{N(P,J)}(t)=1+t. The chosen product homeomorphism need not be G-equivariant, and it makes no product claim for M/G.

[§1, Research insight 02 · Vanishing Euler characteristic outside the zero-dimensional case: Insight; Numbered argument 1–7, including the exact-sequence refinement in 4 and both boundary checks in 7; local source lines 99–175](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. No original article statement exists for SphericalNormalizerEulerCharacteristic (item.article is null). The user explicitly directs that the four new results use the report as their original statement. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Insight and the stated splitting, short-exact-sequence, polynomial, Euler and boundary conclusions (local lines 99–175). Checked input.defectReport at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: pdf-unrestricted-finite-cw concerns Remark 3.27, not this new result or spherical Remark 6.15. Its exact correction is: Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type. Accordingly finite W and finite rank are retained, and only bounded finite-dimensional rational homology is asserted for the retract F. Group Euler characteristics and the pure-group Poincare polynomial are expressed through all finite classifying-space models, whose existence is included. The specified product maps concern M only and impose no equivariance or product decomposition on M/G. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SphericalNormalizerEulerCharacteristic : let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj (ModuleCat.of Rat Rat);
let betti : TopCat.{0} → Nat → Nat :=
  fun X n => Module.finrank Rat ((H n).obj X);
let poincare : TopCat.{0} → Polynomial Int :=
  fun X => finsum (fun n : Nat => Polynomial.monomial n (Int.ofNat (betti X n)));
let euler : TopCat.{0} → Int :=
  fun X => finsum (fun n : Nat => (-1 : Int) ^ n * Int.ofNat (betti X n));
let bounded : TopCat.{0} → Prop := fun X =>
  (∀ n : Nat, Module.Finite Rat ((H n).obj X)) ∧
  ∃ N : Nat, ∀ n : Nat, N < n → CategoryTheory.Limits.IsZero ((H n).obj X);
let finiteModel : TopCat.{0} → Prop := fun X =>
  ∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
    letI : Topology.CWComplex (Set.univ : Set K) := c;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X K);
let finiteKOne := fun (G : Type) [Group G] (X : TopCat.{0}) =>
  finiteModel X ∧ PathConnectedSpace X ∧
    ∃ x : X, TauCeti.IsEilenbergMacLaneSpaceOne G X x;
∀ (S : Type) [Finite S] (M : CoxeterMatrix S)
  [Finite (CoxeterMatrix.Group M)] (J : Set S),
let E := ArtinNormalisers.Theorem18.relativeSubspace J;
let X := ArtinNormalisers.Theorem18.Complement M J;
let Y := ArtinNormalisers.Theorem18.OrbitSpace M J;
let G := ArtinNormalisers.Artin.coxeterNormalizerQuotient M J;
let NP := ArtinNormalisers.Artin.pureNormalizerImage M J;
let NA := ArtinNormalisers.Artin.normalizerQuotient M J;
let TX : TopCat.{0} := TopCat.of X;
let TY : TopCat.{0} := TopCat.of Y;
finiteKOne NP TX ∧ finiteKOne NA TY ∧
euler TX = Int.ofNat (Nat.card G) * euler TY ∧
(J = Set.univ →
  Subsingleton G ∧ Subsingleton NA ∧ Subsingleton NP ∧
  Nonempty (Homeomorph X Unit) ∧
  euler TX = 1 ∧ euler TY = 1 ∧
  (∀ B : TopCat.{0}, finiteKOne NP B → euler B = 1) ∧
  (∀ B : TopCat.{0}, finiteKOne NA B → euler B = 1)) ∧
(J ≠ Set.univ → ∀ (s : S), s ∉ J →
  let lambdaReal : E → Real :=
    fun f => f.val (ArtinNormalisers.Theorem18.simpleRoot s);
  let lambda : E × E → Complex :=
    fun z => Complex.mk (lambdaReal z.1) (lambdaReal z.2);
  let scale : Complex → E × E → E × E := fun a z =>
    (a.re • z.1 - a.im • z.2, a.im • z.1 + a.re • z.2);
  let Cstar : Type := {a : Complex // a ≠ 0};
  let F : Type := {z : X // lambda z.val = 1};
  let TF : TopCat.{0} := TopCat.of F;
  let inclusion : ContinuousMap F X :=
    ⟨Subtype.val, continuous_subtype_val⟩;
  let previous : Nat → ModuleCat.{0} Rat := fun n =>
    match n with
    | 0 => ModuleCat.of Rat (Fin 0 → Rat)
    | k + 1 => (H k).obj TF;
  (∃ f : E, lambdaReal f ≠ 0) ∧
  (∀ z : X, lambda z.val ≠ 0) ∧
  Nonempty F ∧
  (∃ h : Homeomorph X (Cstar × F),
    (∀ z : X, (h z).1.val = lambda z.val ∧
      (h z).2.val.val = scale (lambda z.val)⁻¹ z.val) ∧
    (∀ p : Cstar × F, (h.symm p).val = scale p.1.val p.2.val.val)) ∧
  (∃ r : ContinuousMap X F,
    (∀ z : X, (r z).val.val = scale (lambda z.val)⁻¹ z.val) ∧
    ∀ w : F, r (inclusion w) = w) ∧
  bounded TF ∧ bounded TX ∧
  CategoryTheory.Limits.IsZero (previous 0) ∧
  (∀ n : Nat,
    ∃ i : ((H n).obj TF) →ₗ[Rat] ((H n).obj TX),
    ∃ p : ((H n).obj TX) →ₗ[Rat] previous n,
      Function.Injective i ∧ Function.Surjective p ∧
      LinearMap.range i = LinearMap.ker p) ∧
  (∀ n : Nat, betti TX n = betti TF n +
    (match n with | 0 => 0 | k + 1 => betti TF k)) ∧
  (Function.support (fun n : Nat => betti TF n)).Finite ∧
  (∀ n : Nat,
    AddMonoidAlgebra.coeff (poincare TF) n = Int.ofNat (betti TF n) ∧
    0 ≤ AddMonoidAlgebra.coeff (poincare TF) n) ∧
  poincare TX = (1 + Polynomial.X) * poincare TF ∧
  (∀ B : TopCat.{0}, finiteKOne NP B →
    poincare B = poincare TX ∧
    poincare B = (1 + Polynomial.X) * poincare TF ∧ euler B = 0) ∧
  (∀ B : TopCat.{0}, finiteKOne NA B → euler B = 0) ∧
  euler TX = 0 ∧ euler TY = 0 ∧
  (Module.finrank Real E = 1 →
    ArtinNormalisers.Theorem18.restrictedArrangement M J =
      { (⊥ : Submodule Real E) } ∧
    Nonempty (Homeomorph X Cstar) ∧
    Nonempty (Homeomorph F Unit) ∧
    poincare TF = 1 ∧ poincare TX = 1 + Polynomial.X ∧
    ∀ B : TopCat.{0}, finiteKOne NP B → poincare B = 1 + Polynomial.X))
```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, SphericalNormalizerModels, SphericalFiniteEquivariantSalvettiModels, FiniteHomologyEulerInterfaces.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SphericalNormalizerEulerCharacteristic.json), [proof](ResearchProofs/SphericalNormalizerEulerCharacteristic.lean), [compilation evidence](evidence/SphericalNormalizerEulerCharacteristic-compile.json).

## AffineRelativeGeometricPartialResults: Research question 01: all proved affine geometric subresults and the A2 infinite-homology example

Main theorem; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Work in ZFC with a finite-rank irreducible affine Coxeter system (W,S), |S|≥3, its Artin–Tits group A and a nonempty proper J⊊S. Use the canonical real Coxeter form, which is positive semidefinite of corank one, and the article's product-cone relative complement M=(I_J+iI_J)∖⋃H_C in E_J=Θ_J. Let δ=Σ_s δ_sα_s span the radical with every δ_s>0 and let h(f)=f(δ). Every element of W fixes δ, so h is invariant. Writing U for the union of translates of the closed fundamental chamber, U={f:h(f)>0}∪{0}; since J is proper, I_J={f∈E_J:h(f)>0}, and these points lie in the ambient Tits-cone interior. Every proper standard parabolic is finite. Also Fix(W_J)=E_J.

Put r=|S∖J|, F_J={f∈E_J:h(f)=1}, and Q={a∈C:Re a>0, Im a>0}. Intersect the proper restricted root hyperplanes with F_J, discarding empty intersections and repetitions, to form the affine arrangement A_J. Its complexified slice F_{J,C} has dimension r−1. There is a homeomorphism
M≅Q×(F_{J,C}∖⋃_{L∈A_J}L_C), z↦(h(z),z/h(z)), with inverse (a,w)↦aw.

If r=1 (J maximal proper), the slice is a point and its arrangement empty. Thus M≅Q is contractible. The Coxeter normaliser is Norm_W(W_J)=W_J, so N(W,J)=1. In this case the full assertion assigned in Research question 01 (the compatible Artin/covering extension comparison and the stated K(N(A,J),1) model) is equivalent to Norm_A(A_J)=A_J. This is an equivalence isolating an unresolved assertion, not a claim that the Artin self-normaliser statement is proved.

If r=2, choose a real affine coordinate on F_J. Its restricted affine arrangement is a locally finite set Λ⊆R and M≅Q×(C∖Λ). The complement is path-connected and π_n(M)=0 for every n≥2. The r=1 case has the same higher vanishing. In particular every nonempty proper J in irreducible affine rank three has upstairs higher-homotopy vanishing. No identification of the Artin normaliser extension, or full downstairs classifying-group assertion, follows from these claims alone.

For the explicit nonempty-J example of type Ã₂ with indices {0,1,2}, all off-diagonal labels 3 and J={1}, take δ=α₀+α₁+α₂ and w=s₀s₁s₂s₁. Then wα₂=α₂−δ and wδ=δ; hence α₂−nδ is a root for every integer n. In coordinates a=f(δ), b=f(α₂) on E_J, these roots give distinct restricted hyperplanes b−na=0. The puncture set Λ contains every integer. Meridians around the integers have Kronecker-delta winding evaluations under ζ↦(ζ−n)/|ζ−n| and give integrally independent classes in H₁. Consequently M has infinitely generated integral H₁ and no finite CW homotopy model. This imposes no finite-model obstruction downstairs. When r≥3 the higher-dimensional normalized arrangement's asphericity remains unresolved in this report, as does the general nonempty-J affine Artin normaliser comparison.

[§2, Research question 01: Potential solution (proved geometric subresults); Numbered argument 2–8; Author and reviewer gaps and Remaining gaps distinguish the unresolved Artin assertion; local source lines 179–278](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. AffineRelativeGeometricPartialResults has item.article = null. The user explicitly directs: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. The selected endpoint is https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, §2, Research question 01, Potential solution: all proved geometric subresults and the nonempty-J affine Ã₂ example, as collected in item.portal.statement (source lines 179–278; the proved conclusions occur in numbered argument 2–8). I read the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings marks this new endpoint defective. The relevant contextual finding pdf-unrestricted-finite-cw concerns original Remark 3.27 and corrects it to: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” The Ã₂ conclusion retains the reported obstruction upstairs and makes no obstruction claim downstairs. The finding pdf-prop36-ambient-ball-inference concerns an original proof inference, expressly retaining relative local finiteness; it is not treated as a defective theorem statement. Finite S expresses finite rank, with no finite-W hypothesis; connectedness, canonical positive semidefiniteness, corank one, rank at least three, and nonempty proper J are explicit. The product-cone complement has its actual inherited dual-coordinate topology. Complex functions on S with zero J-coordinates realize the complexified relative dual; the kernel of height on this complex subspace is the translation space of the nonempty affine slice, so its complex finrank states precisely dimension r−1. Both arrangements are sets of distinct nonempty slices. The normalization and inverse are fixed coordinatewise by the stated division and multiplication formulas. The r=1 clause includes only an equivalence between the complete compatible extension/classifying-model assertion and the unresolved Artin self-normaliser equality; it asserts neither side unconditionally. Its covering row uses actual lifted-endpoint monodromy and commuting comparison squares over the identity of the Coxeter normalizer quotient. MulOpposite implements first-path-first fundamental-group multiplication, and CW homotopy type is included in the K(G,1) predicate. Higher vanishing is at every basepoint, including the affine rank-three consequence. The example uses the actual presentation-defined Ã₂ Coxeter group, J={1}, δ=α₀+α₁+α₂ and w=s₀s₁s₂s₁. Its puncture set is required to contain every integer, without replacing it by that subset. Integral H₁ is the actual singular homology functor with Int coefficients. Small circular meridians and the normalized winding maps are specified pointwise; their induced homology compositions are the identity or zero, giving the Kronecker evaluations and integrally independent meridian classes both in the punctured line and upstairs. Failure of finite generation and failure of a finite CW homotopy model are explicit. No higher-dimensional asphericity or general affine Artin normalizer comparison is assumed. The single endpoint type elaborates with the four configured imports and Lean v4.36.0-rc2; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffineRelativeGeometricPartialResults : let cone := fun {S : Type} (M : CoxeterMatrix S) =>
  {f : ArtinNormalisers.Theorem18.Dual S |
    ∃ (w : CoxeterMatrix.Group M) (g : ArtinNormalisers.Theorem18.Dual S),
      (∀ s : S, 0 ≤ g (ArtinNormalisers.Theorem18.simpleRoot s)) ∧
      ArtinNormalisers.Theorem18.dualAction M w g = f};
let relativeInterior := fun {S : Type} (M : CoxeterMatrix S) (J : Set S) =>
  interior {f : ArtinNormalisers.Theorem18.relativeSubspace J | f.val ∈ cone M};
let complement := fun {S : Type} (M : CoxeterMatrix S) (J : Set S) =>
  {z : ArtinNormalisers.Theorem18.relativeSubspace J ×
      ArtinNormalisers.Theorem18.relativeSubspace J //
    z.1 ∈ relativeInterior M J ∧ z.2 ∈ relativeInterior M J ∧
    ∀ H ∈ ArtinNormalisers.Theorem18.restrictedArrangement M J,
      ¬(z.1 ∈ H ∧ z.2 ∈ H)};
let pairing := fun {S : Type} (v : Finsupp S Real) (z : S → Complex) =>
  Finsupp.sum v (fun s a => Complex.ofReal a * z s);
let coordinates := fun {S : Type} (J : Set S)
    (z : ArtinNormalisers.Theorem18.relativeSubspace J ×
      ArtinNormalisers.Theorem18.relativeSubspace J) (s : S) =>
  Complex.ofReal (z.1.val (ArtinNormalisers.Theorem18.simpleRoot s)) +
    Complex.I * Complex.ofReal (z.2.val (ArtinNormalisers.Theorem18.simpleRoot s));
let Q := {a : Complex // 0 < a.re ∧ 0 < a.im};
let cwModel := fun (X : TopCat.{0}) =>
  ∃ K : TopCat.{0}, Nonempty (Topology.CWComplex (Set.univ : Set K)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X K);
let finiteModel := fun (X : TopCat.{0}) =>
  ∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
    letI : Topology.CWComplex (Set.univ : Set K) := c;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X K);
let isKOne := fun (G X : Type) [Group G] [TopologicalSpace X] =>
  PathConnectedSpace X ∧ cwModel (TopCat.of X) ∧
    ∀ x : X, Nonempty (MulEquiv (MulOpposite (FundamentalGroup X x)) G) ∧
      ∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x);
let compatibleModel := fun {S : Type} (M : CoxeterMatrix S) (J : Set S) =>
  let X := complement M J;
  let G := ArtinNormalisers.Artin.coxeterNormalizerQuotient M J;
  let NA := ArtinNormalisers.Artin.normalizerQuotient M J;
  let NP := ArtinNormalisers.Artin.pureNormalizerImage M J;
  ∃ action : MulAction G X,
    letI : MulAction G X := action;
    (∀ (g : G) (z : X), (g • z).val =
      (ArtinNormalisers.Theorem18.quotientRepresentation M J g z.val.1,
       ArtinNormalisers.Theorem18.quotientRepresentation M J g z.val.2)) ∧
    let O := Quotient (MulAction.orbitRel G X);
    let q : X → O := Quotient.mk (MulAction.orbitRel G X);
    ∃ hp : IsQuotientCoveringMap q G,
      isKOne NA O ∧ ∀ x : X,
        let inclusion : MulOpposite (FundamentalGroup X x) →*
            MulOpposite (FundamentalGroup O (q x)) :=
          MonoidHom.op (FundamentalGroup.map
            ⟨q, Topology.IsQuotientMap.continuous
              (IsQuotientCoveringMap.toIsQuotientMap hp)⟩ x);
        let monodromy : MulOpposite (FundamentalGroup O (q x)) →* G :=
          MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.opOp G)))
            (MonoidHom.op
              (IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x, rfl⟩));
        (Function.Injective (ArtinNormalisers.Artin.pureNormalizerInclusion M J) ∧
          MonoidHom.range (ArtinNormalisers.Artin.pureNormalizerInclusion M J) =
            MonoidHom.ker (ArtinNormalisers.Artin.normalizerQuotientMap M J) ∧
          Function.Surjective (ArtinNormalisers.Artin.normalizerQuotientMap M J)) ∧
        (Function.Injective inclusion ∧ MonoidHom.range inclusion =
          MonoidHom.ker monodromy ∧ Function.Surjective monodromy) ∧
        ∃ (eP : MulEquiv NP (MulOpposite (FundamentalGroup X x)))
          (eA : MulEquiv NA (MulOpposite (FundamentalGroup O (q x)))),
          (∀ p : NP, inclusion (eP p) =
            eA (ArtinNormalisers.Artin.pureNormalizerInclusion M J p)) ∧
          (∀ a : NA, monodromy (eA a) =
            ArtinNormalisers.Artin.normalizerQuotientMap M J a);
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let V := Finsupp S Real;
  let D := ArtinNormalisers.Theorem18.Dual S;
  let B := CoxeterMatrix.geometricForm M;
  let W := CoxeterMatrix.Group M;
  let rho := CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem M);
  (Nonempty S ∧ ∀ s t : S,
    Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
  (∀ v : V, 0 ≤ B v v) →
  Module.finrank Real (LinearMap.ker B) = 1 →
  3 ≤ Nat.card S →
  ∀ J : Set S, Set.Nonempty J → J ⊂ (Set.univ : Set S) →
  (∃ δ : V, (∀ s : S, 0 < δ s) ∧
    LinearMap.ker B = Submodule.span Real ({δ} : Set V)) ∧
  ∀ δ : V, (∀ s : S, 0 < δ s) →
    LinearMap.ker B = Submodule.span Real ({δ} : Set V) →
  let E := ArtinNormalisers.Theorem18.relativeSubspace J;
  let h : D → Real := fun f => f δ;
  let r := Nat.card {s : S // s ∉ J};
  let F := {f : E // h f.val = 1};
  let hC : (S → Complex) →ₗ[Complex] Complex :=
    Finsupp.sum δ (fun s a => Complex.ofReal a •
      (LinearMap.proj s : (S → Complex) →ₗ[Complex] Complex));
  let EC : Submodule Complex (S → Complex) :=
    iInf (fun j : J => LinearMap.ker
      (LinearMap.proj j.val : (S → Complex) →ₗ[Complex] Complex));
  let FC := {z : EC // hC z.val = 1};
  let arrangement : Set (Set F) :=
    {L | Set.Nonempty L ∧ ∃ v ∈ ArtinNormalisers.Theorem18.retainedRoots M J,
      L = {f : F | f.val.val v = 0}};
  let complexArrangement : Set (Set FC) :=
    {L | ∃ v ∈ ArtinNormalisers.Theorem18.retainedRoots M J,
      (∃ f : F, f.val.val v = 0) ∧
      L = {z : FC | pairing v z.val.val = 0}};
  let Y := {z : FC // ∀ L ∈ complexArrangement, z ∉ L};
  let X := complement M J;
  let height : X → Complex := fun z =>
    Complex.ofReal (h z.val.1.val) + Complex.I * Complex.ofReal (h z.val.2.val);
  (∀ w : W, rho w δ = δ) ∧
  (∀ (w : W) (f : D), h (ArtinNormalisers.Theorem18.dualAction M w f) = h f) ∧
  cone M = {f : D | 0 < h f} ∪ ({0} : Set D) ∧
  (∃ f : E, h f.val ≠ 0) ∧
  relativeInterior M J = {f : E | 0 < h f.val} ∧
  (∀ f : E, f ∈ relativeInterior M J → f.val ∈ interior (cone M)) ∧
  (∀ T : Set S, T ⊂ (Set.univ : Set S) →
    Finite (ArtinNormalisers.Artin.coxeterParabolic M T)) ∧
  {f : D | ∀ w ∈ ArtinNormalisers.Artin.coxeterParabolic M J,
    ArtinNormalisers.Theorem18.dualAction M w f = f} = (E : Set D) ∧
  Module.finrank Complex (LinearMap.ker (LinearMap.domRestrict hC EC)) = r - 1 ∧
  Nonempty FC ∧
  (∃ e : Homeomorph X (Q × Y),
    (∀ z : X, (e z).1.val = height z) ∧
    (∀ (z : X) (s : S),
      (e z).2.val.val.val s = coordinates J z.val s / height z) ∧
    (∀ (p : Q × Y) (s : S),
      coordinates J (e.symm p).val s = p.1.val * p.2.val.val.val s)) ∧
  ContractibleSpace Q ∧
  (r = 1 →
    Nonempty F ∧ Subsingleton F ∧ Subsingleton FC ∧
    Nonempty Y ∧ Subsingleton Y ∧ arrangement = ∅ ∧ complexArrangement = ∅ ∧
    Nonempty (Homeomorph X Q) ∧ ContractibleSpace X ∧
    Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic M J : Set W) =
      ArtinNormalisers.Artin.coxeterParabolic M J ∧
    Subsingleton (ArtinNormalisers.Artin.coxeterNormalizerQuotient M J) ∧
    (compatibleModel M J ↔
      Subgroup.normalizer (ArtinNormalisers.Artin.parabolic M J :
        Set (ArtinNormalisers.Artin.Group M)) = ArtinNormalisers.Artin.parabolic M J)) ∧
  (r = 2 →
    ∃ (b : V) (coordinate : Homeomorph F Real) (Λ : Set Real),
      (∀ f : F, coordinate f = f.val.val b) ∧
      Λ = {t : Real | ∃ f : F, coordinate f = t ∧
        ∃ L ∈ arrangement, f ∈ L} ∧
      (∀ K : Set Real, IsCompact K → Set.Finite (Λ ∩ K)) ∧
      (∀ L : Set F, L ∈ arrangement → ∃ t ∈ Λ,
        L = {f : F | coordinate f = t}) ∧
      (∃ e : Homeomorph Y {z : Complex // z ∉ Set.image Complex.ofReal Λ},
        ∀ z : Y, (e z).val = pairing b z.val.val.val) ∧
      (∃ e : Homeomorph X (Q × {z : Complex // z ∉ Set.image Complex.ofReal Λ}),
        (∀ z : X, (e z).1.val = height z) ∧
        ∀ z : X, (e z).2.val = pairing b (coordinates J z.val) / height z)) ∧
  ((r = 1 ∨ r = 2 ∨ Nat.card S = 3) →
    PathConnectedSpace X ∧ ∀ (x : X) (n : Nat),
      2 ≤ n → Subsingleton (HomotopyGroup.Pi n X x))) ∧
(∀ M : CoxeterMatrix (Fin 3),
  (∀ i j : Fin 3, i ≠ j → M i j = 3) →
  let J : Set (Fin 3) := {1};
  let E := ArtinNormalisers.Theorem18.relativeSubspace J;
  let V := Finsupp (Fin 3) Real;
  let W := CoxeterMatrix.Group M;
  let alpha := ArtinNormalisers.Theorem18.simpleRoot (I := Fin 3);
  let δ : V := alpha 0 + alpha 1 + alpha 2;
  let rho := CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem M);
  let w : W := CoxeterMatrix.simple M 0 * CoxeterMatrix.simple M 1 *
    CoxeterMatrix.simple M 2 * CoxeterMatrix.simple M 1;
  let H : Int → Set E := fun n =>
    {f : E | f.val (alpha 2) - (n : Real) * f.val δ = 0};
  let X := complement M J;
  let a : X → Complex := fun z =>
    Complex.ofReal (z.val.1.val δ) + Complex.I * Complex.ofReal (z.val.2.val δ);
  let b : X → Complex := fun z =>
    Complex.ofReal (z.val.1.val (alpha 2)) +
      Complex.I * Complex.ofReal (z.val.2.val (alpha 2));
  rho w (alpha 2) = alpha 2 - δ ∧ rho w δ = δ ∧
  (∀ n : Int, alpha 2 - (n : Real) • δ ∈ ArtinNormalisers.Theorem18.roots M) ∧
  Function.Injective H ∧
  (∀ n : Int, ∃ L ∈ ArtinNormalisers.Theorem18.restrictedArrangement M J,
    (L : Set E) = H n) ∧
  ∃ Λ : Set Real,
    Λ = {t : Real | ∃ f : E, f.val δ = 1 ∧ f.val (alpha 2) = t ∧
      ∃ L ∈ ArtinNormalisers.Theorem18.restrictedArrangement M J, f ∈ L} ∧
    (∀ n : Int, (n : Real) ∈ Λ) ∧
    (∀ K : Set Real, IsCompact K → Set.Finite (Λ ∩ K)) ∧
    let P := {z : Complex // z ∉ Set.image Complex.ofReal Λ};
    let C := {z : Complex // Norm.norm z = 1};
    let H1 : CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Int) :=
      (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Int) 1).obj
        (ModuleCat.of Int Int);
    let induced := fun {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
      (f : ContinuousMap T U) =>
      ModuleCat.Hom.hom (H1.map (TopCat.ofHom f));
    ∃ (e : Homeomorph X (Q × P)) (radius : Int → Real)
      (meridian : Int → ContinuousMap C P)
      (winding : Int → ContinuousMap P C)
      (evaluation : (H1.obj (TopCat.of C)) ≃ₗ[Int] Int)
      (a₀ : Q) (liftedMeridian : Int → ContinuousMap C X),
      (∀ z : X, (e z).1.val = a z ∧ (e z).2.val = b z / a z) ∧
      (∀ n : Int, 0 < radius n ∧ ∀ t ∈ Λ,
        Norm.norm (t - (n : Real)) ≤ radius n → t = (n : Real)) ∧
      (∀ (n : Int) (z : C), (meridian n z).val =
        (n : Complex) + Complex.ofReal (radius n) * z.val) ∧
      (∀ (n : Int) (z : P), (winding n z).val =
        (z.val - (n : Complex)) / Complex.ofReal (Norm.norm (z.val - (n : Complex)))) ∧
      (∀ (n : Int) (z : C), e (liftedMeridian n z) = (a₀, meridian n z)) ∧
      (∀ m n : Int, LinearMap.comp (induced (winding m)) (induced (meridian n)) =
        if m = n then LinearMap.id else 0) ∧
      (let classes := fun n : Int => induced (meridian n) (evaluation.symm 1);
       (∀ m n : Int, evaluation (induced (winding m) (classes n)) =
         if m = n then 1 else 0) ∧ LinearIndependent Int classes) ∧
      (let classes := fun n : Int => induced (liftedMeridian n) (evaluation.symm 1);
       LinearIndependent Int classes) ∧
      ¬ Module.Finite Int (H1.obj (TopCat.of X)) ∧
      ¬ finiteModel (TopCat.of X))
```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, AlgebraicNormalizerExactSequence, AffinePositiveRadical, AffineSliceRealization, ChamberPointStabilizers, PuncturedDiskAsphericity, FiniteHomologyEulerInterfaces, CoveringAndProductHomotopyInterfaces.

Existing repository dependencies: ExistingRelativeLocalFiniteness.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffineRelativeGeometricPartialResults.json), [proof](ResearchProofs/AffineRelativeGeometricPartialResults.lean), [compilation evidence](evidence/AffineRelativeGeometricPartialResults-compile.json).

## PartialProductFamilyNormalizerSolution: Potential solution 01: complete product-family normaliser theorem, all factor classes and examples

Main theorem; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Work in ZFC with finite-rank Coxeter systems and the report's product-cone complements. For a pair (W,J), the complete Theorem 1.8 assertion means an isomorphism between 1→N(P,J)→N(A,J)→G→1 and 1→π₁(M,x)→π₁(M/G,x̄)→G→1 inducing the identity of G=N(W,J), together with both classifying-space assertions M≃K(N(P,J),1) and M/G≃K(N(A,J),1), including CW homotopy type.

This complete assertion is closed under finite Coxeter direct products. Explicitly, let S=⊔_i S_i be a finite partition with cross-factor Coxeter labels 2 and J_i=J∩S_i. Then W=∏W_i, A=∏A_i, W_J=∏W_{J_i}, A_J=∏A_{J_i}, π=∏π_i and P=∏P_i. Both normalisers split componentwise; N(A,J)≅∏N(A_i,J_i), N(W,J)≅∏N(W_i,J_i) and N(P,J)≅∏N(P_i,J_i), with the actual injections and quotient maps given by the product maps. The canonical representation, relative spaces and relative cone interiors split; restricted hyperplanes are cylindrical over factor hyperplanes. Thus M≅∏M_i equivariantly and M/G≅∏(M_i/G_i). The quotient covering is the product of the factor coverings. The induced fundamental-group identifications, injections and deck endpoint maps are componentwise, so factor extension comparisons give a product comparison over the identity of ∏G_i. Higher homotopy groups also split, yielding upstairs and downstairs asphericity from the factors. The stated family has finite-dimensional paracompact Hausdorff smooth manifold models (including points), with free properly discontinuous quotient actions; smooth triangulation supplies CW type for both spaces and their finite products.

Consequently the complete assertion holds if every factor pair is of one of these four classes: (i) W_i is spherical, with arbitrary J_i; (ii) W_i is irreducible affine and J_i=∅; (iii) W_i is infinite dihedral and J_i is a singleton; or (iv) J_i=S_i, with W_i otherwise arbitrary of finite rank. The spherical input retains its Choice hypothesis. The empty-J affine input is the classical affine theorem, with the canonical product-cone complement compared to Q times the ordinary complex affine-arrangement complement by homogenization and division by nonzero complex height; this is not a nonempty-J affine normaliser theorem.

For J=S in any finite rank, Θ_J={0}, its relative cone interior is {0}, the arrangement is empty and M is a point; all three normaliser groups in the sequences are trivial. For infinite dihedral W=⟨s,t | s²=t²=1⟩ and J a singleton, A=F(σ_s,σ_t), Norm_W(W_J)=W_J and Norm_A(A_J)=A_J; hence N(A,J)=N(P,J)=N(W,J)=1 and M≅(0,∞)². More explicitly, if x=f(α_s), y=f(α_t), a=x+y and b=x, the dual generators fix a and send b to −b and 2a−b. The Tits cone is {a>0}∪{0}, the root hyperplanes are b=ka for k∈Z, and the singleton relative cone is a positive ray. Interchange s,t for the other singleton.

In particular the complete assertion holds for every J when every irreducible component has rank at most two: finite dihedral and rank-one components are spherical, and the infinite-dihedral empty, singleton and full subsets are all covered. For the concrete mixed example of two infinite-dihedral factors and J={s₁}, N(A,J)≅F(σ_{s₂},σ_{t₂}), N(W,J)≅W₂, N(P,J)≅ker(A₂→W₂), and M≅Q²×(C∖Z), where Q={Re z>0, Im z>0}. This example has the asserted asphericity and compatible group identifications without a general finite-CW assertion. The product-family result proves neither Conjecture 1.10 in general nor a new irreducible affine nonempty-proper-J case of rank at least three.

[§3, Potential solution 01: Potential solution (Evidence status: Proved partial result); Numbered argument 1–12, including CW type in 11 and the rank-two and mixed examples in 12; local source lines 282–377](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected new result has item.article = null. The user explicitly directs the Alphabeta report endpoint for the four new results and says to treat that report as their original statement. Therefore the source is portal: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, §3, Potential solution 01, Potential solution (Solution scope: partial; Evidence status: Proved partial result), including its complete product-family assertion and explicit full-parabolic, infinite-dihedral, rank-two and mixed examples (local source lines 282–377, numbered argument 1–12). No article theorem number is attributed to this new result. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings marks this new portal endpoint defective. The related finding pdf-unrestricted-finite-cw concerns original Remark 3.27; its exact correction is to keep the Salvetti homotopy model generally and assert finiteness only for a finite relative arrangement, in particular in spherical type. Accordingly CW here means existence of a CW homotopy model, with no finite-CW assertion. The finding pdf-normaliser-surjectivity-proof concerns an omitted argument in Lemma 2.8, not a defective theorem statement. Portal selection follows the missing original statement and explicit user direction, independently of that proof finding. The type uses the actual presentation-defined Artin and Coxeter groups, standard parabolics, pure kernel, normalizer quotients, pure image, and their actual injection and quotient maps. Cone, RC, RI and X are local notation for the canonical dual Tits cone, its intersection with the relative subspace, the relative interior and the product-cone arrangement complement. X has its inherited topology; Y has the orbit quotient topology. The existential actions are fixed by the diagonal quotientRepresentation formula and quantify only finite-rank systems. Complete includes both short exact rows, isomorphisms commuting over the identity of N(W,J), both based K(G,1) assertions for every basepoint, nonemptiness and CW type. The actual covering inclusion and lifted-endpoint map are specified; MulOpposite implements the article’s first-path-first multiplication convention. ZFC’s Choice convention, including the spherical supplier’s retained Choice use, is interpreted in Lean’s classical foundations through Classical.choice. Finite S expresses finite rank, while Finite (CoxeterMatrix.Group M) occurs only in the spherical class. The finite partition is encoded by an equivalence S ≃ Sigma Si with the stated factor restrictions and cross labels 2. Product isomorphisms are fixed on standard generators and quotient representatives, and preserve the injection, projection, equivariant complements, orbit projections and coordinate fundamental and higher homotopy maps. The four factor alternatives preserve arbitrary J in spherical type, empty J in connected affine type, singleton J in infinite-dihedral type, and full J in arbitrary finite rank. Affine means connected diagram and positive semidefinite canonical form with one-dimensional radical, using entry 0 for infinity. Smooth records finite-dimensional paracompact Hausdorff smooth manifold models, including dimension zero. The rank-two condition bounds the size of every diagram component, not total rank. The dihedral coordinate identities, root hyperplanes, positive-ray interior, normalizer equalities and positive-quadrant homeomorphism are explicit. The mixed example retains the second factor’s actual pure kernel and compatible group maps, and its Q² × (Complex minus Int) model; Q is the open complex quadrant. No unresolved relative conjecture, general affine nonempty-proper-J theorem, or higher-rank indefinite assertion is assumed or concluded. The complete type elaborates with exactly input.imports on the requested Lean version using default elaboration limits; this checks the endpoint expression and does not claim a proof of the theorem. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem PartialProductFamilyNormalizerSolution : let Cone := fun (S : Type) (M : CoxeterMatrix S) =>
  {f : ArtinNormalisers.Theorem18.Dual S | ∃ (w : CoxeterMatrix.Group M)
    (g : ArtinNormalisers.Theorem18.Dual S),
    ArtinNormalisers.Landmark1.IsDominant g ∧
    ArtinNormalisers.Theorem18.dualAction M w g = f};
let RC := fun (S : Type) (M : CoxeterMatrix S) (J : Set S) =>
  {f : ArtinNormalisers.Theorem18.relativeSubspace J | f.val ∈ Cone S M};
let RI := fun (S : Type) (M : CoxeterMatrix S) (J : Set S) =>
  interior (RC S M J);
let X := fun (S : Type) (M : CoxeterMatrix S) (J : Set S) =>
  {p : ArtinNormalisers.Theorem18.Complement M J //
    p.val.1 ∈ RI S M J ∧ p.val.2 ∈ RI S M J};
let G := fun (S : Type) (M : CoxeterMatrix S) (J : Set S) =>
  ArtinNormalisers.Artin.coxeterNormalizerQuotient M J;
∃ actions : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S),
  MulAction (G S M J) (X S M J),
letI : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S),
  MulAction (G S M J) (X S M J) := actions;
let Y := fun (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S) =>
  Quotient (MulAction.orbitRel (G S M J) (X S M J));
let q := fun (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S) =>
  (Quotient.mk (MulAction.orbitRel (G S M J) (X S M J)) : X S M J → Y S M J);
let Inc := fun (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S)
  (hp : IsQuotientCoveringMap (q S M J) (G S M J)) (x : X S M J) =>
  MonoidHom.op (FundamentalGroup.map
    ⟨q S M J, Topology.IsQuotientMap.continuous (IsQuotientCoveringMap.toIsQuotientMap hp)⟩ x);
let Deck := fun (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S)
  (hp : IsQuotientCoveringMap (q S M J) (G S M J)) (x : X S M J) =>
  MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.opOp (G S M J))))
    (MonoidHom.op (IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x, rfl⟩));
let CW := fun (Z : Type) [TopologicalSpace Z] =>
  ∃ (K : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set K)),
    Nonempty (ContinuousMap.HomotopyEquiv Z K);
let Smooth := fun (Z : Type) [TopologicalSpace Z] =>
  ∃ (n : Nat) (T : Type) (t : TopologicalSpace T),
    letI : TopologicalSpace T := t;
    ∃ (_ : ChartedSpace (Fin n → Real) T),
      IsManifold (modelWithCornersSelf Real (Fin n → Real))
        ((⊤ : ENat) : WithTop ENat) T ∧
      T2Space T ∧ ParacompactSpace T ∧ Nonempty (Homeomorph Z T);
let Complete := fun (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S) =>
  let Z := X S M J;
  let B := Y S M J;
  let p := q S M J;
  (Function.Injective (ArtinNormalisers.Artin.pureNormalizerInclusion M J) ∧
    MonoidHom.range (ArtinNormalisers.Artin.pureNormalizerInclusion M J) =
      MonoidHom.ker (ArtinNormalisers.Artin.normalizerQuotientMap M J) ∧
    Function.Surjective (ArtinNormalisers.Artin.normalizerQuotientMap M J)) ∧
  Nonempty Z ∧
  ∃ hp : IsQuotientCoveringMap p (G S M J),
    (∀ x : Z,
      let inc : MulOpposite (FundamentalGroup Z x) →*
          MulOpposite (FundamentalGroup B (p x)) :=
        MonoidHom.op (FundamentalGroup.map
          ⟨p, Topology.IsQuotientMap.continuous
            (IsQuotientCoveringMap.toIsQuotientMap hp)⟩ x);
      let deck : MulOpposite (FundamentalGroup B (p x)) →* G S M J :=
        MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (MulEquiv.opOp (G S M J))))
          (MonoidHom.op (IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x, rfl⟩));
      (Function.Injective inc ∧ MonoidHom.range inc = MonoidHom.ker deck ∧
        Function.Surjective deck) ∧
      (∃ (eP : ArtinNormalisers.Artin.pureNormalizerImage M J ≃*
            MulOpposite (FundamentalGroup Z x))
         (eA : ArtinNormalisers.Artin.normalizerQuotient M J ≃*
            MulOpposite (FundamentalGroup B (p x))),
        (∀ u, inc (eP u) = eA (ArtinNormalisers.Artin.pureNormalizerInclusion M J u)) ∧
        (∀ a, deck (eA a) = ArtinNormalisers.Artin.normalizerQuotientMap M J a)) ∧
      TauCeti.IsEilenbergMacLaneSpaceOne
        (ArtinNormalisers.Artin.pureNormalizerImage M J) Z x ∧
      TauCeti.IsEilenbergMacLaneSpaceOne
        (ArtinNormalisers.Artin.normalizerQuotient M J) B (p x)) ∧
    CW Z ∧ CW B;
let Affine := fun (S : Type) (M : CoxeterMatrix S) =>
  (∀ i j : S, Relation.ReflTransGen (fun a b : S => a ≠ b ∧ M a b ≠ 2) i j) ∧
  (∀ v : ArtinNormalisers.Theorem18.Vector S, 0 ≤ CoxeterMatrix.geometricForm M v v) ∧
  Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1;
let Dihedral := fun (S : Type) (M : CoxeterMatrix S) =>
  Nonempty (Equiv S (Fin 2)) ∧ ∀ s t : S, s ≠ t → M s t = 0;
let Class := fun (S : Type) (M : CoxeterMatrix S) (J : Set S) =>
  Finite (CoxeterMatrix.Group M) ∨
  (Affine S M ∧ J = ∅) ∨
  (Dihedral S M ∧ ∃ s : S, J = {s}) ∨ J = Set.univ;
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S)
  (g : G S M J) (x : X S M J),
  (g • x).val.val =
    (ArtinNormalisers.Theorem18.quotientRepresentation M J g x.val.val.1,
     ArtinNormalisers.Theorem18.quotientRepresentation M J g x.val.val.2)) ∧
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S),
  Class S M J → Complete S M J ∧ Smooth (X S M J) ∧ Smooth (Y S M J))
 ∧
(∀ (S ι : Type) [Finite S] [Finite ι]
  (Si : ι → Type) [∀ i, Finite (Si i)]
  (M : CoxeterMatrix S) (Mi : ∀ i, CoxeterMatrix (Si i))
  (e : Equiv S (Sigma Si)) (J : Set S),
  (∀ i (s t : Si i), M (e.symm ⟨i,s⟩) (e.symm ⟨i,t⟩) = Mi i s t) →
  (∀ i j, i ≠ j → ∀ (s : Si i) (t : Si j),
    M (e.symm ⟨i,s⟩) (e.symm ⟨j,t⟩) = 2) →
  let Ji := fun i => {s : Si i | e.symm ⟨i,s⟩ ∈ J};
  (∃ (eW : CoxeterMatrix.Group M ≃* (∀ i, CoxeterMatrix.Group (Mi i)))
     (eA : ArtinNormalisers.Artin.Group M ≃* (∀ i, ArtinNormalisers.Artin.Group (Mi i)))
     (eP : ArtinNormalisers.Artin.pure M ≃* (∀ i, ArtinNormalisers.Artin.pure (Mi i)))
     (eNA : ArtinNormalisers.Artin.normalizerQuotient M J ≃*
       (∀ i, ArtinNormalisers.Artin.normalizerQuotient (Mi i) (Ji i)))
     (eNW : G S M J ≃* (∀ i, G (Si i) (Mi i) (Ji i)))
     (eNP : ArtinNormalisers.Artin.pureNormalizerImage M J ≃*
       (∀ i, ArtinNormalisers.Artin.pureNormalizerImage (Mi i) (Ji i)))
     (eV : ArtinNormalisers.Theorem18.Vector S ≃ₗ[Real]
       (∀ i, ArtinNormalisers.Theorem18.Vector (Si i)))
     (eD : ArtinNormalisers.Theorem18.Dual S ≃L[Real]
       (∀ i, ArtinNormalisers.Theorem18.Dual (Si i)))
     (eE : ArtinNormalisers.Theorem18.relativeSubspace J ≃L[Real]
       (∀ i, ArtinNormalisers.Theorem18.relativeSubspace (Ji i)))
     (eX : Homeomorph (X S M J) (∀ i, X (Si i) (Mi i) (Ji i)))
     (eY : Homeomorph (Y S M J) (∀ i, Y (Si i) (Mi i) (Ji i))),
    (∀ i (s : Si i),
      eW (CoxeterMatrix.simple M (e.symm ⟨i,s⟩)) i = CoxeterMatrix.simple (Mi i) s) ∧
    (∀ i j, i ≠ j → ∀ s : Si i,
      eW (CoxeterMatrix.simple M (e.symm ⟨i,s⟩)) j = 1) ∧
    (∀ i (s : Si i),
      eA (ArtinNormalisers.Artin.generator M (e.symm ⟨i,s⟩)) i =
        ArtinNormalisers.Artin.generator (Mi i) s) ∧
    (∀ i j, i ≠ j → ∀ s : Si i,
      eA (ArtinNormalisers.Artin.generator M (e.symm ⟨i,s⟩)) j = 1) ∧
    (∀ a i, eW (ArtinNormalisers.Artin.projection M a) i =
      ArtinNormalisers.Artin.projection (Mi i) (eA a i)) ∧
    (∀ p i, (eP p i).val = eA p.val i) ∧
    Subgroup.map eW.toMonoidHom (ArtinNormalisers.Artin.coxeterParabolic M J) =
      Subgroup.pi Set.univ (fun i => ArtinNormalisers.Artin.coxeterParabolic (Mi i) (Ji i)) ∧
    Subgroup.map eA.toMonoidHom (ArtinNormalisers.Artin.parabolic M J) =
      Subgroup.pi Set.univ (fun i => ArtinNormalisers.Artin.parabolic (Mi i) (Ji i)) ∧
    Subgroup.map eA.toMonoidHom (ArtinNormalisers.Artin.pure M) =
      Subgroup.pi Set.univ (fun i => ArtinNormalisers.Artin.pure (Mi i)) ∧
    Subgroup.map eA.toMonoidHom
      (Subgroup.normalizer (ArtinNormalisers.Artin.parabolic M J : Set (ArtinNormalisers.Artin.Group M))) =
      Subgroup.pi Set.univ (fun i => Subgroup.normalizer
        (ArtinNormalisers.Artin.parabolic (Mi i) (Ji i) : Set (ArtinNormalisers.Artin.Group (Mi i)))) ∧
    Subgroup.map eW.toMonoidHom
      (Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic M J : Set (CoxeterMatrix.Group M))) =
      Subgroup.pi Set.univ (fun i => Subgroup.normalizer
        (ArtinNormalisers.Artin.coxeterParabolic (Mi i) (Ji i) : Set (CoxeterMatrix.Group (Mi i)))) ∧
    (∀ n : Subgroup.normalizer (ArtinNormalisers.Artin.parabolic M J : Set (ArtinNormalisers.Artin.Group M)),
      ∀ i, ∃ h : eA n.val i ∈ Subgroup.normalizer
        (ArtinNormalisers.Artin.parabolic (Mi i) (Ji i) : Set (ArtinNormalisers.Artin.Group (Mi i))),
      eNA (QuotientGroup.mk'
        ((ArtinNormalisers.Artin.parabolic M J).subgroupOf
          (Subgroup.normalizer (ArtinNormalisers.Artin.parabolic M J : Set (ArtinNormalisers.Artin.Group M)))) n) i =
        QuotientGroup.mk' ((ArtinNormalisers.Artin.parabolic (Mi i) (Ji i)).subgroupOf
          (Subgroup.normalizer (ArtinNormalisers.Artin.parabolic (Mi i) (Ji i) : Set (ArtinNormalisers.Artin.Group (Mi i)))))
          ⟨eA n.val i,h⟩) ∧
    (∀ n : Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic M J : Set (CoxeterMatrix.Group M)),
      ∀ i, ∃ h : eW n.val i ∈ Subgroup.normalizer
        (ArtinNormalisers.Artin.coxeterParabolic (Mi i) (Ji i) : Set (CoxeterMatrix.Group (Mi i))),
      eNW (QuotientGroup.mk'
        ((ArtinNormalisers.Artin.coxeterParabolic M J).subgroupOf
          (Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic M J : Set (CoxeterMatrix.Group M)))) n) i =
        QuotientGroup.mk' ((ArtinNormalisers.Artin.coxeterParabolic (Mi i) (Ji i)).subgroupOf
          (Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic (Mi i) (Ji i) : Set (CoxeterMatrix.Group (Mi i)))))
          ⟨eW n.val i,h⟩) ∧
    (∀ p i, eNA (ArtinNormalisers.Artin.pureNormalizerInclusion M J p) i =
      ArtinNormalisers.Artin.pureNormalizerInclusion (Mi i) (Ji i) (eNP p i)) ∧
    (∀ a i, eNW (ArtinNormalisers.Artin.normalizerQuotientMap M J a) i =
      ArtinNormalisers.Artin.normalizerQuotientMap (Mi i) (Ji i) (eNA a i)) ∧
    (∀ v i (s : Si i), eV v i s = v (e.symm ⟨i,s⟩)) ∧
    (∀ f i (s : Si i),
      eD f i (ArtinNormalisers.Theorem18.simpleRoot s) =
        f (ArtinNormalisers.Theorem18.simpleRoot (e.symm ⟨i,s⟩))) ∧
    (∀ f i (s : Si i),
      (eE f i).val (ArtinNormalisers.Theorem18.simpleRoot s) =
        f.val (ArtinNormalisers.Theorem18.simpleRoot (e.symm ⟨i,s⟩))) ∧
    (∀ (w : CoxeterMatrix.Group M) v i,
      eV (CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem M) w v) i =
        CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem (Mi i)) (eW w i) (eV v i)) ∧
    (∀ (w : CoxeterMatrix.Group M) f i,
      eD (ArtinNormalisers.Theorem18.dualAction M w f) i =
        ArtinNormalisers.Theorem18.dualAction (Mi i) (eW w i) (eD f i)) ∧
    Set.image eD (Cone S M) = Set.pi Set.univ (fun i => Cone (Si i) (Mi i)) ∧
    Set.image eE (RC S M J) = Set.pi Set.univ (fun i => RC (Si i) (Mi i) (Ji i)) ∧
    Set.image eE (RI S M J) = Set.pi Set.univ (fun i => RI (Si i) (Mi i) (Ji i)) ∧
    (∀ H : Submodule Real (ArtinNormalisers.Theorem18.relativeSubspace J),
      H ∈ ArtinNormalisers.Theorem18.restrictedArrangement M J ↔
        ∃ i, ∃ Hi ∈ ArtinNormalisers.Theorem18.restrictedArrangement (Mi i) (Ji i),
          Submodule.map eE.toLinearMap H =
            Submodule.comap (LinearMap.proj i) Hi) ∧
    (∀ x i, (eX x i).val.val = (eE x.val.val.1 i, eE x.val.val.2 i)) ∧
    (∀ g x i, eX (g • x) i = (eNW g i) • (eX x i)) ∧
    (∀ x i, eY (q S M J x) i = q (Si i) (Mi i) (Ji i) (eX x i)) ∧
    ((∀ i, IsCoveringMap (q (Si i) (Mi i) (Ji i))) → IsCoveringMap (q S M J)) ∧
    (∀ x : X S M J,
      ∃ (eu : FundamentalGroup (X S M J) x ≃*
          (∀ i, FundamentalGroup (X (Si i) (Mi i) (Ji i)) (eX x i)))
        (ed : FundamentalGroup (Y S M J) (q S M J x) ≃*
          (∀ i, FundamentalGroup (Y (Si i) (Mi i) (Ji i)) (eY (q S M J x) i))),
      (∀ a i, eu a i = FundamentalGroup.map
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eX, eX.continuous_toFun⟩) x a) ∧
      (∀ a i, ed a i = FundamentalGroup.map
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eY, eY.continuous_toFun⟩) (q S M J x) a)) ∧
    (∀ (hp : IsQuotientCoveringMap (q S M J) (G S M J))
       (hpi : ∀ i, IsQuotientCoveringMap (q (Si i) (Mi i) (Ji i)) (G (Si i) (Mi i) (Ji i)))
       (x : X S M J)
       (hb : ∀ i, eY (q S M J x) i = q (Si i) (Mi i) (Ji i) (eX x i)),
      ∃ (eu : MulOpposite (FundamentalGroup (X S M J) x) ≃*
          (∀ i, MulOpposite (FundamentalGroup (X (Si i) (Mi i) (Ji i)) (eX x i))))
        (ed : MulOpposite (FundamentalGroup (Y S M J) (q S M J x)) ≃*
          (∀ i, MulOpposite (FundamentalGroup (Y (Si i) (Mi i) (Ji i))
            (q (Si i) (Mi i) (Ji i) (eX x i))))),
      (∀ a i, eu a i = MonoidHom.op (FundamentalGroup.map
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eX, eX.continuous_toFun⟩) x) a) ∧
      (∀ a i, ed a i = MonoidHom.op (FundamentalGroup.mapOfEq
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eY, eY.continuous_toFun⟩) (hb i)) a) ∧
      (∀ a i, ed (Inc S M J hp x a) i =
        Inc (Si i) (Mi i) (Ji i) (hpi i) (eX x i) (eu a i)) ∧
      (∀ a i, eNW (Deck S M J hp x a) i =
        Deck (Si i) (Mi i) (Ji i) (hpi i) (eX x i) (ed a i))) ∧
    (∀ (x : X S M J) (n : Nat),
      ∃ (hu : HomotopyGroup.Pi (n+2) (X S M J) x ≃*
          (∀ i, HomotopyGroup.Pi (n+2) (X (Si i) (Mi i) (Ji i)) (eX x i)))
        (hd : HomotopyGroup.Pi (n+2) (Y S M J) (q S M J x) ≃*
          (∀ i, HomotopyGroup.Pi (n+2) (Y (Si i) (Mi i) (Ji i)) (eY (q S M J x) i))),
      (∀ a i, hu a i = HomotopyGroup.map (N := Fin (n+2))
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eX, eX.continuous_toFun⟩) rfl a) ∧
      (∀ a i, hd a i = HomotopyGroup.map (N := Fin (n+2))
        (ContinuousMap.comp (ContinuousMap.eval i) ⟨eY, eY.continuous_toFun⟩) rfl a))) ∧
  ((∀ i, Complete (Si i) (Mi i) (Ji i)) → Complete S M J) ∧
  ((∀ i, Class (Si i) (Mi i) (Ji i)) →
    Complete S M J ∧ Smooth (X S M J) ∧ Smooth (Y S M J) ∧
    (∀ (g : G S M J) (x : X S M J), g • x = x → g = 1) ∧
    ProperlyDiscontinuousSMul (G S M J) (X S M J)))
 ∧
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S) (J : Set S),
  (∀ s : S, Nat.card {t : S // Relation.ReflTransGen
    (fun a b : S => a ≠ b ∧ M a b ≠ 2) s t} ≤ 2) →
  Complete S M J ∧ Smooth (X S M J) ∧ Smooth (Y S M J)) ∧
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  ArtinNormalisers.Theorem18.relativeSubspace (Set.univ : Set S) = ⊥ ∧
  RC S M Set.univ = {0} ∧ RI S M Set.univ = {0} ∧
  ArtinNormalisers.Theorem18.restrictedArrangement M Set.univ = ∅ ∧
  Nonempty (Homeomorph (X S M Set.univ) PUnit.{1}) ∧
  Subsingleton (ArtinNormalisers.Artin.normalizerQuotient M Set.univ) ∧
  Subsingleton (ArtinNormalisers.Artin.pureNormalizerImage M Set.univ) ∧
  Subsingleton (G S M Set.univ) ∧ Complete S M Set.univ) ∧
(∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  Dihedral S M →
  (∃ eA : ArtinNormalisers.Artin.Group M ≃* FreeGroup S,
    ∀ s : S, eA (ArtinNormalisers.Artin.generator M s) = FreeGroup.of s) ∧
  ∀ (s t : S), s ≠ t →
  let a := fun f : ArtinNormalisers.Theorem18.Dual S =>
    f (ArtinNormalisers.Theorem18.simpleRoot s) +
      f (ArtinNormalisers.Theorem18.simpleRoot t);
  let b := fun f : ArtinNormalisers.Theorem18.Dual S =>
    f (ArtinNormalisers.Theorem18.simpleRoot s);
  (∀ f,
    a (ArtinNormalisers.Theorem18.dualAction M (CoxeterMatrix.simple M s) f) = a f ∧
    a (ArtinNormalisers.Theorem18.dualAction M (CoxeterMatrix.simple M t) f) = a f ∧
    b (ArtinNormalisers.Theorem18.dualAction M (CoxeterMatrix.simple M s) f) = -b f ∧
    b (ArtinNormalisers.Theorem18.dualAction M (CoxeterMatrix.simple M t) f) = 2 * a f - b f) ∧
  Cone S M = {f | 0 < a f ∨ f = 0} ∧
  (Set.image (fun r : ArtinNormalisers.Theorem18.Vector S =>
      {f : ArtinNormalisers.Theorem18.Dual S | f r = 0})
      (ArtinNormalisers.Theorem18.roots M) =
    Set.range (fun k : Int => {f : ArtinNormalisers.Theorem18.Dual S | b f = (k : Real) * a f})) ∧
  RI S M {s} = {f | 0 < a f.val} ∧
  ArtinNormalisers.Theorem18.restrictedArrangement M {s} = {⊥} ∧
  Subgroup.normalizer (ArtinNormalisers.Artin.coxeterParabolic M {s} : Set (CoxeterMatrix.Group M)) =
    ArtinNormalisers.Artin.coxeterParabolic M {s} ∧
  Subgroup.normalizer (ArtinNormalisers.Artin.parabolic M {s} : Set (ArtinNormalisers.Artin.Group M)) =
    ArtinNormalisers.Artin.parabolic M {s} ∧
  Subsingleton (ArtinNormalisers.Artin.normalizerQuotient M {s}) ∧
  Subsingleton (ArtinNormalisers.Artin.pureNormalizerImage M {s}) ∧
  Subsingleton (G S M {s}) ∧
  (∃ h : Homeomorph (X S M {s}) ({r : Real // 0 < r} × {r : Real // 0 < r}),
    ∀ x, (h x).1.val = a x.val.val.1.val ∧ (h x).2.val = a x.val.val.2.val) ∧
  Complete S M {s}) ∧
(let Q := {z : Complex // 0 < Complex.re z ∧ 0 < Complex.im z};
 let CminusZ := {z : Complex // z ∉ Set.range (fun k : Int => (k : Complex))};
 (∀ (D : CoxeterMatrix (Fin 2)),
   (∀ s t : Fin 2, s ≠ t → D s t = 0) →
   (∃ h : Homeomorph (X (Fin 2) D ∅) (Q × CminusZ),
     ∀ x,
       let fr := x.val.val.1.val;
       let fi := x.val.val.2.val;
       let ar : Real := fr (ArtinNormalisers.Theorem18.simpleRoot (0 : Fin 2)) +
         fr (ArtinNormalisers.Theorem18.simpleRoot (1 : Fin 2));
       let ai : Real := fi (ArtinNormalisers.Theorem18.simpleRoot (0 : Fin 2)) +
         fi (ArtinNormalisers.Theorem18.simpleRoot (1 : Fin 2));
       let z := (ar : Complex) + Complex.I * (ai : Complex);
       let w := (fr (ArtinNormalisers.Theorem18.simpleRoot (0 : Fin 2)) : Complex) +
         Complex.I * (fi (ArtinNormalisers.Theorem18.simpleRoot (0 : Fin 2)) : Complex);
       (h x).1.val = z ∧ (h x).2.val = w / z) ∧
   ∀ (M : CoxeterMatrix (Fin 2 × Fin 2)),
   (∀ (i : Fin 2) (s t : Fin 2), M (i,s) (i,t) = D s t) →
   (∀ (i j : Fin 2), i ≠ j → ∀ (s t : Fin 2), M (i,s) (j,t) = 2) →
   let J : Set (Fin 2 × Fin 2) := {(0,0)};
   Complete (Fin 2 × Fin 2) M J ∧
   (∃ (eA : ArtinNormalisers.Artin.normalizerQuotient M J ≃* ArtinNormalisers.Artin.Group D)
      (eF : ArtinNormalisers.Artin.Group D ≃* FreeGroup (Fin 2))
      (eW : G (Fin 2 × Fin 2) M J ≃* CoxeterMatrix.Group D)
      (eP : ArtinNormalisers.Artin.pureNormalizerImage M J ≃* ArtinNormalisers.Artin.pure D),
     (∀ s, eF (ArtinNormalisers.Artin.generator D s) = FreeGroup.of s) ∧
     (∀ p, eA (ArtinNormalisers.Artin.pureNormalizerInclusion M J p) = (eP p).val) ∧
     (∀ a, eW (ArtinNormalisers.Artin.normalizerQuotientMap M J a) =
       ArtinNormalisers.Artin.projection D (eA a))) ∧
   Nonempty (Homeomorph (X (Fin 2 × Fin 2) M J) (Q × Q × CminusZ)) ∧
   Smooth (X (Fin 2 × Fin 2) M J) ∧ Smooth (Y (Fin 2 × Fin 2) M J)))
```

Immediate internal dependencies: NormalizerQuotients, RelativeProductConeComplement, AlgebraicNormalizerExactSequence, SphericalNormalizerModels, ClassicalArtinCoverComparison, ClassicalAffineAsphericity, ReducedWordNormalForms, CoveringAndProductHomotopyInterfaces, SmoothTriangulationCwType.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/PartialProductFamilyNormalizerSolution.json), [proof](ResearchProofs/PartialProductFamilyNormalizerSolution.lean), [compilation evidence](evidence/PartialProductFamilyNormalizerSolution-compile.json).

## FiniteCWSingularHomologyEuler: Finite CW rational singular homology and Euler–Poincaré comparison

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let H_n(X) be the actual Mathlib rational singular-homology module ((AlgebraicTopology.singularHomologyFunctor (ModuleCat Rat) n).obj (ModuleCat.of Rat Rat)).obj X. If a TopCat.{0} space X is homotopy equivalent to a finite CW complex, every H_n(X) is a finite Rat-module and there is N with IsZero H_n(X) for all n>N. For every TopCat.{0} space X with a specified CWComplex structure c on Set.univ and CWComplex.Finite for that structure, the integer finsum over n of (-1)^n times Module.finrank Rat H_n(X) equals the integer finsum over n of (-1)^n times Nat.card (RelCWComplex.cell Set.univ n). The cells on the right must belong to the specified c. No finiteness conclusion is inferred from local finiteness or from retraction alone. This is the substantive cellular-to-singular comparison and Euler–Poincaré input, not a separate item for any of the report’s argument steps.

[Research insight 02, Immediate dependencies homology-functoriality-and-finiteness and euler-characteristic; used in numbered steps 3, 5 and 6. Classical source cited there: Hatcher, Algebraic Topology, §2.2 p.140 and Theorem 2.44 pp.146–147.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteCWSingularHomologyEuler has item.article = null, so no original article statement exists. The user explicitly directs the Alphabeta endpoint for new results without an article statement. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependencies homology-functoriality-and-finiteness and euler-characteristic (Hatcher, Algebraic Topology, §2.2 p.140 and Theorem 2.44 pp.146–147). Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. Its finding pdf-unrestricted-finite-cw concerns original Remark 3.27, PDF p.13: local finiteness does not imply finite CW type. The exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” It does not report this classical comparison endpoint defective. The translation requires an actual finite CW homotopy model for rational singular-homology finiteness and boundedness. Both alternating sums are integer finsums over all natural degrees and use ordinary, unreduced homology. The locally installed CW structure is the explicitly quantified c, so its own cells supply the right-hand count. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteCWSingularHomologyEuler : let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat);
(∀ X : TopCat.{0},
  (∃ K : TopCat.{0}, ∃ c : Topology.CWComplex (Set.univ : Set K),
    letI : Topology.CWComplex (Set.univ : Set K) := c;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv X K)) →
  (∀ n : Nat, Module.Finite Rat ((H n).obj X)) ∧
    ∃ N : Nat, ∀ n : Nat, N < n →
      CategoryTheory.Limits.IsZero ((H n).obj X)) ∧
(∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
    finsum (fun n : Nat =>
      (-1 : Int) ^ n * Int.ofNat (Module.finrank Rat ((H n).obj X))) =
    finsum (fun n : Nat =>
      (-1 : Int) ^ n * Int.ofNat
        (Nat.card (Topology.RelCWComplex.cell (Set.univ : Set X) n))))
```

Immediate internal dependencies: FiniteCWCellularSingularComparison.

Existing repository dependencies: none.

Immediate external dependencies: fhei-external-0015, fhei-external-0286, fhei-external-0287, fhei-external-0288, fhei-external-0289, FHCW-HomotopyInvariance, AEP-HomologyIso, AEP-RankNullity, AEP-QuotientRank, FHCW-homotopy-invariance (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteCWSingularHomologyEuler.json), [proof](ResearchProofs/FiniteCWSingularHomologyEuler.lean), [compilation evidence](evidence/FiniteCWSingularHomologyEuler-compile.json).

## SingularOpenCoverMayerVietoris: Signed rational singular Mayer–Vietoris exact sequence for an open cover

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For X : TopCat.{0}, open subsets A,B with A ∪ B = Set.univ, put I=A∩B with its subspace topology, and let i:I→A, j:I→B, a:A→X, b:B→X be the actual continuous inclusions. With rational singular homology H_n as above, define alpha_n:H_n(I)→ₗ[Rat](H_n(A)×H_n(B)) by (i_*,-j_*) and beta_n:(H_n(A)×H_n(B))→ₗ[Rat]H_n(X) by a_*+b_*. There are Rat-linear delta_n:H_(n+1)(X)→H_n(I), for n:Nat, such that beta_0 is surjective, range alpha_n = ker beta_n, range beta_(n+1) = ker delta_n, and range delta_n = ker alpha_n for every n. This is ordinary unreduced homology; it includes empty intersections and disconnected spaces. No CW hypothesis is imposed.

[Research insight 02, Immediate dependency mayer-vietoris, used in numbered step 4. Classical source cited there: Hatcher, Algebraic Topology, §2.2, pp.149–150.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. SingularOpenCoverMayerVietoris has item.article = null: no original article statement exists for this endpoint. The user explicitly directs the Alphabeta report as the source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependency mayer-vietoris (Hatcher, Algebraic Topology, §2.2, pp.149–150). Checked all ten findings in the available local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none concerns the statement of this endpoint, so no correction is invoked. This is ordinary unreduced rational singular homology, with the actual subspace inclusions and signs (i_*,-j_*) and a_*+b_*. The open cover may have an empty intersection and disconnected spaces; no CW hypothesis is imposed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SingularOpenCoverMayerVietoris : let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj (ModuleCat.of Rat Rat);
∀ (X : TopCat.{0}) (A B : Set X),
  IsOpen A → IsOpen B → A ∪ B = Set.univ →
  let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B};
  let TA : TopCat.{0} := TopCat.of A;
  let TB : TopCat.{0} := TopCat.of B;
  let i : TopCat.Hom I TA := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left);
  let j : TopCat.Hom I TB := TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right);
  let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩;
  let alpha := fun n : Nat =>
    LinearMap.prod (ModuleCat.Hom.hom ((H n).map i)) (-(ModuleCat.Hom.hom ((H n).map j)));
  let beta := fun n : Nat =>
    LinearMap.coprod (ModuleCat.Hom.hom ((H n).map a)) (ModuleCat.Hom.hom ((H n).map b));
  ∃ delta : (n : Nat) → ((H (n + 1)).obj X) →ₗ[Rat] ((H n).obj I),
    Function.Surjective (beta 0) ∧
    ∀ n : Nat,
      LinearMap.range (alpha n) = LinearMap.ker (beta n) ∧
      LinearMap.range (beta (n + 1)) = LinearMap.ker (delta n) ∧
      LinearMap.range (delta n) = LinearMap.ker (alpha n)
```

Immediate internal dependencies: SingularOpenCoverCokernelDescent.

Existing repository dependencies: none.

Immediate external dependencies: fhei-external-0015, fhei-external-0182, mv-singular-chains-preserve-monos, mv-abelian-homology-sequence, mv-homology-zero-epimorphism (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SingularOpenCoverMayerVietoris.json), [proof](ResearchProofs/SingularOpenCoverMayerVietoris.lean), [compilation evidence](evidence/SingularOpenCoverMayerVietoris-compile.json).

## FiniteKOneRationalHomologyComparison: Rational homology independence of a finite CW classifying model

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let G : Type be a group and X,Y : TopCat.{0} each admit an actual finite CW homotopy model. Assume X and Y are path connected; there are basepoints x:X and y:Y with FundamentalGroup X x ≃* G and FundamentalGroup Y y ≃* G; and HomotopyGroup.Pi n X x and HomotopyGroup.Pi n Y y are subsingletons for every Nat n≥2. Then for every n:Nat there is a Rat-linear equivalence H_n(X;Rat) ≃ₗ[Rat] H_n(Y;Rat), for the actual Mathlib singular-homology functor. This supplies model independence; no abstract homology theory or unidentified classifying-space object replaces the stated modules.

[Research insight 02, Immediate dependency euler-characteristic, group-homology convention; used in numbered steps 5–7. Classical source cited there: Hatcher, Algebraic Topology, Homology of Groups, p.148.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected item FiniteKOneRationalHomologyComparison has item.article = null, so the portal endpoint is selected: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependency euler-characteristic, group-homology convention (used in numbered steps 5–7; classical attribution there: Hatcher, Algebraic Topology, Homology of Groups, p.148). The user explicitly directs treating the report as the original statement for results absent from the article. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings identifies this comparison statement as defective. The related finding pdf-unrestricted-finite-cw concerns Remark 3.27, PDF p.13, and its exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” Here a finite CW homotopy model is an explicit hypothesis on each space, witnessed by an actual CW complex K, finiteness of its CW structure, and a homotopy equivalence. No finiteness is inferred from asphericity or local finiteness. Both path-connectedness assumptions, the existential basepoints, the stated fundamental-group isomorphisms to the same group G, and vanishing of every homotopy group in degree at least two are retained. The conclusion concerns precisely Mathlib's ordinary singular homology with rational coefficients, not an abstract homology theory. This is only the selected theorem endpoint; no proof steps or additional conclusions are translated. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteKOneRationalHomologyComparison : let finiteModel : TopCat.{0} → Prop := fun Z =>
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
```

Immediate internal dependencies: CWAsphericalHomotopyUniqueness.

Existing repository dependencies: none.

Immediate external dependencies: fhei-external-0015, fhei-external-0108, fhei-external-0109, fhei-external-0110, fhei-external-0111, fhei-external-0118, kone-singular-homotopy-invariance, kone-homotopy-connectedness, kone-homotopy-group-transport (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteKOneRationalHomologyComparison.json), [proof](ResearchProofs/FiniteKOneRationalHomologyComparison.lean), [compilation evidence](evidence/FiniteKOneRationalHomologyComparison-compile.json).

## SingularComplexCupAlgebra: Ordinary complex singular cup-algebra construction and homeomorphism pullback

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Use the accepted ComplexOrlikSolomonComparison cochain convention: Delta_n is the real standard simplex with vertices Fin(n+1); C^n(X) is all Complex-valued functions on continuous singular n-simplices; d is the alternating face pullback; Z^n=ker d; boundaries are zero in degree zero and comap of range(d) along the inclusion Z^n into C^n in positive degree. The product is the front/back Alexander-Whitney formula, with exactly the vertex order in the accepted endpoint. For every topological space X with underlying Type, there exists a singular cup-algebra model in the following precise sense. A singular cup-algebra model means a Complex-algebra B with linear maps cl_n:Z^n(X)->B whose kernels are exactly those boundaries, whose ranges form an internal direct sum, with the constant-one zero-cocycle representing 1, with every cup of cocycles represented by its prescribed cochain and mapped to the product, and with a GradedAlgebra structure on the ranges. It is ordinary singular cohomology with these explicit quotient maps, not a freely chosen cohomology theory. For every self-homeomorphism h:X≃ₜX, there is a Complex-algebra automorphism T_h of this same B such that for each n and c:Z^n(X), there exists c':Z^n(X) satisfying c'(sigma)=c(h composed with sigma) for every singular n-simplex and T_h(cl_n(c))=cl_n(c'). The automorphism preserves each range(cl_n). The model and all these automorphisms exist together; choosing an unrelated model for each h does not suffice.

[Proof-phase standalone prerequisite for Research insight 01, Numbered argument 1 (front/back cup convention) and 2, D-cohomology-basics; not a separate claimed new portal result.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. SingularComplexCupAlgebra has item.article = null, so no original article statement exists for this selected prerequisite. The user explicitly directs portal endpoints for items not stated in the article ("Treat the report as the original statement for new results"). Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered arguments 1 (front/back cup convention) and 2, D-cohomology-basics, as specified in item.portal. Checked all ten findings in the available local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this ordinary singular cup-algebra construction or its homeomorphism pullback statement; no defect correction is invoked. The real standard simplex, ordered front/back Alexander–Whitney formula, cocycle and boundary conventions are exactly those of the accepted ComplexOrlikSolomonComparison endpoint. A single model is chosen before quantifying over every self-homeomorphism, and its automorphisms use direct pullback c(h composed with sigma) and preserve every degree range. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SingularComplexCupAlgebra : (X : Type) → [TopologicalSpace X] →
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
      Submodule.map T.toLinearMap (LinearMap.range (cl n)) = LinearMap.range (cl n))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: CSCA-MathlibInternalDirectSum, CSCA-MathlibDFinsuppDecomposition, CSCA1-AlternatingFaceCancellation, CSCA1-StdSimplexFunctoriality, CSCA1-BilinearQuotient, CSCA-Assembly-DirectSumModule, CSCA-Assembly-DFinsuppIndependence, CSCA-Assembly-DirectSumRing, CSCA-Assembly-DirectSumAlgebra, CSCA-Assembly-InternalDecomposition, CSCA-MathlibPullbackDirectSumEquivalence, CSCA-MathlibFiniteSumInduction, CSCA-MathlibCocycleQuotientRange, CSCA-MathlibQuotientPullback, CSCA-MathlibPullbackAlgebraEquivalence (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SingularComplexCupAlgebra.json), [proof](ResearchProofs/SingularComplexCupAlgebra.lean), [compilation evidence](evidence/SingularComplexCupAlgebra-compile.json).

## NormalizedLogarithmicSingularCocycles: Canonical logarithm-increment singular cocycles and their naturality

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Use the accepted ComplexOrlikSolomonComparison cochain convention: Delta_n is the real standard simplex with vertices Fin(n+1); C^n(X) is all Complex-valued functions on continuous singular n-simplices; d is the alternating face pullback; Z^n=ker d; boundaries are zero in degree zero and comap of range(d) along the inclusion Z^n into C^n in positive degree. The product is the front/back Alexander-Whitney formula, with exactly the vertex order in the accepted endpoint. For any topological space X and continuous map f:X->C with f(x) nonzero for every x, there exists a unique degree-one cocycle omega_f such that every singular one-simplex sigma admits a continuous logarithm lift L of f composed with sigma, and for EVERY such lift omega_f(sigma)=(L(v_1)-L(v_0))/(2*pi*i). For every continuous map k:Y->X, omega_(f composed with k)(sigma)=omega_f(k composed with sigma). For every nonzero complex scalar a, omega_(a*f)=omega_f. In particular these assertions apply to each alpha_H restricted to M under the finite-arrangement hypotheses of ComplexOrlikSolomonComparison. The cocycle equation is the actual alternating three-face equation on each continuous real two-simplex; no differentiability of a singular simplex is assumed.

[Proof-phase standalone prerequisite for Research insight 01, Numbered argument 2, normalized logarithmic classes and invariance under nonzero rescaling; D-os-comparison.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. NormalizedLogarithmicSingularCocycles has item.article = null, so no original article endpoint exists. The user explicitly directs “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. The selected source is https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered argument 2, normalized logarithmic classes and invariance under nonzero rescaling; D-os-comparison, as specified by the proof-phase standalone prerequisite endpoint. Checked all ten findings in the local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this endpoint; no report correction is invoked. The real standard simplices, alternating face differential, kernels, degree-zero and positive-degree boundaries, and ordered front/back Alexander–Whitney product reproduce the accepted ComplexOrlikSolomonComparison convention. The unique cocycle admits a logarithm on every continuous singular edge and has the stated normalized increment for every lift. Naturality and rescaling compare all cocycles with that characterization, which exist uniquely by the first assertion. The finite complex hyperplane arrangement specialization includes all accepted hypotheses. No smoothness of singular simplices is assumed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem NormalizedLogarithmicSingularCocycles : let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun (X : Type) [TopologicalSpace X] (n : Nat) => ContinuousMap (Δ n) X;
let C := fun (X : Type) [TopologicalSpace X] (n : Nat) => simplex X n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (X : Type) → [TopologicalSpace X] → (n : Nat) → C X n →ₗ[Complex] C X (n + 1) := fun X _ n =>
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
let Z := fun (X : Type) [TopologicalSpace X] (n : Nat) => LinearMap.ker (d X n);
let boundaries : (X : Type) → [TopologicalSpace X] → (n : Nat) → Submodule Complex (Z X n) := fun X _ n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z X (k + 1)).subtype (LinearMap.range (d X k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (X : Type) [TopologicalSpace X] (p q : Nat) (c : C X p) (b : C X q) (σ : simplex X (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
let increments := fun (X : Type) [TopologicalSpace X]
  (f : ContinuousMap X Complex) (ω : Z X 1) =>
  ∀ σ : simplex X 1,
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = f (σ t)) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = f (σ t)) →
      ω.val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I);
let endpoint := fun (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex) =>
  (∃! ω : Z X 1, increments X f ω) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (k : ContinuousMap Y X)
     (ω : Z X 1) (η : Z Y 1),
    increments X f ω → increments Y (ContinuousMap.comp f k) η →
    ∀ σ : simplex Y 1, η.val σ = ω.val (ContinuousMap.comp k σ)) ∧
  (∀ (a : Complex), a ≠ 0 →
    let af : ContinuousMap X Complex :=
      ⟨fun x => a * f x, Continuous.mul continuous_const f.continuous⟩;
    ∀ (ω η : Z X 1), increments X f ω → increments X af η → η = ω);
(∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex),
  (∀ x : X, f x ≠ 0) → endpoint X f) ∧
(∀ (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
   [FiniteDimensional Complex V]
   (A : Set (Submodule Complex V)) [Finite A],
   (∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
   ∀ (α : A → V →L[Complex] Complex),
   (∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
   let M := {z : V // ∀ H : A, z ∉ H.val};
   ∀ H : A,
     let fH : ContinuousMap M Complex :=
       ⟨fun z => α H z.val,
        Continuous.comp (α H).continuous continuous_subtype_val⟩;
     endpoint M fH)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibComplexExponentialCover, MathlibSimplyConnectedCoverLift, MathlibConnectedCoverFiber, MathlibConvexContractibility, MathlibConvexLocalPathConnectivity, MathlibSimplexWeights, MathlibSimplexWeightsEmbedding, MathlibContractibleSimplyConnected, MathlibRealStdSimplexPathConnected, MathlibStdSimplexVertexMap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/NormalizedLogarithmicSingularCocycles.json), [proof](ResearchProofs/NormalizedLogarithmicSingularCocycles.lean), [compilation evidence](evidence/NormalizedLogarithmicSingularCocycles-compile.json).

## BrieskornSingularGenerationRelations: Degreewise logarithmic generation and dependent exterior-boundary relations

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be a finite-dimensional complex normed vector space, A a finite SET of complex linear submodules H with finrank_C(V/H)=1, and alpha_H:V->L[C]C with kernel H. Let M={z:V | for every H in A, z is not in H}. Empty A and zero-dimensional V are allowed whenever these hypotheses hold. No real-defined, essential, nonempty-arrangement, or finite-Coxeter hypothesis is added. Use the accepted ComplexOrlikSolomonComparison cochain convention: Delta_n is the real standard simplex with vertices Fin(n+1); C^n(X) is all Complex-valued functions on continuous singular n-simplices; d is the alternating face pullback; Z^n=ker d; boundaries are zero in degree zero and comap of range(d) along the inclusion Z^n into C^n in positive degree. The product is the front/back Alexander-Whitney formula, with exactly the vertex order in the accepted endpoint. A singular cup-algebra model means a Complex-algebra B with linear maps cl_n:Z^n(X)->B whose kernels are exactly those boundaries, whose ranges form an internal direct sum, with the constant-one zero-cocycle representing 1, with every cup of cocycles represented by its prescribed cochain and mapped to the product, and with a GradedAlgebra structure on the ranges. It is ordinary singular cohomology with these explicit quotient maps, not a freely chosen cohomology theory. For EVERY singular cup-algebra model of M and the cocycles from NormalizedLogarithmicSingularCocycles, put lambda_H=cl_1(omega_H), F=A->0 C, E=ExteriorAlgebra C F and e_H=iota(single H 1). Then there exists a surjective Complex-algebra homomorphism q:E->B with q(e_H)=lambda_H. For every n, map(q.toLinearMap)(exteriorPower C n F)=range(cl_n). For EVERY finite list hs of members of A, including repetitions, if finrank_C(V/(intersection over positions i of hs[i]))<length(hs), then q(sum over i of (-1)^i times the ordered product of the e-generators in hs.eraseIdx(i))=0. The empty intersection is top. Thus these are exactly the all-list relations and degree images needed by the accepted endpoint. This endpoint does not assert that these are all relations.

[Proof-phase standalone prerequisite for Research insight 01, Numbered argument 2, D-os-comparison; classical logarithmic generation and relation-vanishing part of Orlik-Solomon section 5, Theorem 5.2, printed p.185.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. BrieskornSingularGenerationRelations has item.article = null, so no original article statement exists for this selected prerequisite. The user explicitly directs the Alphabeta endpoint for results absent from the article. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered argument 2, D-os-comparison; the selected standalone prerequisite is the classical logarithmic generation and relation-vanishing endpoint attributed there to Orlik–Solomon, section 5, Theorem 5.2, printed p.185. Checked all ten findings in the available complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this statement, so no defect correction is invoked. The type retains the accepted ComplexOrlikSolomonComparison cochain convention and the normalized logarithmic lift characterization from NormalizedLogarithmicSingularCocycles. It quantifies universally over every singular cup-algebra model and every family of cocycles satisfying that characterization. The complex hyperplane arrangement is a finite set; empty arrangements and zero-dimensional ambient spaces are allowed. The intersection is indexed by every position of the list, including repeated entries, with the empty infimum equal to top; eraseIdx preserves the order of all remaining generators. The conclusion gives a surjective algebra map, the exact image of every exterior degree, and vanishing for every dependent-list exterior boundary. It does not assert that these boundaries generate the whole kernel. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem BrieskornSingularGenerationRelations : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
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
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (ContinuousMap.comp σ (face n i)) + b (ContinuousMap.comp σ (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (ContinuousMap.comp σ (face n i))))) = a * _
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
let F := A →₀ Complex;
let E := ExteriorAlgebra Complex F;
let e : A → E := fun H => ExteriorAlgebra.ι Complex (Finsupp.single H (1 : Complex));
let boundary : List A → E := fun hs =>
  Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
    ((-1 : Complex) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)));
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
  (∀ (H : A) (σ : simplex 1),
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
      (ω H).val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)) →
  let lambda : A → B := fun H => cl 1 (ω H);
  ∃ q : E →ₐ[Complex] B,
    Function.Surjective q ∧
    (∀ H : A, q (e H) = lambda H) ∧
    (∀ n : Nat,
      Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower Complex n F) =
        LinearMap.range (cl n)) ∧
    ∀ hs : List A, dependent hs → q (boundary hs) = 0
```

Immediate internal dependencies: SingularComplexCupAlgebra, NormalizedLogarithmicSingularCocycles, LogarithmicSingularDegreeSpanning, LogarithmicSingularDependentRelations.

Existing repository dependencies: none.

Immediate external dependencies: MathlibExteriorUniversalLift, MathlibGradedSubmoduleAssembly (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/BrieskornSingularGenerationRelations.json), [proof](ResearchProofs/BrieskornSingularGenerationRelations.lean), [compilation evidence](evidence/BrieskornSingularGenerationRelations-compile.json).

## ArrangementNBCSingularIndependence: No-broken-circuit spanning and singular logarithmic independence

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be a finite-dimensional complex normed vector space, A a finite SET of complex linear submodules H with finrank_C(V/H)=1, and alpha_H:V->L[C]C with kernel H. Let M={z:V | for every H in A, z is not in H}. Empty A and zero-dimensional V are allowed whenever these hypotheses hold. No real-defined, essential, nonempty-arrangement, or finite-Coxeter hypothesis is added. Choose any total order on the finite set A. A circuit is a minimally dependent finite subset of A, where dependence is codimension of its intersection smaller than its cardinality. A broken circuit is a circuit with its least member removed. NBC_n consists of increasing lists of n distinct hyperplanes whose underlying subset contains no broken circuit. Set F=A->0 C and E=ExteriorAlgebra C F, and let I be the two-sided ideal generated by the alternating boundaries of ALL dependent lists, using exactly ComplexOrlikSolomonComparison. Let pi:E->RingQuot(x-y in I) be the canonical Complex-algebra quotient. Then for every n the elements pi(product of e_H along b), b in NBC_n, span map(pi.toLinearMap)(exteriorPower C n F). Furthermore, for every singular cup-algebra model B of M and the normalized logarithmic cocycles, the family (product along b of cl_1(omega_H)) indexed by b in NBC_n is Complex-linearly independent in B. For n=0 the empty product is 1; the statement includes that case and the empty arrangement. Independence is in actual singular cohomology, not in an abstract theory supplied as an extra assumption. A proof may use explicitly constructed iterated meridian/residue pairings but must prove the relevant singular cycles, evaluations and pairing nondegeneracy rather than postulate them. This does not itself assert logarithmic generation or the full comparison isomorphism.

[Proof-phase standalone prerequisite for Research insight 01, Numbered argument 2, D-os-definition and D-os-comparison; NBC/residue route to the injectivity part of the classical comparison. The report imports this comparison; it does not present these as separately numbered new results.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. ArrangementNBCSingularIndependence has item.article = null, so no original article statement exists for this selected standalone prerequisite. The user explicitly directs portal endpoints for items absent from the article: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered argument 2, D-os-definition and D-os-comparison; the exact selected endpoint is item.portal.statement. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this NBC spanning and singular logarithmic independence endpoint; no correction is invoked. The arbitrary linear order defines increasing lists and circuit minima; circuits use intersection codimension and all proper subsets. The exterior ideal, real singular simplices, alternating differential, ordered front/back cup product and normalized logarithm increments use exactly the ComplexOrlikSolomonComparison conventions, also used by SingularComplexCupAlgebra and NormalizedLogarithmicSingularCocycles. Every singular cup-algebra model is quantified through its exact cocycle kernels, internal grading, constant unit and actual Alexander–Whitney products, so independence is in ordinary complex singular cohomology. Both conclusions include every natural degree, the empty product and the empty arrangement, with no essentiality, real-definedness or Coxeter restriction. No residue-pairing hypothesis, logarithmic generation or full comparison isomorphism is assumed or asserted. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ArrangementNBCSingularIndependence : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] → [LinearOrder A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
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
let F := A →₀ Complex;
let E := ExteriorAlgebra Complex F;
let e : A → E := fun H => ExteriorAlgebra.ι Complex (Finsupp.single H (1 : Complex));
let boundary : List A → E := fun hs =>
  Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
    ((-1 : Complex) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)));
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
let I : TwoSidedIdeal E := TwoSidedIdeal.span
  {x : E | ∃ hs : List A, dependent hs ∧ boundary hs = x};
let rel : E → E → Prop := fun x y => x - y ∈ I;
let OS := RingQuot rel;
let π : E →ₐ[Complex] OS := RingQuot.mkAlgHom Complex rel;
let OSdegree : Nat → Submodule Complex OS := fun n =>
  Submodule.map π.toLinearMap (ExteriorAlgebra.exteriorPower Complex n F);
let dependentSet : Finset A → Prop := fun c =>
  Module.finrank Complex
    (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < Finset.card c;
let circuit : Finset A → Prop := fun c =>
  dependentSet c ∧ ∀ t : Finset A, t ⊂ c → ¬ dependentSet t;
let NBC : Nat → Type := fun n =>
  {hs : List A // List.length hs = n ∧
    List.Pairwise (fun H K : A => H < K) hs ∧
    ∀ (c : Finset A) (hc : Finset.Nonempty c), circuit c →
      ¬ (Finset.erase c (Finset.min' c hc) ⊆ List.toFinset hs)};
(∀ n : Nat,
  Submodule.span Complex
    (Set.range (fun b : NBC n => π (List.prod (List.map e b.val)))) = OSdegree n) ∧
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
    (∀ (H : A) (σ : simplex 1),
      (∃ L : ContinuousMap (Δ 1) Complex,
        ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
      ∀ L : ContinuousMap (Δ 1) Complex,
        (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
        (ω H).val σ =
          (L (Convexity.StdSimplex.single (1 : Fin 2)) -
           L (Convexity.StdSimplex.single (0 : Fin 2))) /
          (2 * (Real.pi : Complex) * Complex.I)) →
    ∀ n : Nat,
      LinearIndependent Complex
        (fun b : NBC n => List.prod
          (List.map (fun H : A => cl 1 (ω H)) b.val))
```

Immediate internal dependencies: SingularComplexCupAlgebra, NormalizedLogarithmicSingularCocycles.

Existing repository dependencies: none.

Immediate external dependencies: MathlibOrderedFixedDegreeSpan, TopazExteriorWordDegreeMembership, MathlibFiniteSubspaceAvoidance, MathlibClosureCircuitWitness, MathlibIndependenceByCircuits, MathlibUpperTriangularDeterminant, MathlibDoubleAnnihilator, MathlibDimensionCriterionForIndependence, MathlibFiniteIndependenceMatroidConstructor, MathlibSingularPermutationDeterminant, MathlibExteriorGeneratorAnticommutation, MathlibFiniteSignedInvolutionCancellation, MathlibCyclicPermutationSign, MathlibContinuousPrincipalLogarithm, MathlibSmallFactorSlitPlane, MathlibUnitComplexPhaseNorm, MathlibSimplexMapWeights, MathlibKernelIntersectionSpanDuality, MathlibExteriorDegreeMembership (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ArrangementNBCSingularIndependence.json), [proof](ResearchProofs/ArrangementNBCSingularIndependence.lean), [compilation evidence](evidence/ArrangementNBCSingularIndependence-compile.json).

## FiniteArrangementEquivariantSalvettiComparison: Finite-arrangement equivariant Salvetti order-complex and orbit comparison

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let E be a finite-dimensional real normed vector space and let A be a finite set of distinct proper linear hyperplanes in E. Let G be a finite group with a real linear action on E preserving A. Assume the induced diagonal action on M = {(x,y) : E × E | for every H in A, x is not in H or y is not in H}, with its subspace topology, is free. Choose a nonzero defining real linear form l_H with kernel H for each H in A. Write sign(t) = -1, 0, or 1 according as t < 0, t = 0, or t > 0. A facet is a nonempty simultaneous sign fiber of the l_H, a chamber is a facet on which every l_H is nonzero, and an incident pair is (F,C) with F a facet, C a chamber and F contained in the closure of C. Put L(F,C) = {x : E | for every H in A for which l_H vanishes on all of F, sign(l_H(x)) = sign(l_H(y)) for every y in C}. Order incident pairs by (F,C) <= (F',C') iff F is contained in the closure of F' and L(F,C) is contained in L(F',C'). Let P denote this incident-pair poset. Let K be the actual set of functions a : P -> R with finite support, a(p) >= 0 for every p, sum a = 1, and pairwise comparable nonzero support. Give K the weak topology on its Euclidean closed chain simplices: U is open iff for every finite chain sigma, the set of nonnegative functions supported on sigma with sum 1 whose image in K lies in U is open in that closed simplex. Then K has a finite Topology.CWComplex structure and a continuous G-action transporting both entries of each incident pair and permuting the barycentric coordinates: if q = (gF,gC) and p = (F,C), then (g • a)(q) = a(p). There exists an ordinary homotopy equivalence f : K -> M with f(g • k) = g • f(k). For the orbit spaces with their quotient topologies, K/G has a finite Topology.CWComplex structure and there exists an ordinary homotopy equivalence fbar : K/G -> M/G satisfying fbar([k]) = [f(k)] for every k. Include the empty arrangement and zero-dimensional E. This is a general finite-arrangement theorem, with no Coxeter, Artin-group or K(pi,1) hypothesis or conclusion.

[Finite equivariant Salvetti and orbit homotopy models, Statement, External input, and proof steps 1.1–8.1; explicit barycentric model from The Salvetti order complex and its finite CW case, Statement and proof steps 1.1–7.1](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison)

### Lean translation

Translation source: portal. FiniteArrangementEquivariantSalvettiComparison has item.article = null, so no original article endpoint is supplied. The user explicitly directs the Alphabeta endpoint in that case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison, Statement and Facts & Assumptions F1–F5, together with the explicit incident-pair barycentric convention in the selected item.portal.statement. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings marks this general finite-arrangement endpoint defective. Finding pdf-unrestricted-finite-cw concerns original article Remark 3.27, PDF p.13, and states the exact correction: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” This endpoint explicitly assumes a finite arrangement, consistently with that correction; it is not a translation of the unrestricted article assertion. A is a finite set of distinct submodules; each is a proper linear hyperplane because its specified defining real linear form is nonzero and has that kernel. The group action is real linear by IsLinearMap, preserves the arrangement setwise, and its diagonal action is free on the actual subspace M. Facets are nonempty simultaneous sign fibers; chambers, incident pairs, localized chambers and the order are specified literally. K is the actual space of nonnegative finite-support functions summing to one with comparable nonzero support. Its displayed open-set equivalence uses the inherited Euclidean topology on every finite closed chain simplex and specifies the weak topology. The existential actions on M and P are fixed by their coordinate and image formulas; the action on K transports both incident-pair entries and permutes barycentric coordinates. G has its discrete topology, and ContinuousSMul supplies continuity. Quotient types carry the canonical quotient topologies. Both CW structures are on the actual spaces K and K/G and are finite. Both equivalences are ordinary homotopy equivalences; f is equivariant and the displayed square identifies fbar as its induced orbit map, without requiring an equivariant homotopy inverse. Empty arrangements and zero-dimensional E are included. There is no Coxeter, Artin-group or K(pi,1) assumption or conclusion. The type expression elaborated successfully using exactly input.imports; no theorem proof or individual proof-step translation is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteArrangementEquivariantSalvettiComparison : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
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
let K : Type := {a : P → Real //
  (Function.support a).Finite ∧ (∀ p : P, 0 ≤ a p) ∧ finsum a = 1 ∧
  ∀ p q : P, a p ≠ 0 → a q ≠ 0 → order p q ∨ order q p};
let simplex : Finset P → Type := fun σ =>
  {a : P → Real // (∀ p : P, p ∉ σ → a p = 0) ∧
    (∀ p : P, 0 ≤ a p) ∧ finsum a = 1};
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
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔
        ∀ σ : Finset P, chain σ →
          IsOpen {a : simplex σ | ∃ k : K, k.val = a.val ∧ k ∈ U}) ∧
      ∃ actionK : MulAction G K,
        letI : MulAction G K := actionK;
        (∀ (g : G) (a : K) (p : P), (g • a).val (g • p) = a.val p) ∧
        ContinuousSMul G K ∧
        ∃ cK : Topology.CWComplex (Set.univ : Set K),
          letI : Topology.CWComplex (Set.univ : Set K) := cK;
          Topology.CWComplex.Finite (Set.univ : Set K) ∧
          ∃ f : ContinuousMap.HomotopyEquiv K M,
            (∀ (g : G) (k : K), f (g • k) = g • f k) ∧
            let QK := Quotient (MulAction.orbitRel G K);
            let QM := Quotient (MulAction.orbitRel G M);
            ∃ cQK : Topology.CWComplex (Set.univ : Set QK),
              letI : Topology.CWComplex (Set.univ : Set QK) := cQK;
              Topology.CWComplex.Finite (Set.univ : Set QK) ∧
              ∃ fbar : ContinuousMap.HomotopyEquiv QK QM,
                ∀ k : K,
                  fbar (Quotient.mk (MulAction.orbitRel G K) k) =
                    Quotient.mk (MulAction.orbitRel G M) (f k)
```

Immediate internal dependencies: FiniteArrangementInvariantChainGoodCover, FinitePosetWeakOrderComplexCW, EquivariantFiniteChainGoodCoverComparison, FreeFinitePosetRealizationOrbitCW.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMetricParacompactComparison, MathlibFiniteDimensionalActionContinuity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteArrangementEquivariantSalvettiComparison.json), [proof](ResearchProofs/FiniteArrangementEquivariantSalvettiComparison.lean), [compilation evidence](evidence/FiniteArrangementEquivariantSalvettiComparison-compile.json).

## PositiveDefiniteCoxeterParabolicFinite: Positive definite standard Coxeter parabolics are finite

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite, let M be a Coxeter matrix on S, and let T be any subset of S. On the real simple-root space V = ⊕_{s∈S} R e_s let B be the canonical Coxeter form with diagonal 1 and off-diagonal entries −cos(π/M(s,t)), with M(s,t)=0 denoting infinity and giving entry −1. Assume that B(v,v)>0 for every nonzero v in V whose coordinates outside T are zero. Then the actual standard parabolic W_T = ⟨s : s∈T⟩ in the presentation-defined Coxeter group W(M) is finite. Include T=∅ and T=S; no connectedness, global positive semidefiniteness, singularity, crystallographic condition, or finiteness of W(M) is assumed. This is the positive-definite-to-finite direction of the classical finite-type criterion, applied to the restricted Coxeter matrix, together with the identification of its presented group image with W_T.

[Finiteness criterion, Statement (1), positive-definite-to-finite direction, Proof 1.1–4.1; parabolic application exactly as in Positive radical and spherical proper affine parabolics, clause (2), F9–F10 and Proof step 4.1 at https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions](https://alphabetamath.cc/item/thm-cg-finite-type-positive-definite-criterion)

### Lean translation

Translation source: portal. PositiveDefiniteCoxeterParabolicFinite has item.article = null. The user explicitly directs the Alphabeta endpoint when no original article statement exists. Source: https://alphabetamath.cc/item/thm-cg-finite-type-positive-definite-criterion, Statement (1), positive-definite-to-finite direction; the selected parabolic application is specified by item.portal.statement and https://alphabetamath.cc/item/lem-cg-positive-radical-and-affine-gram-exclusions, Statement (2), Facts F9–F10. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this endpoint, so no defect correction is invoked. CoxeterMatrix.geometricForm is the canonical symmetric form on the real simple-root space Finsupp S Real, with diagonal 1 and entries −cos(π/M(s,t)); entry 0 denotes infinity and gives −1. The hypothesis requires positivity precisely on nonzero vectors whose coordinates outside T vanish. ArtinNormalisers.Artin.coxeterParabolic M T is the subgroup generated by the simple reflections indexed by T in the presentation-defined CoxeterMatrix.Group M. T is arbitrary, including the empty and full subsets; S may be empty. Finite S imposes finite rank only. No connectedness, global semidefiniteness, singularity, crystallographic condition or ambient-group finiteness is assumed. The type elaborated successfully with exactly input.imports under the prescribed Lean toolchain, using PositiveDefiniteCoxeterParabolicFinite as the declaration name; no theorem proof or individual proof step is translated. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem PositiveDefiniteCoxeterParabolicFinite : (S : Type) → [Finite S] → (M : CoxeterMatrix S) → (T : Set S) →
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
(∀ v : V, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) → 0 < B v v) →
Finite (ArtinNormalisers.Artin.coxeterParabolic M T)
```

Immediate internal dependencies: NormalizerQuotients.

Existing repository dependencies: none.

Immediate external dependencies: pdc-geometric, pdc-root-sign, pdc-dominant-functional, pdc-parabolic-word, pdc-actual-parabolic, pdc-cauchy-schwarz, pdc-finite-dimensional-compactness, pdc-compact-finite-cover (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/PositiveDefiniteCoxeterParabolicFinite.json), [proof](ResearchProofs/PositiveDefiniteCoxeterParabolicFinite.lean), [compilation evidence](evidence/PositiveDefiniteCoxeterParabolicFinite-compile.json).

## AsphericalSingularNerveComparison: Natural cochain comparison from an aspherical CW model to its group nerve

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Use precisely the simplex, alternating differential, cycles, boundaries and cohomology quotient definitions of ClassifyingSpaceRationalCohomology. There exists one family κ which, for every group G : Type, B : TopCat.{0}, b : B, h : TauCeti.IsAspherical B b, cw : Topology.CWComplex (Set.univ : Set B), and e : MulOpposite (FundamentalGroup B b) ≃* G, supplies an actual simplicial map singular B → CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G)). Precomposition with κ induces a bijective rational cohomology linear map in every degree. The same family is natural on cocycles up to an actual coboundary: for groups G,H, based continuous f : B → C, hf : f b = c, and a : G →* H satisfying eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) = a.comp eB.toMonoidHom, the difference between pulling a rational bar cocycle u back along κ_B followed by nerveMap(SingleObj.mapHom (MonoidHom.op a)) and along singular(f) followed by κ_C belongs to the specified rational boundaries of singular B. At degree zero this means the difference is zero; at degree n+1 it requires a genuine degree-n primitive. No strict naturality of arbitrary chosen paths is asserted. The comparison is additive here; cup compatibility is obtained locally from actual simplicial precomposition and the separately proved cochain cup descent.

[Research insight 01, Argument and next steps, numbered step 1; Immediate dependencies D-group-cohomology and D-cohomology-basics. Standalone missing topological/resolution comparison, not a separate endpoint for a numbered step.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. AsphericalSingularNerveComparison has item.article = null, so no original article statement is supplied for this selected endpoint. The user explicitly directs the portal in that case and states: 'Treat the report as the original statement for new results'. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Argument and next steps, numbered step 1, Immediate dependencies D-group-cohomology and D-cohomology-basics; the precise endpoint is item.portal.statement. Checked all ten findings in the available complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None reports this comparison statement defective; no correction is invoked. The simplex, alternating differential, cycles, boundaries and cohomology quotient are exactly the ClassifyingSpaceRationalCohomology conventions. One family κ supplies actual simplicial maps. Each bijective rational linear cohomology map is specified on every cocycle class by actual precomposition with that κ. Naturality concerns the same family and requires the displayed difference of cocycle pullbacks to lie in the actual singular boundary submodule: bottom in degree zero, and the range of the degree-n differential in degree n+1. The fundamental-group opposites and the based-map compatibility are retained exactly. No strict naturality of chosen paths or additional cup-compatibility assertion is imposed. The type elaborated successfully with exactly input.imports and autoImplicit disabled; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AsphericalSingularNerveComparison : let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.mkQ (coboundaries K S n);
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let pull := fun {S T : SSet.{0}} (k : CategoryTheory.NatTrans S T)
  (n : Nat) (u : cochains Rat T n) =>
  fun s : simplices S n => u (k.app (Opposite.op (SimplexCategory.mk n)) s);
∃ κ : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
    TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
    (MulOpposite (FundamentalGroup B b) ≃* G) →
    CategoryTheory.NatTrans (singular B) (groupNerve G),
  (∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
      (h : TauCeti.IsAspherical B b)
      (cw : Topology.CWComplex (Set.univ : Set B))
      (e : MulOpposite (FundamentalGroup B b) ≃* G) (n : Nat),
    ∃ comparison : cohomology Rat (groupNerve G) n →ₗ[Rat]
        cohomology Rat (singular B) n,
      Function.Bijective comparison ∧
      ∀ u : cycles Rat (groupNerve G) n,
        ∃ v : cycles Rat (singular B) n,
          v.val = pull (κ G B b h cw e) n u.val ∧
          comparison (classOf Rat (groupNerve G) n u) =
            classOf Rat (singular B) n v) ∧
  (∀ (G H : Type) [Group G] [Group H]
      (B C : TopCat.{0}) (b : B) (c : C)
      (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
      (cwB : Topology.CWComplex (Set.univ : Set B))
      (cwC : Topology.CWComplex (Set.univ : Set C))
      (eB : MulOpposite (FundamentalGroup B b) ≃* G)
      (eC : MulOpposite (FundamentalGroup C c) ≃* H)
      (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
    eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom →
    ∀ (n : Nat) (u : cycles Rat (groupNerve H) n),
      (pull (κ G B b hB cwB eB) n
          (pull (CategoryTheory.nerveMap
            (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H)
              (MonoidHom.op a))) n u.val) -
        pull (TopCat.toSSet.map (TopCat.ofHom f)) n
          (pull (κ H C c hC cwC eC) n u.val)) ∈
        boundaries Rat (singular B) n)
```

Immediate internal dependencies: AsphericalSingularFundamentalNerveBoundaryLifting.

Existing repository dependencies: none.

Immediate external dependencies: ASNC-MathlibBoundaryLiftingClosure, ASNC-MathlibActualHomotopyChains, ASNC-MathlibChainEquivalenceComposition, ASNC-ExistingConnectedVertexGroup (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AsphericalSingularNerveComparison.json), [proof](ResearchProofs/AsphericalSingularNerveComparison.lean), [compilation evidence](evidence/AsphericalSingularNerveComparison-compile.json).

## FiniteCWSingularCohomologyPairing: Finite-CW singular cohomology via coefficient-compatible homology evaluation

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let H_n^Q(X) be the actual rational singular-homology ModuleCat object used in the already accepted FiniteCWSingularHomologyEuler endpoint. For any X : TopCat.{0} admitting the actual finite-CW homotopy-model witness in ClassifyingSpaceRationalCohomology, construct linear equivalences from its literal rational cochain cycles/comap-boundaries quotient in degree n to Module.Dual ℚ H_n^Q(X), and from its literal complex cochain quotient in degree n to (H_n^Q(X) →ₗ[ℚ] ℂ), with the latter regarded as a complex vector space by pointwise scaling. These equivalences are evaluation on actual singular homology classes and commute with the pointwise ℚ→ℂ coefficient map: for every rational cocycle a and v in H_n^Q(X), the complex pairing of the class of the cast cocycle with v equals the complex cast of the rational pairing of [a] with v. Establish that the cast is a cycle and the evaluation descends through the exact quotients; no abstract vector-space isomorphism without this compatibility is sufficient. Use the separately accepted FiniteCWSingularHomologyEuler supplier for finite-dimensionality and eventual vanishing of H_n^Q(X), only after its proof is installed. This is a universal-coefficient/evaluation bridge, not a request to duplicate that supplier's cellular finiteness or Euler proof. No finite-singular-simplex assumption, connectedness assumption, or additional separation hypothesis is added.

[Research insight 01, Argument and next steps, numbered step 2; Immediate dependencies D-finite-salvetti and D-cohomology-basics. Standalone universal-coefficient bridge to the existing finite-CW homology prerequisite.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. Portal endpoint: FiniteCWSingularCohomologyPairing has item.article = null, so no original article statement exists. The user explicitly directs the Alphabeta endpoint for this universal-coefficient/evaluation bridge: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Argument and next steps, numbered step 2; Immediate dependencies D-finite-salvetti and D-cohomology-basics. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings reports this endpoint defective. The related finding pdf-unrestricted-finite-cw concerns Remark 3.27, PDF p.13: local finiteness does not imply finite CW type. Its exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” Accordingly the hypothesis is the actual finite-CW homotopy-model witness from ClassifyingSpaceRationalCohomology. H is exactly the rational singular-homology ModuleCat functor in FiniteCWSingularHomologyEuler. The literal cochain quotients use the same alternating-face differential, degree-zero boundary convention and comap boundaries as ClassifyingSpaceRationalCohomology. Evaluation is the linear extension of simplex values on the actual rational singular chain objects, and the representative identities use their canonical cycles inclusion and homology projection. The complex dual has pointwise complex scaling. Linear coefficient maps explicitly take rational cocycles to their pointwise casts and descend to the stated quotients; their evaluations agree on every rational homology class. This endpoint makes no separate finiteness or Euler assertion and does not assume or invoke an uninstalled proof of FiniteCWSingularHomologyEuler. No connectedness, separation, or finiteness of the set of singular simplices is assumed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteCWSingularCohomologyPairing : let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.mkQ (coboundaries K S n);
let singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X;
let chains := fun (X : TopCat.{0}) =>
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
    (ModuleCat.of Rat Rat)).obj X;
let H : Nat → CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} Rat) :=
  fun n => (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj
    (ModuleCat.of Rat Rat);
let evaluation := fun (K : Type) [Field K] [Algebra Rat K]
    (X : TopCat.{0}) (n : Nat) (a : cochains K (singular X) n) =>
  (ModuleCat.Hom.hom
    (CategoryTheory.Limits.Sigma.desc
      (fun s : simplices (singular X) n =>
        ModuleCat.ofHom (LinearMap.toSpanSingleton Rat K (a s)))) :
    ((chains X).X n) →ₗ[Rat] K);
∀ X : TopCat.{0},
  (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI : Topology.CWComplex (Set.univ : Set K) := cw;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)) →
  ∃ rational : ∀ n : Nat,
      cohomology Rat (singular X) n ≃ₗ[Rat] Module.Dual Rat ((H n).obj X),
  ∃ complex : ∀ n : Nat,
      cohomology Complex (singular X) n ≃ₗ[Complex] (((H n).obj X) →ₗ[Rat] Complex),
  (∀ (n : Nat) (a : cycles Rat (singular X) n) (z : (chains X).cycles n),
    rational n (classOf Rat (singular X) n a)
      ((ModuleCat.Hom.hom ((chains X).homologyπ n)) z) =
    evaluation Rat X n a.val ((ModuleCat.Hom.hom ((chains X).iCycles n)) z)) ∧
  (∀ (n : Nat) (a : cycles Complex (singular X) n) (z : (chains X).cycles n),
    complex n (classOf Complex (singular X) n a)
      ((ModuleCat.Hom.hom ((chains X).homologyπ n)) z) =
    evaluation Complex X n a.val ((ModuleCat.Hom.hom ((chains X).iCycles n)) z)) ∧
  (∃ castCycles : ∀ n : Nat,
      cycles Rat (singular X) n →ₗ[Rat] cycles Complex (singular X) n,
    ∃ castClasses : ∀ n : Nat,
      cohomology Rat (singular X) n →ₗ[Rat] cohomology Complex (singular X) n,
    (∀ (n : Nat) (a : cycles Rat (singular X) n),
      (castCycles n a).val = (fun s => algebraMap Rat Complex (a.val s))) ∧
    (∀ (n : Nat) (a : cycles Rat (singular X) n),
      castClasses n (classOf Rat (singular X) n a) =
        classOf Complex (singular X) n (castCycles n a)) ∧
    (∀ (n : Nat) (u : cohomology Rat (singular X) n) (v : (H n).obj X),
      complex n (castClasses n u) v =
        algebraMap Rat Complex (rational n u v)))
```

Immediate internal dependencies: FiniteCWSingularHomologyEuler.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteCWSingularCohomologyPairing.json), [proof](ResearchProofs/FiniteCWSingularCohomologyPairing.lean), [compilation evidence](evidence/FiniteCWSingularCohomologyPairing-compile.json).

## PuncturedComplexLineDegreeOneExactness: Positive-circle evaluation detects rational singular coboundaries on the punctured complex line

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let Cstar := TopCat.of {z : ℂ // z ≠ 0}, S := TopCat.toSSet.obj Cstar, and use exactly the alternating cochain differential and cycles in ClassifyingSpaceRationalCohomology. Let positiveCircle be the singular edge corresponding under TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1)) to the continuous map t ↦ exp((2*(Real.pi:ℂ)*Complex.I)*(t.weights 1:ℂ)). For every rational 1-cocycle a on S with a.val positiveCircle = 0, there exists a rational 0-cochain b with differential ℚ S 0 b = a.val. This is the injectivity part of the rational H¹ evaluation computation. It is independent of the constructed winding representative and does not assert a full classifying-space or complex logarithmic comparison. An abstract π₁ computation alone is not this theorem: prove its path/cochain pairing or explicit primitive bridge.

[Research insight 01, Argument and next steps, numbered step 2; Immediate dependency D-circle-generator. Standalone missing degree-one evaluation computation.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. No original article statement exists for PuncturedComplexLineDegreeOneExactness (item.article is null). The user explicitly directs: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Argument and next steps, numbered step 2; Immediate dependency D-circle-generator; the selected standalone missing degree-one evaluation computation. Checked all ten findings in the available local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this endpoint, and no correction is invoked. The alternating differential and its kernel agree exactly with ClassifyingSpaceRationalCohomology. The positiveCircle is defined using the inverse of TopCat.toSSetObjEquiv and the specified exponential map, with barycentric coordinate t.weights 1. The conclusion is equality of cochains with an actual degree-zero primitive; no winding representative, fundamental-group computation, classifying-space comparison or logarithmic comparison is assumed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem PuncturedComplexLineDegreeOneExactness : let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let Cstar := TopCat.of { z : Complex // z ≠ 0 };
let S := TopCat.toSSet.obj Cstar;
let circleMap : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Cstar :=
  { toFun := fun t =>
      ⟨Complex.exp ((2 * (Real.pi : Complex) * Complex.I) * (t.weights 1 : Complex)),
        Complex.exp_ne_zero _⟩
    continuous_toFun := by fun_prop };
let positiveCircle : simplices S 1 :=
  (TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1))).symm circleMap;
∀ a : cycles Rat S 1, a.val positiveCircle = 0 →
  ∃ b : cochains Rat S 0, differential Rat S 0 b = a.val
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSingularChainHomotopy, MathlibSingularChainCoordinates, MathlibComplexExponentialCover, MathlibCoveringPathLift, MathlibExponentialFiberIntegers (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/PuncturedComplexLineDegreeOneExactness.json), [proof](ResearchProofs/PuncturedComplexLineDegreeOneExactness.lean), [compilation evidence](evidence/PuncturedComplexLineDegreeOneExactness-compile.json).

## AffineNormalizedOrbitTopology: Ordinary normalized affine arrangement orbit complements are aspherical and have CW homotopy type

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be a finite type and M a Coxeter matrix on S. Write V=Finsupp S Real, B=CoxeterMatrix.geometricForm M, D=ArtinNormalisers.Theorem18.Dual S and W=CoxeterMatrix.Group M. Assume that for all i,j in S there is a Relation.ReflTransGen path from i to j for the relation a!=b and M a b!=2, that B(v,v)>=0 for every v in V, and that Module.finrank Real (LinearMap.ker B)=1. Let delta be any vector in LinearMap.ker B whose coefficient delta(s) is strictly positive for every s in S. Put C0=ArtinNormalisers.Theorem18.Complement M (empty subset of S), the existing full root-hyperplane complement, and define the normalized complex affine slice complement T_delta={p:C0 | p.val.1.val(delta)=1 and p.val.2.val(delta)=0}, with its subtype topology. Let R_delta be Setoid.comap (fun p:T_delta => p.val) of MulAction.orbitRel (ArtinNormalisers.Artin.coxeterNormalizerQuotient M empty) C0 for the existing diagonal action, and let Z_delta=Quotient R_delta with its quotient topology. Then (there exists z:Z_delta such that TauCeti.IsAspherical Z_delta z) and (there exists K:TopCat.{0} with Topology.CWComplex (Set.univ:Set K) and Nonempty (ContinuousMap.HomotopyEquiv Z_delta K)). Here IsAspherical includes path connectedness and vanishing of every homotopy group of degree at least two. This is the ordinary affine arrangement orbit-space topology after the canonical positive-radical affine realization; the empty-parabolic quotient is canonically W. The conclusion asserts no Artin fundamental-group identification, no finite CW model, and no nonempty-J normalizer statement.

[Potential solution 01, numbered argument 5 and 11, Immediate dependencies D-affine and D-classical; Research question 01, numbered argument 2-4 and Immediate dependency classical-affine-asphericity. Published input explicitly cited there: Paolini-Salvetti, https://arxiv.org/html/1907.11795v2, section 2.1 and Theorems 8.14-8.15; CW comparison via the Salvetti complex in Paris, https://www.numdam.org/item/AFST_2014_6_23_2_361_0.pdf, Theorem 2.5 and Corollaries 3.4-3.5. This isolates a substantial missing published topological theorem, not an ordinary numbered calculation. The original Artin-normalisers article does not state this normalized topological endpoint, so article is null.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected prerequisite AffineNormalizedOrbitTopology has item.article = null: the original article does not state this normalized affine orbit-space endpoint. The user explicitly directs: “If no original article statement exists ... translate the Alphabeta Math endpoint.” Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered arguments 5 and 11, immediate dependencies D-affine and D-classical; Research question 01, numbered arguments 2–4 and immediate dependency classical-affine-asphericity, as specified by item.portal.statement. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none marks this selected endpoint defective. The related finding pdf-unrestricted-finite-cw concerns the finite-CW assertion in original Remark 3.27; its exact correction is “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” The present endpoint requires CW homotopy type only. All selected hypotheses are retained: finite rank, connected Coxeter diagram, nonnegative canonical geometric form, one-dimensional radical, and an arbitrary radical vector with every coefficient strictly positive. Matrix entry zero denotes infinity under the existing CoxeterMatrix convention. C0 is the existing full root-hyperplane complement for the empty parabolic. Tδ has its inherited subtype topology and fixes real and imaginary evaluations on δ to 1 and 0. Rδ restricts the existing diagonal action orbit relation of the empty-parabolic Coxeter normalizer quotient, and Zδ has its quotient topology. TauCeti.IsAspherical includes path connectedness and vanishing of all homotopy groups in degrees at least two; the existential basepoint also asserts nonemptiness. No fundamental-group identification, finite CW model, finite Coxeter group assumption, or nonempty-parabolic assertion is added. Intended declaration name: AffineNormalizedOrbitTopology. The type expression was checked with Lean 4.36.0-rc2 and all four configured imports. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffineNormalizedOrbitTopology : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  (∀ i j : S,
    Relation.ReflTransGen (fun a b : S => a ≠ b ∧ M a b ≠ 2) i j) →
  (∀ v : Finsupp S Real, 0 ≤ CoxeterMatrix.geometricForm M v v) →
  Module.finrank Real (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1 →
  ∀ δ : Finsupp S Real,
    δ ∈ LinearMap.ker (CoxeterMatrix.geometricForm M) →
    (∀ s : S, 0 < δ s) →
    let C0 := ArtinNormalisers.Theorem18.Complement M (∅ : Set S);
    let Tδ := {p : C0 // p.val.1.val δ = 1 ∧ p.val.2.val δ = 0};
    let Rδ : Setoid Tδ := Setoid.comap
      (fun p : Tδ => p.val)
      (MulAction.orbitRel
        (ArtinNormalisers.Artin.coxeterNormalizerQuotient M (∅ : Set S)) C0);
    let Zδ := Quotient Rδ;
    (∃ z : Zδ, TauCeti.IsAspherical Zδ z) ∧
    (∃ (K : TopCat.{0}) (_ : Topology.CWComplex (Set.univ : Set K)),
      Nonempty (ContinuousMap.HomotopyEquiv Zδ K))
```

Immediate internal dependencies: NormalizerQuotients, AffineSliceRealization.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffineNormalizedOrbitTopology.json), [proof](ResearchProofs/AffineNormalizedOrbitTopology.lean), [compilation evidence](evidence/AffineNormalizedOrbitTopology-compile.json).

## FinitePlanarRoundMeridianBouquetComparison: Finite planar bouquet comparison with tracked round meridians

Prerequisite; compiled and axiom-checked.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let k be a natural number and let p : Fin k → ℂ be injective. Put X={z:ℂ | z∉range p}, with its subspace topology (equivalently the literal subtype {z:ℂ // z∈Set.univ ∧ z∉Set.range p}). Put A=Sum Unit (Fin k × AddCircle (1:ℝ)), set isBase(inl u)=True and isBase(inr(i,t))=(t=0), and let W=Quot(fun a b:A => a=b ∨ (isBase a ∧ isBase b)), with the inferred quotient topology. Define w₀=Quot.mk _ (inl ()) and σᵢ(t)=Quot.mk _ (inr(i,(t.val:AddCircle (1:ℝ)))) for t∈unitInterval; these are paths w₀→w₀. Construct a homotopy equivalence E:W→X with specified homotopy inverse, such that for every i:Fin k there exist r:ℝ with 0<r, a:X, a path α:E(w₀)→a and a loop c:a→a satisfying: (1) every z:ℂ with ‖z-p i‖≤r has, for every j:Fin k, z=p j only if j=i; (2) a.val=p i+Complex.ofReal r; (3) for every t:unitInterval, (c t).val=p i+Complex.ofReal r*Complex.exp(Complex.ofReal(2*Real.pi*t.val)*Complex.I); and (4) Path.Homotopic ((σᵢ).map E.continuous) ((α.trans c).trans α.symm). The assertion includes k=0, when the meridian condition is vacuous. No fundamental-group calculation, higher-homotopy vanishing, disk conclusion, or arbitrary unproved CW-collapse theorem is part of this geometric supplier. This is the standalone missing geometric comparison extracted from Alphabeta steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1; its exact well-formed formal interface is PuncturedAssembly.PlaneGeometry in the compiled Assembly.lean artifact. All other conclusions of PuncturedDiskAsphericity are already compiled conditional on this interface in FinalAssembly.lean. The driver's review of this newly requested helper endpoint is separate from the accepted main endpoint, which was not reviewed or modified.

[Standalone geometric supplier extracted from Proof steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1; the remaining geometry in the accepted finitely punctured disk proof](https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles)

### Lean translation

Translation source: portal. The selected result FinitePlanarRoundMeridianBouquetComparison has item.article = null. The user explicitly directs this standalone geometric endpoint from https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles, locator: 'Standalone geometric supplier extracted from Proof steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1; the remaining geometry in the accepted finitely punctured disk proof', with exact formal interface PuncturedAssembly.PlaneGeometry in Assembly.lean. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this endpoint, so no statement correction is invoked. The translation expands the specified quotient wedge, quotient topology, canonical positively oriented paths, literal plane-complement subtype, closed-radius isolation condition, round-meridian formula and based path homotopies. ContinuousMap.HomotopyEquiv includes the continuous inverse and both inverse homotopies. The universal natural-number quantifier includes k = 0. Only this geometric endpoint is translated; no fundamental-group, higher-homotopy or disk conclusion is added. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FinitePlanarRoundMeridianBouquetComparison : ∀ (k : Nat) (p : Fin k → Complex), Function.Injective p →
  let X := {z : Complex // z ∈ (Set.univ : Set Complex) ∧ z ∉ Set.range p};
  let A := Sum Unit (Fin k × AddCircle (1 : Real));
  let isBase : A → Prop := fun a =>
    match a with
    | Sum.inl _ => True
    | Sum.inr v => v.2 = 0;
  let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b);
  let W := Quot R;
  let w₀ : W := Quot.mk R (Sum.inl ());
  let incl : Fin k → AddCircle (1 : Real) → W :=
    fun i t => Quot.mk R (Sum.inr (i, t));
  let hIncl : ∀ i : Fin k, Continuous (incl i) := fun i =>
    Continuous.comp continuous_quot_mk
      (Continuous.comp continuous_inr
        (Continuous.prodMk continuous_const continuous_id));
  let σ : (i : Fin k) → Path w₀ w₀ := fun i =>
    { toFun := fun t => incl i (t.val : AddCircle (1 : Real))
      continuous_toFun :=
        (hIncl i).comp
          ((AddCircle.continuous_mk' (1 : Real)).comp continuous_subtype_val)
      source' := by
        change Quot.mk R (Sum.inr (i, ((0 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_zero]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩)
      target' := by
        change Quot.mk R (Sum.inr (i, ((1 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_period]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩) };
  ∃ E : ContinuousMap.HomotopyEquiv W X,
    ∀ i : Fin k, ∃ r : Real, 0 < r ∧
      (∀ z : Complex, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
      ∃ a : X, a.val = p i + Complex.ofReal r ∧
        ∃ α : Path (E w₀) a, ∃ c : Path a a,
          (∀ t : Set.Icc (0 : Real) 1,
            (c t).val = p i + Complex.ofReal r *
              Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
          Path.Homotopic (Path.map (σ i) E.continuous)
            (Path.trans (Path.trans α c) (Path.symm α))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPlanarInterpolation, MathlibPlanarFinitePasting, MathlibPlanarTubeLemma, MathlibCylinderBoundarySource, MathlibSpineQuotientHomotopyDescent, MathlibSpineAddCircleLift, MathlibSpinePositivePathReparam (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FinitePlanarRoundMeridianBouquetComparison.json), [proof](ResearchProofs/FinitePlanarRoundMeridianBouquetComparison.lean), [compilation evidence](evidence/FinitePlanarRoundMeridianBouquetComparison-compile.json).

## FiniteRankTitsCompactChambers: Finite chamber labels on compact subsets of the finite-rank Tits-cone interior

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S : Type be finite, M : CoxeterMatrix S, W = CoxeterMatrix.Group M, E = ArtinNormalisers.Theorem18.Dual S with its existing coordinate topology, C = {f : E | for every s : S, 0 <= f (ArtinNormalisers.Theorem18.simpleRoot s)}, U = {f : E | there exist w : W and g : E with g in C and ArtinNormalisers.Theorem18.dualAction M w g = f}, and I = interior U. No finiteness of W is assumed. For every compact K : Set E with K contained in I, the SET OF LABELS {w : W | (ArtinNormalisers.Theorem18.dualAction M w image C intersect K) is nonempty} is finite. Labels, rather than merely distinct hyperplanes, are required. Include empty S and empty K. This is exactly ClassicalGeometryFragment.CompactChambers M in the compiled GeometryFragment.lean; no covering, Artin-group comparison or asphericity conclusion is included.

[The interior of the Tits cone, finite parabolic stabilizers, and local finiteness, Statement (3), compact-subset consequence; Proof 5.1 and 6.1. Used for Potential solution 01, numbered argument step 5 and D-classical. This is a standalone classical input, not an additional new-result main endpoint.](https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness)

### Lean translation

Translation source: portal. FiniteRankTitsCompactChambers has item.article = null, so no original article statement exists for the selected standalone endpoint. The user explicitly directs portal endpoints for results absent from the article. Source: https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness, Statement (3), compact-subset consequence, as precisely selected by item.portal.statement. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings reports this endpoint defective; no correction is invoked. In particular, pdf-prop36-ambient-ball-inference concerns an ambient-neighborhood inference in the proof of relative local finiteness and expressly does not invalidate that proposition's conclusion. The selected endpoint is exactly ClassicalGeometryFragment.CompactChambers M in GeometryFragment.lean, expanded using the existing fully qualified geometric declarations and their coordinate topology. Finite S means finite rank; there is no Finite W hypothesis. The finite set consists of group labels w whose translated closed chamber meets K, retaining boundary incidence. Empty S and empty K are included. No local-finiteness hypothesis, covering, Artin-group comparison or asphericity conclusion is added. The type elaborated successfully with exactly input.imports under Lean 4.36.0-rc2 and autoImplicit disabled, using FiniteRankTitsCompactChambers as the declaration name. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteRankTitsCompactChambers : (S : Type) → [Finite S] → (M : CoxeterMatrix S) →
let W := CoxeterMatrix.Group M;
let E := ArtinNormalisers.Theorem18.Dual S;
let C : Set E := {f : E | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
let U : Set E := {f : E | ∃ (w : W) (g : E),
  g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f};
let I : Set E := interior U;
∀ K : Set E, IsCompact K → K ⊆ I →
  Set.Finite {w : W |
    Set.Nonempty (Set.inter
      (Set.image (ArtinNormalisers.Theorem18.dualAction M w) C) K)}
```

Immediate internal dependencies: RelativeProductConeComplement, ChamberPointStabilizers, TitsInteriorFiniteZeroParabolic, FiniteParabolicDominantChamberStar.

Existing repository dependencies: ExistingRelativeLocalFiniteness.

Immediate external dependencies: DominantPointStabilizer, ConjugatePointStabilizer, TitsDualActionContinuity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteRankTitsCompactChambers.json), [proof](ResearchProofs/FiniteRankTitsCompactChambers.lean), [compilation evidence](evidence/FiniteRankTitsCompactChambers-compile.json).

## ClassicalTitsComplementPathConnected: Path connectedness of the ordinary finite-rank Tits product complement

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S : Type be finite, M : CoxeterMatrix S, W = CoxeterMatrix.Group M, E = ArtinNormalisers.Theorem18.Dual S with its existing coordinate topology, C = {f : E | for every s : S, 0 <= f (ArtinNormalisers.Theorem18.simpleRoot s)}, U = {f : E | there exist w : W and g : E with g in C and ArtinNormalisers.Theorem18.dualAction M w g = f}, and I = interior U. No finiteness of W is assumed. Let X be the subtype of E x E consisting of pairs (f,g) with f in I, g in I, and for every r in ArtinNormalisers.Theorem18.roots M, not (f r = 0 and g r = 0), with its inherited topology. Then PathConnectedSpace X, including nonemptiness, with no finite-W hypothesis and no assumption that the root arrangement is finite. This is exactly the second factor of ClassicalGeometryFragment.RemainingGeometry M. Include S empty. This conclusion asserts neither asphericity nor a presentation of the fundamental group.

[Potential solution 01, numbered argument step 5, Immediate dependencies D-geometry and D-classical; classical product-complement definition and connected-manifold assertion in Paris, K(pi,1) conjecture for Artin groups, printed p.368. A standalone topology input needed by the accepted ClassicalArtinCoverComparison endpoint; not separately numbered as a new theorem in the original Artin-normalisers article.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. ClassicalTitsComplementPathConnected has item.article = null, so no original article statement exists for this selected standalone endpoint. The user explicitly directs portal endpoints for items absent from the article and says “Treat the report as the original statement for new results”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered argument step 5, Immediate dependencies D-geometry and D-classical; the precise selected statement is item.portal.statement. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings reports this path-connectedness endpoint defective, so no correction is invoked. In particular, pdf-unrestricted-finite-cw concerns finite CW type, while pdf-prop36-ambient-ball-inference concerns a proof inference and explicitly retains relative local finiteness. Neither changes this statement. Finite S means finite rank, with no finiteness assumption on W or the root arrangement. The existing Dual coordinate topology induces the product and subtype topologies used here. PathConnectedSpace includes nonemptiness. The empty index type is included. This is exactly the second factor of ClassicalGeometryFragment.RemainingGeometry M and makes no asphericity or fundamental-group assertion. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassicalTitsComplementPathConnected : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let W := CoxeterMatrix.Group M;
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {f | ∀ s : S,
    0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {f | ∃ (w : W) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set E := interior U;
  let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
    ∀ r ∈ ArtinNormalisers.Theorem18.roots M,
      ¬(p.1 r = 0 ∧ p.2 r = 0)};
  PathConnectedSpace X
```

Immediate internal dependencies: RelativeProductConeComplement, FiniteRankTitsConeConvexity.

Existing repository dependencies: none.

Immediate external dependencies: CoxeterWordCountability, FiniteArrangementPathTemplate, MathlibCountablePathTemplate, ParisClassicalGeometry, TitsComplementDualCoordinates (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ClassicalTitsComplementPathConnected.json), [proof](ResearchProofs/ClassicalTitsComplementPathConnected.lean), [compilation evidence](evidence/ClassicalTitsComplementPathConnected-compile.json).

## ClassicalSalvettiPresentationComparison: Classical finite-rank Artin presentation comparison with actual lifted-endpoint labels

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S : Type be finite, M : CoxeterMatrix S, W = CoxeterMatrix.Group M, E = ArtinNormalisers.Theorem18.Dual S with its existing coordinate topology, C = {f : E | for every s : S, 0 <= f (ArtinNormalisers.Theorem18.simpleRoot s)}, U = {f : E | there exist w : W and g : E with g in C and ArtinNormalisers.Theorem18.dualAction M w g = f}, and I = interior U. No finiteness of W is assumed. Let X be the subtype of E x E consisting of pairs (f,g) with f in I, g in I, and for every r in ArtinNormalisers.Theorem18.roots M, not (f r = 0 and g r = 0), with its inherited topology. Let A = ArtinNormalisers.Artin.Group M and pi = ArtinNormalisers.Artin.projection M. For every MulAction W X whose value on each w and x is the diagonal pair (ArtinNormalisers.Theorem18.dualAction M w x.val.1, ArtinNormalisers.Theorem18.dualAction M w x.val.2), assume PathConnectedSpace X. Put Q = Quotient (MulAction.orbitRel W X) with the quotient topology and q = Quotient.mk (MulAction.orbitRel W X). For every hp : IsQuotientCoveringMap q W there exist x0 : X and eA0 : A ≃* MulOpposite (FundamentalGroup Q (q x0)) such that, for every a : A, hp.fundamentalGroupToMulOpposite ⟨x0, rfl⟩ (eA0 a).unop = MulOpposite.op (pi a). The equality is to the ACTUAL lifted-endpoint homomorphism supplied by hp, with no inversion of the W label. It suffices to prove existence at this one basepoint; transport to every basepoint, exactness of both rows, and the pure-group comparison have already been proved conditionally and are not additional requested prerequisites. No asphericity or nonempty-J normalizer comparison is asserted.

[Potential solution 01, numbered argument step 5 and D-classical. Paris, K(pi,1) conjecture for Artin groups, Theorem 1.2 p.369, Theorem 2.5 p.379, Corollaries 3.4-3.5 p.394; quotient Salvetti generators and braid two-cells pp.398-400 and Theorem 3.10 p.400. This isolates the classical presentation input; the original article is not attributed a new theorem with this separate endpoint.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. ClassicalSalvettiPresentationComparison has item.article = null: no original article statement exists for this selected standalone endpoint. The user explicitly directs the portal endpoint for results absent from the article and specifies item.portal.statement. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered argument step 5 and immediate dependency D-classical; classical presentation attribution: Paris, Theorem 1.2 p.369, Theorem 2.5 p.379, Corollaries 3.4–3.5 p.394, quotient Salvetti generators and braid two-cells pp.398–400 and Theorem 3.10 p.400. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None of its ten findings reports this selected endpoint defective, so no statement correction is invoked. In particular, pdf-unrestricted-finite-cw corrects Remark 3.27 by retaining the general Salvetti homotopy model and restricting its finiteness to finite relative arrangements; this endpoint asserts no finite-CW conclusion. The proof defects concerning separation and relative local finiteness do not invalidate the corresponding theorem statements. Finite S preserves finite rank without assuming finite W. Dual has its existing coordinate topology; X inherits the product/subtype topology and Q the orbit quotient topology. The action is universally quantified and fixed by its diagonal formula. PathConnectedSpace X and the actual quotient-covering witness hp are hypotheses. The conclusion compares the standard Artin projection directly with hp's actual lifted-endpoint homomorphism, using MulOpposite for the specified composition convention and without inverting the W label. Only existence at one basepoint is asserted; no asphericity, nonempty-J normalizer comparison, extra presentation hypothesis, or proof step is added. The type elaborated with exactly input.imports under Lean 4.36.0-rc2 and autoImplicit disabled, checked under the declaration name ClassicalSalvettiPresentationComparison. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ClassicalSalvettiPresentationComparison : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let W := CoxeterMatrix.Group M;
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {f : E | ∀ s : S,
    0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {f : E | ∃ (w : W) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set E := interior U;
  let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
    ∀ r ∈ ArtinNormalisers.Theorem18.roots M,
      ¬(p.1 r = 0 ∧ p.2 r = 0)};
  let A := ArtinNormalisers.Artin.Group M;
  let pi := ArtinNormalisers.Artin.projection M;
  ∀ action : MulAction W X,
    letI : MulAction W X := action;
    (∀ (w : W) (x : X),
      Subtype.val (w • x) =
        (ArtinNormalisers.Theorem18.dualAction M w (Subtype.val x).1,
         ArtinNormalisers.Theorem18.dualAction M w (Subtype.val x).2)) →
    ∀ [PathConnectedSpace X],
      let Q := Quotient (MulAction.orbitRel W X);
      let q : X → Q := Quotient.mk (MulAction.orbitRel W X);
      ∀ hp : IsQuotientCoveringMap q W,
        ∃ (x0 : X) (eA0 : A ≃* MulOpposite (FundamentalGroup Q (q x0))),
          ∀ a : A,
            IsQuotientCoveringMap.fundamentalGroupToMulOpposite hp ⟨x0, rfl⟩
                (MulOpposite.unop (eA0 a)) =
              MulOpposite.op (pi a)
```

Immediate internal dependencies: RelativeProductConeComplement, FiniteRankTitsCompactChambers, ClassicalTitsComplementPathConnected.

Existing repository dependencies: none.

Immediate external dependencies: ClassicalPresentationLift, ClassicalPresentationLiftGenerator, ClassicalPresentationHomExt, ClassicalProjectionGenerator, ClassicalActualLiftEndpoint (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ClassicalSalvettiPresentationComparison.json), [proof](ResearchProofs/ClassicalSalvettiPresentationComparison.lean), [compilation evidence](evidence/ClassicalSalvettiPresentationComparison-compile.json).

## WhiteheadSmoothTriangulationExistence: Locally finite Whitehead triangulations of paracompact smooth manifolds

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every finite dimension n, every Hausdorff paracompact smooth real n-manifold without boundary has a locally finite abstract simplicial triangulation whose barycentric realization carries the weak topology and a piecewise differentiable homeomorphism onto M. On each closed simplex, including boundary points, require a smooth local extension with injective differential, expressed using the zero-sum tangent space and the barycentric translate in the accepted parent endpoint. No compactness, connectedness or second countability is assumed. This is the standalone Whitehead existence theorem, without the subsequent CW conclusion. Exact proposed Lean endpoint:

∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y)

[Potential solution 01, step 11 and immediate dependencies D-triangulation and D-manifold-convention; Jacob Lurie, Whitehead Triangulations (Lecture 3), p.1, Definition 1 and assertion (1); Piecewise Linear Topology (Lecture 2), p.1, Definitions 1–2](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. WhiteheadSmoothTriangulationExistence has item.article = null, so no original article statement exists for this selected standalone endpoint. The user explicitly directs the Alphabeta endpoint in that case and supplies its exact proposed Lean endpoint, which is preserved here. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, step 11 and immediate dependencies D-triangulation and D-manifold-convention; these cite Jacob Lurie, Whitehead Triangulations (Lecture 3), https://www.math.ias.edu/~lurie/937notes/937Lecture3.pdf, p.1, Definition 1 and existence assertion (1), and Piecewise Linear Topology (Lecture 2), https://www.math.ias.edu/~lurie/937notes/937Lecture2.pdf, p.1, Definitions 1–2. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings reports this endpoint defective; no statement correction is invoked. The finite-CW defect pdf-unrestricted-finite-cw concerns article Remark 3.27 and does not alter this triangulation-existence endpoint. Every fixed finite dimension, including zero, is quantified. The hypotheses retain a smooth real manifold without boundary, Hausdorffness and paracompactness, with no compactness, connectedness or second-countability assumption. The abstract complex is locally finite at each vertex; its barycentric realization has the specified weak topology. The homeomorphism has smooth local extensions with injective differential at every point of each closed simplex, including its boundary, using the zero-sum tangent space and barycentric translate. Only triangulation existence is concluded, without a subsequent CW assertion. The type elaborated with exactly input.imports and autoImplicit disabled under the internal declaration name WhiteheadSmoothTriangulationExistence. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem WhiteheadSmoothTriangulationExistence : ∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y)
```

Immediate internal dependencies: SecondCountableWhiteheadSmoothTriangulation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPreciseRefinement, MathlibFiniteCompactIntersections, MathlibLocallyFiniteClosureUnion, MathlibChartedSigmaToSecondCountable, MathlibClosedEmbeddingParacompact, MathlibComplexMap, MathlibFiniteDimensionalEquiv, MathlibSigmaOpenness, MathlibPartialHomeomorphDerivative, MathlibManifoldChainRule (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/WhiteheadSmoothTriangulationExistence.json), [proof](ResearchProofs/WhiteheadSmoothTriangulationExistence.lean), [compilation evidence](evidence/WhiteheadSmoothTriangulationExistence-compile.json).

## LocallyFiniteWeakSimplicialRealizationCW: CW structure on the weak barycentric realization of a locally finite abstract simplicial complex

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be any type and A a pre-abstract simplicial complex of finite nonempty faces on V. Suppose each vertex belongs to only finitely many faces. Let K consist of nonnegative real barycentric functions supported on a face with sum one. For every topology tK for which a subset is open exactly when its inverse image in every closed simplex is open, K admits an actual Topology.CWComplex structure on its entire underlying set. Vertices unused by A and the empty complex are allowed; no finiteness of the total collection of faces is assumed. This general realization theorem supplies the CW structure for the same K and topology produced by Whitehead, rather than an unrelated model. Exact proposed Lean endpoint:

∀ (V : Type),
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∀ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) →
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    ∀ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) →
      Nonempty (Topology.CWComplex (Set.univ : Set K))

[Potential solution 01, step 11 and D-triangulation, the implication that the triangulation supplies CW type; simplicial realization with the weak topology and one cell for each nonempty face](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. LocallyFiniteWeakSimplicialRealizationCW has item.article = null, so no original article statement exists for this selected result. The user explicitly directs translation of the Alphabeta Math endpoint in that case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, step 11 and D-triangulation, the implication that the triangulation supplies CW type; simplicial realization with the weak topology and one cell for each nonempty face, and the exact proposed Lean endpoint in item.portal.statement. Checked all ten findings in the complete local copy of input.defectReport (https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects); none reports this result defective. Finding pdf-unrestricted-finite-cw concerns article Remark 3.27, PDF p.13. Its exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” This selected endpoint asserts an actual CW structure on the entire specified weak barycentric realization, with vertexwise local finiteness, and makes no finite-CW assertion. It allows unused vertices, the empty complex, and infinitely many faces; every topology satisfying the displayed weak-topology equivalence is quantified. The type expression elaborated successfully with exactly the four imports in input.imports on the specified Lean toolchain; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem LocallyFiniteWeakSimplicialRealizationCW : ∀ (V : Type),
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∀ A : PreAbstractSimplicialComplex V,
    (∀ v : V, Set.Finite {σ : Finset V | σ ∈ PreAbstractSimplicialComplex.faces A ∧ v ∈ σ}) →
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ PreAbstractSimplicialComplex.faces A ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    ∀ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ PreAbstractSimplicialComplex.faces A →
        IsOpen {a : simplex σ | ∃ k : K,
          Subtype.val k = extend σ (Subtype.val a) ∧ k ∈ U}) →
      Nonempty (Topology.CWComplex (Set.univ : Set K))
```

Immediate internal dependencies: FiniteSimplexBallCharacteristicHomeomorph.

Existing repository dependencies: none.

Immediate external dependencies: LFWeakCW-MathlibSimplexCompact, LFWeakCW-MathlibCompactClosedEmbedding (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/LocallyFiniteWeakSimplicialRealizationCW.json), [proof](ResearchProofs/LocallyFiniteWeakSimplicialRealizationCW.lean), [compilation evidence](evidence/LocallyFiniteWeakSimplicialRealizationCW-compile.json).

## SingularOpenCoverCokernelDescent: Rational singular chains satisfy binary open-cover descent

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Binary open-cover descent for the actual rational singular chain complex. Let C : TopCat.{0} → Ch_N(ModuleCat.{0} Rat) be the functor ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)). For every X : TopCat.{0} and open subsets A,B ⊆ X with A ∪ B = univ, let I=TopCat.of {x : X // x ∈ A ∩ B}, TA=TopCat.of A, TB=TopCat.of B, and let i:I→TA, j:I→TB, a:TA→X, b:TB→X be the actual continuous subspace inclusions. In the abelian category of nonnegative rational chain complexes, put f = CategoryTheory.Limits.biprod.lift (C.map i) (-(C.map j)), so f:C(I)→C(TA)⊞C(TB), and put D=CategoryTheory.Limits.cokernel f. There exists a chain map e:D→C(X) such that (CategoryTheory.Limits.cokernel.π f) ≫ e = CategoryTheory.Limits.biprod.desc (C.map a) (C.map b), and for every n:Nat the actual map HomologicalComplex.homologyMap e n is an isomorphism. The cokernel is taken in the category of chain complexes, not merely in the homotopy category. No CW, separation, connectedness, or nonempty-intersection hypothesis is imposed. This is the classical small-chain/subdivision theorem formulated as chain-level descent; it does not assert or assume the desired Mayer–Vietoris connecting maps. An exact candidate interface is elaborated as SingularOpenCoverCokernelDescentStatement in /tmp/lean-agent-rV62Su/DescentEndpoint.lean.

[Research insight 02, Immediate dependency mayer-vietoris and numbered step 4; standalone chain-level small-chain/subdivision supplier for the cited classical Mayer–Vietoris theorem (Hatcher, Algebraic Topology, §2.2, pp.149–150).](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. SingularOpenCoverCokernelDescent has item.article = null, so no original article statement exists for this selected standalone endpoint. The user directs the portal endpoint for results absent from the article. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependency mayer-vietoris and numbered step 4; standalone chain-level small-chain/subdivision supplier for Hatcher, Algebraic Topology, §2.2, pp.149–150, as precisely specified by item.portal.statement. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none reports this endpoint defective; no correction is invoked. This expands the specified SingularOpenCoverCokernelDescentStatement interface using the actual rational singular-chain functor, continuous subspace inclusions, signed biproduct map, and cokernel in nonnegative chain complexes. The factorization identity and isomorphism of every actual homology map, including degree zero, are retained. There is no CW, separation, connectedness, or nonempty-intersection hypothesis. Only the selected descent endpoint is translated. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SingularOpenCoverCokernelDescent : let C : CategoryTheory.Functor TopCat.{0} (ChainComplex (ModuleCat.{0} Rat) Nat) :=
    (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj
      (ModuleCat.of Rat Rat)
  ∀ (X : TopCat.{0}) (A B : Set X),
    IsOpen A → IsOpen B → A ∪ B = Set.univ →
    let I : TopCat.{0} := TopCat.of {x : X // x ∈ A ∩ B}
    let TA : TopCat.{0} := TopCat.of A
    let TB : TopCat.{0} := TopCat.of B
    let i : TopCat.Hom I TA := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_left)
    let j : TopCat.Hom I TB := TopCat.ofHom
      (ContinuousMap.inclusion Set.inter_subset_right)
    let a : TopCat.Hom TA X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let b : TopCat.Hom TB X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let f := CategoryTheory.Limits.biprod.lift (C.map i) (-(C.map j))
    ∃ e : CategoryTheory.Limits.cokernel f ⟶ C.obj X,
      CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.cokernel.π f) e =
        CategoryTheory.Limits.biprod.desc (C.map a) (C.map b) ∧
      ∀ n : Nat, CategoryTheory.IsIso (HomologicalComplex.homologyMap e n)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: mv-singular-chains-preserve-monos, SOCCD-RiouSmallSimplices, SOCCD-SubcomplexPushout, SOCCD-PushoutCokernel, SOCCD-HomotopyHomology, SOCCD-RiouSmallSimplices-6ad84dcf70f1 (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SingularOpenCoverCokernelDescent.json), [proof](ResearchProofs/SingularOpenCoverCokernelDescent.lean), [compilation evidence](evidence/SingularOpenCoverCokernelDescent-compile.json).

## FiniteCWCellularSingularComparison: Rational cellular chain model for a specified finite classical CW structure

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every X : TopCat.{0} and every specified c : Topology.CWComplex (Set.univ : Set X), install c as the local CWComplex instance. If that same structure is finite (Topology.CWComplex.Finite (Set.univ : Set X)), then there exists a nonnegative chain complex C : ChainComplex (ModuleCat.{0} Rat) Nat such that, for every n : Nat, C.X n is isomorphic in ModuleCat Rat to ModuleCat.of Rat (Topology.RelCWComplex.cell (Set.univ : Set X) n →₀ Rat), using the cells of the specified c, and C.homology n is isomorphic in ModuleCat Rat to (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n).obj (ModuleCat.of Rat Rat)).obj X). Both families of isomorphisms may be asserted as Nonempty; no naturality is required. Use ordinary unreduced rational singular homology, including degree zero. This is the standalone cellular-to-singular comparison theorem, not an assumption about an abstract homology theory and not the final Euler or homotopy-model-finiteness conclusion. No connectedness or extra separation assumption is added.

[Research insight 02, Immediate dependencies homology-functoriality-and-finiteness and euler-characteristic; cellular comparison underlying numbered arguments 3, 5 and 6. Classical source: Hatcher, Algebraic Topology, §2.2, Lemma 2.34 and Theorem 2.35, printed pp.137–140, coefficient version printed p.153; Euler application Theorem 2.44, pp.146–147. The original arXiv article does not state this standalone comparison theorem. The precise proposed Lean type and the compiled conditional consuming proof are embedded in helper task 4. The driver must review this new prerequisite endpoint and prove it before resuming the main proof.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteCWCellularSingularComparison has item.article = null: no original article statement exists for this standalone endpoint. The user explicitly directs the Alphabeta endpoint for such items and says “Treat the report as the original statement for new results”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependencies homology-functoriality-and-finiteness and euler-characteristic; cellular comparison underlying numbered arguments 3, 5 and 6, as specified in item.portal.statement. Classical attribution: Hatcher, Algebraic Topology, §2.2, Lemma 2.34 and Theorem 2.35, printed pp.137–140, coefficient version p.153. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None reports this endpoint defective, so no correction is invoked. Finding pdf-unrestricted-finite-cw concerns article Remark 3.27, not this comparison theorem with its explicit finite-CW hypothesis. The quantified c is installed before both its finiteness hypothesis and its cell types are elaborated. The conclusion asserts one nonnegative rational chain complex with both families of ModuleCat isomorphisms, including ordinary unreduced singular homology in degree zero; it requires no naturality, connectedness, or extra separation assumption. The type elaborated with exactly input.imports and autoImplicit disabled under the internal name FiniteCWCellularSingularComparison on Lean 4.36.0-rc2 with --trust=0. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteCWCellularSingularComparison : ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
    ∃ C : ChainComplex (ModuleCat.{0} Rat) Nat,
      (∀ n : Nat, Nonempty (CategoryTheory.Iso
        (HomologicalComplex.X C n)
        (ModuleCat.of Rat
          (Finsupp (Topology.RelCWComplex.cell (Set.univ : Set X) n) Rat)))) ∧
      (∀ n : Nat, Nonempty (CategoryTheory.Iso
        (HomologicalComplex.homology C n)
        (CategoryTheory.Functor.obj
          (CategoryTheory.Functor.obj
            (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n)
            (ModuleCat.of Rat Rat)) X)))
```

Immediate internal dependencies: FiniteCWSkeletalExactLadder, FiniteCWAttachmentHomologyStability.

Existing repository dependencies: none.

Immediate external dependencies: FHCWE-excision, FCSC-mathlib-homology-presentation, FCSC-mathlib-open-cell-cover (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteCWCellularSingularComparison.json), [proof](ResearchProofs/FiniteCWCellularSingularComparison.lean), [compilation evidence](evidence/FiniteCWCellularSingularComparison-compile.json).

## CWAsphericalHomotopyUniqueness: Homotopy uniqueness of connected aspherical CW complexes

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let K,L : TopCat.{0} admit actual CW structures on their entire underlying spaces (finiteness is not needed). Assume K and L are path connected. For basepoints x:K and y:L, suppose HomotopyGroup.Pi n K x and HomotopyGroup.Pi n L y are subsingletons for every natural n with 2 ≤ n, and suppose FundamentalGroup K x ≃* FundamentalGroup L y. Then Nonempty (ContinuousMap.HomotopyEquiv K L). This is the classical uniqueness theorem for connected aspherical CW homotopy types, used as a standalone topological supplier for model independence in Research insight 02, steps 5–7. Exact proposed Lean endpoint:
∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (y : L),
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n K x)) →
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n L y)) →
    (FundamentalGroup K x ≃* FundamentalGroup L y) →
    Nonempty (ContinuousMap.HomotopyEquiv K L).
This contains actual continuous maps and both inverse homotopies. No group-homology module, classifying-space placeholder, or open Artin normaliser assertion is assumed.

[Research insight 02, Immediate dependency euler-characteristic and numbered steps 5–7, classical classifying-model independence supplier; standalone CW uniqueness input, not an additional page-level new result. Classical reference: Hatcher, Algebraic Topology, §1.B, Proposition 1B.9. Exact Lean proof source: TauCetiProject/TauCeti, ClassifyingSpace/Uniqueness.lean, IsAspherical.exists_homotopyEquiv, at the recorded revision.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. CWAsphericalHomotopyUniqueness has item.article = null, so no original article statement exists for this selected endpoint. The user directs use of the portal in this case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, Immediate dependency euler-characteristic and numbered steps 5–7, standalone classical classifying-model independence supplier; the exact endpoint is supplied in item.portal.statement. Classical attribution: Hatcher, Algebraic Topology, §1.B, Proposition 1B.9. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none reports this endpoint defective, so no correction is invoked. In particular, pdf-unrestricted-finite-cw concerns article Remark 3.27 and does not change this uniqueness statement, which assumes actual CW structures and requires no finiteness. Both path-connectedness hypotheses, the specified basepoints, vanishing in every degree at least two, and the fundamental-group isomorphism are preserved. The conclusion includes actual continuous maps and both inverse homotopies. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem CWAsphericalHomotopyUniqueness : ∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (y : L),
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n K x)) →
    (∀ n : Nat, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n L y)) →
    (FundamentalGroup K x ≃* FundamentalGroup L y) →
    Nonempty (ContinuousMap.HomotopyEquiv K L)
```

Immediate internal dependencies: CWAsphericalFundamentalGroupRealization, ConnectedCWWhitehead.

Existing repository dependencies: none.

Immediate external dependencies: kone-cw-uniqueness-source, cw-uniqueness-aspherical-basepoint, cw-uniqueness-higher-map (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/CWAsphericalHomotopyUniqueness.json), [proof](ResearchProofs/CWAsphericalHomotopyUniqueness.lean), [compilation evidence](evidence/CWAsphericalHomotopyUniqueness-compile.json).

## FiniteArrangementInvariantChainGoodCover: Invariant finite-arrangement chain good cover with disjoint translates

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For the exact E,G,A,l, sign, facet, chamber, localized, P and relation order in the accepted parent endpoint, under its finite-dimensionality, finite-group, linearity, arrangement-permutation and defining-form hypotheses, assume its free diagonal action on M. There exist a continuous action on M given by (g smul z).val = (g smul z.val.1,g smul z.val.2), an action on P sending both sets to their g-images, and a finite partial-order structure on P whose <= relation is exactly order. The P action preserves and reflects this order. There exists U : P -> Set M such that U is injective, every U p is nonempty and open, their union is M, and g '' U p = U (g smul p). For every nonempty sigma : Finset P, the intersection {z : M | for all p in sigma, z in U p} is nonempty iff sigma is an order-chain; whenever it is nonempty its subtype is contractible. Moreover for every p and every g != 1, U p and g '' U p are disjoint. All data refer to the actual parent subtypes and their inherited topologies, with no Coxeter or asphericity premise. Include empty arrangements and zero-dimensional E. The defining forms need not be permuted literally: the action only permutes their kernels as assumed in the accepted endpoint.

[Statement; proof steps 1.1-5.1; together with Invariant choices of facet points steps 1.1-2.1 and Disjoint translates of invariant Salvetti cover members steps 1.1-3.1 (linked prerequisites)](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-natural-salvetti-cover)

### Lean translation

Translation source: portal. The selected item has article = null, so there is no original article statement for this result. The user explicitly directs the portal endpoint in that case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-natural-salvetti-cover, Statement, with the linked invariant-facet-point and disjoint-translate conclusions specified in item.portal.statement. Checked the complete local Markdown copy of input.defectReport (https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects). None of its ten findings marks this endpoint defective. The related finding pdf-unrestricted-finite-cw concerns Remark 3.27 and gives the exact correction: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” The present endpoint assumes a finite arrangement and asserts the specified finite chain good cover. Its types M and P, sign fibers, localized chambers and order are exactly those of the accepted parent FiniteArrangementEquivariantSalvettiComparison. Hyperplanes are distinct members of a Finset and kernels of nonzero real linear forms. Only their kernels are permuted, with no hypothesis that the forms themselves are permuted. Both existential actions are fixed by their displayed formulas; G has the discrete topology, and M and every intersection have their inherited subspace topologies. The exact order, its preservation and reflection, finiteness, injective indexing, nonempty open members, full union, equivariance, nonempty finite chain criterion, contractibility, and disjoint nonidentity translates are all retained. Empty arrangements and zero-dimensional E are permitted, without Coxeter or asphericity assumptions. The type expression was checked successfully with exactly input.imports. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteArrangementInvariantChainGoodCover : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace Real E]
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
```

Immediate internal dependencies: FiniteArrangementSignIncidenceOrderAction, FiniteArrangementChainExtensionGoodCoverGeometry.

Existing repository dependencies: none.

Immediate external dependencies: FAICGC-MathlibFiniteConvexCombination (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteArrangementInvariantChainGoodCover.json), [proof](ResearchProofs/FiniteArrangementInvariantChainGoodCover.lean), [compilation evidence](evidence/FiniteArrangementInvariantChainGoodCover-compile.json).

## FinitePosetWeakOrderComplexCW: Actual finite-poset weak barycentric realization, continuous action and finite CW structure

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be any finite partial order and G any finite group acting on V by order automorphisms. For the actual barycentric K and closed simplices specified in the barycentric convention, there exists a topology tK with exactly the stated weak open-set equivalence and there exists a G action on K satisfying the coordinate permutation equation, with G discrete and ContinuousSMul G K. There exists cK : Topology.CWComplex (Set.univ : Set K) whose open cells are the barycentric points with support exactly a nonempty chain, and with this same cK, Topology.CWComplex.Finite (Set.univ : Set K). The construction is on the actual function subtype and includes V empty. The open-cell support description may be kept as a proved construction fact for later quotient work; the essential endpoint conclusions are the specified topology, action, continuity and actual finite CW structure.

[Statement and proof steps 1.1-7.1, applied to a finite poset; coordinate-action construction in Natural finite Salvetti good covers, proof step 5.1](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-5a1e77100001-order-complex-model)

### Lean translation

Translation source: portal. FinitePosetWeakOrderComplexCW has item.article = null. The user explicitly directs the Alphabeta Math endpoint when no original article statement exists. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-5a1e77100001-order-complex-model, Statement, with the selected item.portal.statement specifying its finite-poset and coordinate-action endpoint and barycentric convention. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None reports this selected endpoint defective. The related finding pdf-unrestricted-finite-cw concerns article Remark 3.27, PDF p.13; its exact correction is: “Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.” Here the vertex poset itself is finite. K is the actual nonnegative finite-support chain-function subtype with sum one, and each closed simplex has its inherited real product topology. The displayed equivalence specifies its weak topology. The input action preserves and reflects the order; G has the discrete topology. The existential action on K satisfies the coordinate permutation equation and is continuous. The same actual CW structure is finite and has exactly one open n-cell for each chain with n+1 vertices, identified by equality of support. Empty V is allowed. Only the selected endpoint is translated. The type expression elaborated successfully with exactly input.imports on the specified Lean toolchain; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FinitePosetWeakOrderComplexCW : ∀ (V : Type) [Finite V] [PartialOrder V]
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
                (↑(Subtype.val (e i)) : Set V)}
```

Immediate internal dependencies: FiniteSimplexBallCharacteristicHomeomorph.

Existing repository dependencies: none.

Immediate external dependencies: FiniteOrderComplex-MathlibFiniteCW, FiniteOrderComplex-MathlibCompactEmbedding (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FinitePosetWeakOrderComplexCW.json), [proof](ResearchProofs/FinitePosetWeakOrderComplexCW.lean), [compilation evidence](evidence/FinitePosetWeakOrderComplexCW-compile.json).

## EquivariantFiniteChainGoodCoverComparison: Equivariant finite chain-good-cover and orbit homotopy comparison

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let X be a Hausdorff paracompact topological space, G a finite group with the discrete topology acting continuously and freely on X, and V a finite partial order with an action of G by order automorphisms. Let U : V -> Set X be an injectively indexed cover by nonempty open sets with g '' U v = U (g smul v), every nonempty finite intersection contractible, and the intersection for a nonempty finite set sigma nonempty exactly when sigma is a chain. Assume U v and g '' U v are disjoint for g != 1. For K equal to the actual barycentric chain-function subtype in the barycentric convention, for ANY topology on K satisfying its exact weak open-set equivalence and ANY continuous G action on K satisfying its coordinate permutation rule, there exists f : ContinuousMap.HomotopyEquiv K X with f (g smul k) = g smul f k. For QK = Quotient (MulAction.orbitRel G K) and QX = Quotient (MulAction.orbitRel G X) with canonical quotient topologies there exists fbar : ContinuousMap.HomotopyEquiv QK QX satisfying fbar [k] = [f k] for every k. These are ordinary homotopy equivalences with an equivariant forward map; do not assume a previously unproved equivariant homotopy inverse. All topology and action choices are universally quantified after their displayed properties, so this result applies to the choices supplied by FinitePosetWeakOrderComplexCW.

[External input: Paris Proposition 2.2, printed pp.376-377; proof steps 1.2, 2.1 and 3.1; actual weak chain realization convention](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison)

### Lean translation

Translation source: portal. The selected result EquivariantFiniteChainGoodCoverComparison has item.article = null. The user's explicit source direction is: 'If no original article statement exists ... translate the Alphabeta Math endpoint.' Accordingly this translates item.portal.statement, sourced at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison, External input (Paris Proposition 2.2, printed pp.376–377), with the selected finite chain-good-cover and actual barycentric realization convention. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none identifies this selected endpoint as a defective statement. The related pdf-unrestricted-finite-cw finding concerns article Remark 3.27 and corrects it to: 'Keep the Salvetti homotopy model in general; assert its finiteness for a finite relative arrangement, in particular in spherical type.' It does not change this finite-poset comparison endpoint. The actual chain-function subtype, closed simplices with their inherited real product topology, and weak open-set equivalence agree with FinitePosetWeakOrderComplexCW. Every topology and coordinate-permutation action satisfying the displayed properties is universally quantified. G has the discrete topology; X is Hausdorff and paracompact; its action is continuous and free. Injective indexing, nonempty open cover members, full union, equivariance, the exact nonempty-chain intersection criterion, contractibility and disjoint nonidentity translates are retained. Both orbit spaces use canonical quotient topologies. The conclusion consists of ordinary homotopy equivalences, an equivariant forward map and the specified quotient square; no equivariant homotopy inverse is assumed. Only the selected endpoint is translated. The type expression elaborated successfully on the specified Lean toolchain with exactly input.imports; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem EquivariantFiniteChainGoodCoverComparison : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (G : Type) [Group G] [Finite G] [MulAction G X]
  (V : Type) [Finite V] [PartialOrder V] [MulAction G V],
  letI : TopologicalSpace G := ⊥;
  ContinuousSMul G X →
  (∀ (g : G) (x : X), g • x = x → g = 1) →
  (∀ (g : G) (v w : V), g • v ≤ g • w ↔ v ≤ w) →
  ∀ U : V → Set X,
    Function.Injective U →
    (∀ v : V, (U v).Nonempty ∧ IsOpen (U v)) →
    Set.iUnion U = Set.univ →
    (∀ (g : G) (v : V), (fun x : X => g • x) '' U v = U (g • v)) →
    let chain : Finset V → Prop := fun σ =>
      ∀ v ∈ σ, ∀ w ∈ σ, v ≤ w ∨ w ≤ v;
    (∀ σ : Finset V, σ.Nonempty →
      let I : Set X := {x : X | ∀ v ∈ σ, x ∈ U v};
      (I.Nonempty ↔ chain σ) ∧ (I.Nonempty → ContractibleSpace I)) →
    (∀ (v : V) (g : G), g ≠ 1 →
      Disjoint (U v) ((fun x : X => g • x) '' U v)) →
    let K : Type := {a : V → Real //
      Set.Finite (Function.support a) ∧
      (∀ v : V, 0 ≤ a v) ∧ finsum a = 1 ∧
      ∀ v w : V, a v ≠ 0 → a w ≠ 0 → v ≤ w ∨ w ≤ v};
    let simplex : Finset V → Type := fun σ =>
      {a : V → Real // (∀ v : V, v ∉ σ → a v = 0) ∧
        (∀ v : V, 0 ≤ a v) ∧ finsum a = 1};
    ∀ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ O : Set K, IsOpen O ↔
        ∀ σ : Finset V, chain σ →
          IsOpen {a : simplex σ | ∃ k : K,
            Subtype.val k = Subtype.val a ∧ k ∈ O}) →
      ∀ actionK : MulAction G K,
        letI : MulAction G K := actionK;
        (∀ (g : G) (k : K) (v : V),
          Subtype.val (g • k) (g • v) = Subtype.val k v) →
        ContinuousSMul G K →
        ∃ f : ContinuousMap.HomotopyEquiv K X,
          (∀ (g : G) (k : K), f (g • k) = g • f k) ∧
          let QK : Type := Quotient (MulAction.orbitRel G K);
          let QX : Type := Quotient (MulAction.orbitRel G X);
          ∃ fbar : ContinuousMap.HomotopyEquiv QK QX,
            ∀ k : K,
              fbar (Quotient.mk (MulAction.orbitRel G K) k) =
                Quotient.mk (MulAction.orbitRel G X) (f k)
```

Immediate internal dependencies: FinitePosetWeakOrderComplexCW.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/EquivariantFiniteChainGoodCoverComparison.json), [proof](ResearchProofs/EquivariantFiniteChainGoodCoverComparison.lean), [compilation evidence](evidence/EquivariantFiniteChainGoodCoverComparison-compile.json).

## FreeFinitePosetRealizationOrbitCW: Finite CW structure on the free finite-group orbit of an actual order realization

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be a finite partial order, G a finite discrete group acting on V by order automorphisms, and let K be the actual barycentric chain-function subtype in the barycentric convention. Give K ANY topology satisfying its specified weak closed-chain-simplex open-set equivalence and ANY continuous action satisfying the barycentric coordinate permutation formula. If the action on K is free, then for QK = Quotient (MulAction.orbitRel G K) with its canonical quotient topology, there exists cQK : Topology.CWComplex (Set.univ : Set QK) and, for this same cQK, Topology.CWComplex.Finite (Set.univ : Set QK). Cells are indexed by G orbits of nonempty chains; characteristic maps are closed chain-simplex maps composed with the orbit projection. Prove the needed disk-interior injectivity and attachment/topology assertions; do not assume the quotient is an abstract simplicial complex or regular CW complex. Include V empty. Freeness may be obtained in the parent from the actual equivariant map into the free complement, using the compiled local free_of_equivariant block.

[Proof steps 4.1-8.1: chain stabilizers, Hausdorff orbit topology, disk attachments, characteristic maps and weak topology](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison)

### Lean translation

Translation source: portal. FreeFinitePosetRealizationOrbitCW has no original article statement (item.article is null). The user explicitly directs the portal for such items and says: “Treat the report as the original statement for new results.” The selected endpoint is item.portal.statement, from https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-finite-orbit-comparison, locator “Proof steps 4.1-8.1: chain stabilizers, Hausdorff orbit topology, disk attachments, characteristic maps and weak topology”. Checked all ten findings in the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none identifies this selected statement as defective. The topology and coordinate-compatible continuous action on the actual chain-function subtype are universally quantified. The orbit topology is explicitly the canonical coinduced topology. Finiteness and characteristic maps refer to the same CW structure. The representative condition indexes its n-cells by exactly the G-orbits of chains with n+1 vertices. Each characteristic map is the orbit projection of a closed-simplex parametrization carrying the open disk precisely to points with full chain support; boundary identifications are allowed. Empty V is included. This translates the selected endpoint without translating individual argument steps or adding a freeness supplier as an assumption. The type elaborates with exactly input.imports on the specified Lean toolchain. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FreeFinitePosetRealizationOrbitCW : ∀ (V : Type) [Finite V] [PartialOrder V]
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
  ∀ tK : TopologicalSpace K,
    letI : TopologicalSpace K := tK;
    (∀ U : Set K, IsOpen U ↔
      ∀ σ : Finset V, chain σ →
        IsOpen {a : simplex σ | ∃ k : K,
          Subtype.val k = Subtype.val a ∧ k ∈ U}) →
    ∀ actionK : MulAction G K,
      letI : MulAction G K := actionK;
      (∀ (g : G) (a : K) (v : V),
        Subtype.val (g • a) (g • v) = Subtype.val a v) →
      ContinuousSMul G K →
      (∀ (g : G) (a : K), g • a = a → g = 1) →
      let QK : Type := Quotient (MulAction.orbitRel G K);
      let q : K → QK := Quotient.mk (MulAction.orbitRel G K);
      letI : TopologicalSpace QK := TopologicalSpace.coinduced q tK;
      ∃ cQK : Topology.CWComplex (Set.univ : Set QK),
        letI : Topology.CWComplex (Set.univ : Set QK) := cQK;
        Topology.CWComplex.Finite (Set.univ : Set QK) ∧
        ∃ rep : ∀ n : Nat,
            Topology.CWComplex.cell (Set.univ : Set QK) n →
            {σ : Finset V // chain σ ∧ Finset.card σ = n + 1},
          (∀ (n : Nat) (σ : Finset V), chain σ → Finset.card σ = n + 1 →
            ∃! i : Topology.CWComplex.cell (Set.univ : Set QK) n,
              ∃ g : G, (↑(Subtype.val (rep n i)) : Set V) =
                (fun v : V => g • v) '' (↑σ : Set V)) ∧
          ∀ (n : Nat) (i : Topology.CWComplex.cell (Set.univ : Set QK) n),
            ∃ h : {x : Fin n → Real //
                  x ∈ Metric.closedBall (0 : Fin n → Real) 1} ≃ₜ
                simplex (Subtype.val (rep n i)),
              (∀ x : {x : Fin n → Real //
                    x ∈ Metric.closedBall (0 : Fin n → Real) 1},
                Subtype.val x ∈ Metric.ball (0 : Fin n → Real) 1 ↔
                  Function.support (Subtype.val (h x)) =
                    (↑(Subtype.val (rep n i)) : Set V)) ∧
              ∀ x : {x : Fin n → Real //
                    x ∈ Metric.closedBall (0 : Fin n → Real) 1},
                ∃ k : K, Subtype.val k = Subtype.val (h x) ∧
                  Topology.CWComplex.map (C := (Set.univ : Set QK))
                    n i (Subtype.val x) = q k
```

Immediate internal dependencies: FinitePosetWeakOrderComplexCW.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FreeFinitePosetRealizationOrbitCW.json), [proof](ResearchProofs/FreeFinitePosetRealizationOrbitCW.lean), [compilation evidence](evidence/FreeFinitePosetRealizationOrbitCW-compile.json).

## LogarithmicSingularDegreeSpanning: Brieskorn logarithmic generation in each singular cohomology degree

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be a finite-dimensional complex normed vector space, A a finite SET of complex linear submodules H with finrank_C(V/H)=1, and alpha_H continuous complex-linear forms with kernel H. Let M={z:V | for every H in A, z is not in H}. Use EXACTLY the accepted BrieskornSingularGenerationRelations real-standard-simplex continuous singular cochains, alternating differential, cocycles Z, boundaries, and front/back Alexander-Whitney cup, including the accepted vertex order. Quantify over EVERY complex-algebra singular cup model (B,cl) with exactly the accepted hypotheses: ker(cl_n)=boundaries_n, internal direct sum of the ranges, the constant-one cocycle representing 1, the specified cup-representative multiplication law, and a GradedAlgebra on the ranges. Quantify over EVERY omega:A->Z^1 with exactly the accepted universal continuous logarithm-lift characterization and normalization 2*pi*i. Put lambda_H=cl_1(omega_H). No real-defined, essential, nonempty-arrangement, positive-dimensional, finite-Coxeter, or additional commutativity hypothesis is imposed. Empty A and zero-dimensional V remain included whenever the hypotheses hold. For every n:Nat, range(cl_n) equals span_C {b:B | there exists hs:List A with hs.length=n and b=(hs.map lambda).prod}. Products retain the order of hs, and the product of the empty list is 1. This is the substantive logarithmic generation theorem, independent of construction of an exterior-algebra homomorphism or calculation of its kernel. The exact candidate interface LogarithmicSingularDegreeSpanningStatement is elaborated without axioms in /tmp/lean-agent-i3cNb4/PrerequisiteEndpoints.lean. Its proposition is not asserted proved. The conditional integration theorem in /tmp/lean-agent-i3cNb4/ConditionalEndpoint.lean proves that this input and LogarithmicSingularDependentRelations suffice for the unchanged parent endpoint.

[Proof-phase standalone missing classical input for Research insight 01, Numbered argument 2, D-os-comparison; logarithmic generation part of the Orlik-Solomon section 5 Theorem 5.2 invoked there, printed p.185. This is not a further page-level new result.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. LogarithmicSingularDegreeSpanning has item.article = null, so there is no original article statement for this selected result. The user explicitly directs the portal endpoint for results absent from the article. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered argument 2, D-os-comparison; the selected standalone prerequisite is the degreewise logarithmic generation input attributed there to Orlik–Solomon, section 5, Theorem 5.2, printed p.185. Checked all ten findings in the available local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this exact endpoint, so no defect correction is invoked. The type preserves the accepted BrieskornSingularGenerationRelations real-standard-simplex cochains, alternating differential, cocycles, boundaries, vertex order, front/back Alexander–Whitney cup, all five model hypotheses, and universal logarithm-lift characterization normalized by 2*pi*i. It quantifies over every such model and cocycle family. Empty arrangements and zero-dimensional ambient spaces are included. Products follow list order, and the empty product is 1. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem LogarithmicSingularDegreeSpanning : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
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
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (ContinuousMap.comp σ (face n i)) + b (ContinuousMap.comp σ (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (ContinuousMap.comp σ (face n i))))) = a * _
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
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
  (∀ (H : A) (σ : simplex 1),
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
      (ω H).val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)) →
  let lambda : A → B := fun H => cl 1 (ω H);
  ∀ n : Nat, LinearMap.range (cl n) =
    Submodule.span Complex {b : B | ∃ hs : List A,
      List.length hs = n ∧ b = List.prod (List.map lambda hs)}
```

Immediate internal dependencies: SingularComplexCupAlgebra, NormalizedLogarithmicSingularCocycles.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/LogarithmicSingularDegreeSpanning.json), [proof](ResearchProofs/LogarithmicSingularDegreeSpanning.lean), [compilation evidence](evidence/LogarithmicSingularDegreeSpanning-compile.json).

## LogarithmicSingularDependentRelations: Dependent logarithmic boundary classes vanish in continuous singular cohomology

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let V be a finite-dimensional complex normed vector space, A a finite SET of complex linear submodules H with finrank_C(V/H)=1, and alpha_H continuous complex-linear forms with kernel H. Let M={z:V | for every H in A, z is not in H}. Use EXACTLY the accepted BrieskornSingularGenerationRelations real-standard-simplex continuous singular cochains, alternating differential, cocycles Z, boundaries, and front/back Alexander-Whitney cup, including the accepted vertex order. Quantify over EVERY complex-algebra singular cup model (B,cl) with exactly the accepted hypotheses: ker(cl_n)=boundaries_n, internal direct sum of the ranges, the constant-one cocycle representing 1, the specified cup-representative multiplication law, and a GradedAlgebra on the ranges. Quantify over EVERY omega:A->Z^1 with exactly the accepted universal continuous logarithm-lift characterization and normalization 2*pi*i. Put lambda_H=cl_1(omega_H). No real-defined, essential, nonempty-arrangement, positive-dimensional, finite-Coxeter, or additional commutativity hypothesis is imposed. Empty A and zero-dimensional V remain included whenever the hypotheses hold. For every hs:List A, including repetitions, assume finrank_C(V/(iInf over positions i:Fin hs.length of (hs.get i).val)) < hs.length. Then sum over i:Fin hs.length of ((-1:C)^i.val) scalar-multiplied by ((hs.eraseIdx i.val).map lambda).prod is zero in B. The intersection of the empty family is top. This is the substantive dependent-boundary vanishing theorem in the prescribed actual singular cup model; it does not assert that the relations generate all relations. No exterior-algebra homomorphism, generation theorem, Orlik-Solomon comparison endpoint, or NBC independence is assumed. The exact candidate interface LogarithmicSingularDependentRelationsStatement is elaborated without axioms in /tmp/lean-agent-i3cNb4/PrerequisiteEndpoints.lean. Its proposition is not asserted proved. A circuit proof must also justify the extension to all ordered lists and repetitions. The conditional integration theorem in /tmp/lean-agent-i3cNb4/ConditionalEndpoint.lean transports precisely this sum through the constructed algebra homomorphism.

[Proof-phase standalone missing classical input for Research insight 01, Numbered argument 2, D-os-comparison; dependent logarithmic relation-vanishing component of the Orlik-Solomon section 5 Theorem 5.2 invoked there, printed p.185. This is not a further page-level new result.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. LogarithmicSingularDependentRelations has item.article = null, so no original article statement exists. The user explicitly directs portal endpoints for items absent from the article: “Treat the report as the original statement for new results” and “For a result not stated in the article set item.article to null”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Numbered argument 2, D-os-comparison; the selected proof-phase standalone prerequisite is the dependent logarithmic relation-vanishing component attributed there to Orlik–Solomon section 5, Theorem 5.2, printed p.185. Checked all ten findings in the available local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this selected statement; no report correction is invoked. The type reproduces the accepted BrieskornSingularGenerationRelations real-standard-simplex cochains, alternating differential, cocycles, boundaries, ordered front/back Alexander–Whitney cup, universal cup-model hypotheses, and universal normalized logarithm-lift characterization. It concludes precisely the alternating sum of ordered products after deletion for every dependent list, including repetitions. Empty arrangements, zero-dimensional ambient spaces, and the empty-family intersection equal to top remain included. No generation, exterior-algebra map, comparison theorem, NBC independence, or additional commutativity hypothesis is assumed. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem LogarithmicSingularDependentRelations : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
let C := fun n : Nat => simplex n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map (Fin.succAbove i),
    Convexity.StdSimplex.continuous_map Real (Fin.succAbove i)⟩;
let d : (n : Nat) → C n →ₗ[Complex] C (n + 1) := fun n =>
  { toFun := fun c σ => Finset.sum Finset.univ
      (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * c (ContinuousMap.comp σ (face n i)))
    map_add' := by
      intro c b
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (ContinuousMap.comp σ (face n i)) + b (ContinuousMap.comp σ (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (ContinuousMap.comp σ (face n i))))) = a * _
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
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
  (∀ (H : A) (σ : simplex 1),
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
      (ω H).val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)) →
  let lambda : A → B := fun H => cl 1 (ω H);
  ∀ hs : List A, dependent hs →
    (Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
      ((-1 : Complex) ^ i.val) •
      List.prod (List.map lambda (List.eraseIdx hs i.val)))) = 0
```

Immediate internal dependencies: SingularComplexCupAlgebra, NormalizedLogarithmicSingularCocycles.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/LogarithmicSingularDependentRelations.json), [proof](ResearchProofs/LogarithmicSingularDependentRelations.lean), [compilation evidence](evidence/LogarithmicSingularDependentRelations-compile.json).

## AsphericalSingularFundamentalNerveBoundaryLifting: Boundary extension for the singular fundamental-groupoid nerve map of an aspherical CW space

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let B be an aspherical based space with an actual CW structure. Any simplicial map from singular B to the nerve of its topological fundamental groupoid which sends zero-simplices to their evaluated points and one-simplices to their actual oriented affine-edge path classes has the right lifting property against every simplicial boundary inclusion. Thus every compatible pair a : boundary[n] -> singular B and beta : Delta[n] -> nerve(FundamentalGroupoid B) has a filler sigma with both literal equalities boundary[n].iota >> sigma = a and sigma >> eta = beta. The affine edge is parametrized by barycentric coordinates (1-t,t). This is a standalone topological boundary-extension supplier, not a cohomology or group-nerve comparison assumption. Exact proposed Lean endpoint, checked to elaborate with the prescribed imports:

let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let piNerve := fun (B : TopCat.{0}) => CategoryTheory.nerve (FundamentalGroupoid B);
let affineEdge := fun (B : TopCat.{0})
    (s : (singular B).obj (Opposite.op (SimplexCategory.mk 1))) =>
  ({ toFun := fun t => B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s
        (Convexity.StdSimplex.homeomorphI.symm t)
     continuous_toFun := (B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s).continuous.comp
        Convexity.StdSimplex.homeomorphI.symm.continuous
     source' := by simp
     target' := by simp } :
    Path ((B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s) (.single 0))
      ((B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s) (.single 1)));
∀ (B : TopCat.{0}) (b : B), TauCeti.IsAspherical B b →
  Topology.CWComplex (Set.univ : Set B) →
  ∀ eta : CategoryTheory.NatTrans (singular B) (piNerve B),
    ((∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 0)),
        eta.app (Opposite.op (SimplexCategory.mk 0)) s =
          CategoryTheory.ComposableArrows.mk₀
            (FundamentalGroupoid.mk
              (B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0)) s (.single 0)))) ∧
      (∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 1)),
        eta.app (Opposite.op (SimplexCategory.mk 1)) s =
          CategoryTheory.ComposableArrows.mk₁
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (affineEdge B s))))) →
    ∀ n : Nat, CategoryTheory.HasLiftingProperty (SSet.boundary n).ι eta

Verification: EndpointCheck.lean compiles and proves by rfl that this expression equals AsphericalEta.AsphericalEtaBoundaryLifting. Its proof remains missing. Conditional integration in Integration.lean compiles and reproduces the accepted parent endpoint verbatim; no parent proof is claimed before this supplier is proved.

[Research insight 01, Argument and next steps, numbered step 1 and D-group-cohomology. Substantial standalone topological comparison supplier; not an extra item for a numbered proof step.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected result AsphericalSingularFundamentalNerveBoundaryLifting has item.article = null, so no original article statement exists for this endpoint. The user explicitly directs the portal endpoint for new results: 'Treat the report as the original statement for new results'. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 01, Argument and next steps, numbered step 1 and D-group-cohomology; exact selected endpoint: item.portal.statement. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None concerns this boundary-extension statement, so no statement correction is invoked. The type preserves the based asphericity hypothesis, actual CW structure, both vertex and oriented affine-edge conditions on the arbitrary simplicial map, and the right lifting property against every boundary inclusion, including degree zero. The edge uses homeomorphI.symm, with barycentric coordinates (1-t,t). HasLiftingProperty asserts fillers satisfying both required literal composition equalities. The type elaborated successfully with exactly input.imports and autoImplicit disabled; no proof of the theorem is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AsphericalSingularFundamentalNerveBoundaryLifting : let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let piNerve := fun (B : TopCat.{0}) => CategoryTheory.nerve (FundamentalGroupoid B);
let affineEdge := fun (B : TopCat.{0})
    (s : (singular B).obj (Opposite.op (SimplexCategory.mk 1))) =>
  ({ toFun := fun t => TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 1)) s
        (Convexity.StdSimplex.homeomorphI.symm t)
     continuous_toFun := (TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 1)) s).continuous.comp
        Convexity.StdSimplex.homeomorphI.symm.continuous
     source' := by simp
     target' := by simp } :
    Path ((TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 1)) s) (Convexity.StdSimplex.single 0))
      ((TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 1)) s) (Convexity.StdSimplex.single 1)));
∀ (B : TopCat.{0}) (b : B), TauCeti.IsAspherical B b →
  Topology.CWComplex (Set.univ : Set B) →
  ∀ eta : CategoryTheory.NatTrans (singular B) (piNerve B),
    ((∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 0)),
        eta.app (Opposite.op (SimplexCategory.mk 0)) s =
          CategoryTheory.ComposableArrows.mk₀
            (FundamentalGroupoid.mk
              (TopCat.toSSetObjEquiv B (Opposite.op (SimplexCategory.mk 0)) s (Convexity.StdSimplex.single 0)))) ∧
      (∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 1)),
        eta.app (Opposite.op (SimplexCategory.mk 1)) s =
          CategoryTheory.ComposableArrows.mk₁
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (affineEdge B s))))) →
    ∀ n : Nat, CategoryTheory.HasLiftingProperty (SSet.boundary n).ι eta
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AsphericalSingularFundamentalNerveBoundaryLifting.json), [proof](ResearchProofs/AsphericalSingularFundamentalNerveBoundaryLifting.lean), [compilation evidence](evidence/AsphericalSingularFundamentalNerveBoundaryLifting-compile.json).

## AffineSliceEuclideanSimplex: Canonical affine slice metric, simplex and local reflection action

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite, M its connected canonical Coxeter matrix, V=S →₀ Real, D=ArtinNormalisers.Theorem18.Dual S, B=M.geometricForm, and α_s=Finsupp.single s 1. Assume B is positive semidefinite of corank one, δ_s>0 for every s, and ker B=span Real {δ}. Put E={f:D // f δ=1}, F=EuclideanSpace Real (Fin (Nat.card S-1)), H_s={f:E | f.val α_s=0}, A={f:E | ∀s,0<f.val α_s}, C={f:E | ∀s,0≤f.val α_s}. There exist act:W→*Equiv.Perm E, j:AffineMap Real D F, e:Homeomorph E F, normal:S→F and vertex:S→E with all of the following local slice conclusions. The action agrees exactly with Theorem18.dualAction on underlying functionals and is injective; e f=j f.val; inner (j.linear (B x)) (j.linear (B y))=B x y; every act w is transported by e to an affine isometry. The normal is j.linear (B α_s), its Gram matrix is B(α_s,α_t), and e(act(simple s)f)=e f-(2*f.val α_s)•normal s. A generator fixes f iff f∈H_s. Its translated walls are exactly {f:E | f.val (geometricRepresentation w α_s)=0}. The affine relation Σ_s δ_s*f.val α_s=1 holds, in precisely the Finsupp.sum form of the accepted parent. The vertex values are (vertex s).val α_t=if t=s then (δ_s)⁻¹ else 0; vertex s is the unique slice functional vanishing on all α_t with t≠s. The Euclidean vertex family is affinely independent, e''C is its convex hull, and e''(C∩H_s) is the convex hull of the other vertices. Moreover closure A=C, interior C=A, A is nonempty and C is compact. Every point of A has trivial stabilizer, distinct act-translates of A are disjoint, and act w '' C ∩ C={f∈C | ∀s∈support w, f.val α_s=0}, where support w={s | ∀J:Set S, w∈ArtinNormalisers.Artin.coxeterParabolic M J → s∈J}. Also expose the signed-distance identity of this Euclidean construction: there exist b:S→Real such that for every f:E and s:S, inner (e f) (normal s)-b s=f.val α_s. This last identity identifies the actual labelled halfspaces and is needed for applying the separate simplex similarity theorem. No coverage, properness, affine classification or crystallographic realization is a premise or conclusion of this supplier.

[Statement (1)–(5); proof 1.1–4.2; signed coordinate metric identity is exposed from proof 3.1–4.1, as used by parent proof 1.2–1.3](https://alphabetamath.cc/item/lem-cg-affine-slice-simplex-and-wall-reflections)

### Lean translation

Translation source: portal. AffineSliceEuclideanSimplex has item.article = null: no original article statement exists for this endpoint. The user explicitly directs “Treat the report as the original statement for new results”. The selected source is https://alphabetamath.cc/item/lem-cg-affine-slice-simplex-and-wall-reflections, Statement (1)–(5), with the signed-distance identity explicitly required by item.portal.statement and exposed in the source Euclidean construction (3.1–4.1). Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none of its ten findings concerns this result, so no defect correction is invoked. Finite S means finite rank, without assuming finite W. The canonical CoxeterMatrix.geometricForm uses label 0 for infinity, with entry −1 there. Connectedness includes nonemptiness and edge-path connectedness for distinct indices i,j with M i j ≠ 2. The slice has the inherited dual-coordinate topology. The affine map j and its pairing identity fix the metric dual to the radical-quotient form; the action agrees with the existing contragredient dual action. The affine relation retains exactly the accepted parent’s Finsupp.sum expression. Support is defined by membership in every standard parabolic. The coordinate vertices, their uniqueness, affine independence, the simplex and all its facets, closure and interior, compactness, faithful affine-isometric action, walls, reflection formula, stabilizers, chamber disjointness and closed-chamber intersections are all retained. The constants b give the actual labelled signed-distance coordinates. Coverage, properness, affine classification and crystallographic realization are neither assumptions nor conclusions. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffineSliceEuclideanSimplex : (S : Type) → [Finite S] → (M : CoxeterMatrix S) →
letI : DecidableEq S := Classical.typeDecidableEq S;
let V := Finsupp S Real;
let D := ArtinNormalisers.Theorem18.Dual S;
let B := CoxeterMatrix.geometricForm M;
let W := CoxeterMatrix.Group M;
let α : S → V := fun s => Finsupp.single s 1;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ x : V, 0 ≤ B x x) →
Module.finrank Real (LinearMap.ker B) = 1 →
(δ : V) → (∀ s : S, 0 < δ s) →
LinearMap.ker B = Submodule.span Real ({δ} : Set V) →
let E := {f : D // f δ = 1};
let F := EuclideanSpace Real (Fin (Nat.card S - 1));
let H : S → Set E := fun s => {f | f.val (α s) = 0};
let A : Set E := {f | ∀ s : S, 0 < f.val (α s)};
let C : Set E := {f | ∀ s : S, 0 ≤ f.val (α s)};
let support : W → Set S := fun w =>
  {s | ∀ J : Set S, w ∈ ArtinNormalisers.Artin.coxeterParabolic M J → s ∈ J};
∃ (act : MonoidHom W (Equiv.Perm E))
  (j : AffineMap Real D F) (e : Homeomorph E F)
  (normal : S → F) (vertex : S → E),
  (∀ (w : W) (f : E),
    (act w f).val = ArtinNormalisers.Theorem18.dualAction M w f.val) ∧
  Function.Injective act ∧
  (∀ f : E, e f = j f.val) ∧
  (∀ x y : V,
    Inner.inner Real (j.linear (B x)) (j.linear (B y)) = B x y) ∧
  (∀ w : W, ∃ g : AffineIsometryEquiv Real F F,
    ∀ f : E, e (act w f) = g (e f)) ∧
  (∀ s : S, normal s = j.linear (B (α s))) ∧
  (∀ s t : S, Inner.inner Real (normal s) (normal t) = B (α s) (α t)) ∧
  (∀ (s : S) (f : E),
    e (act (CoxeterMatrix.simple M s) f) =
      e f - (2 * f.val (α s)) • normal s) ∧
  (∀ (s : S) (f : E), act (CoxeterMatrix.simple M s) f = f ↔ f ∈ H s) ∧
  (∀ (w : W) (s : S),
    Set.image (act w) (H s) =
      {f : E | f.val
        (CoxeterSystem.geometricRepresentation (CoxeterMatrix.toCoxeterSystem M) w (α s)) = 0}) ∧
  (∀ f : E, Finsupp.sum δ (fun s a => a * f.val (α s)) = 1) ∧
  (∀ s t : S, (vertex s).val (α t) = if t = s then (δ s)⁻¹ else 0) ∧
  (∀ s : S, ∃! f : E, ∀ t : S, t ≠ s → f.val (α t) = 0) ∧
  AffineIndependent Real (fun s : S => e (vertex s)) ∧
  Set.image e C = convexHull Real (Set.range (fun s : S => e (vertex s))) ∧
  (∀ s : S, Set.image e (C ∩ H s) =
    convexHull Real (Set.range (fun t : {t : S // t ≠ s} => e (vertex t.val)))) ∧
  closure A = C ∧ interior C = A ∧ Set.Nonempty A ∧ IsCompact C ∧
  (∀ (w : W) (f : E), f ∈ A → act w f = f → w = 1) ∧
  (∀ w u : W, w ≠ u →
    Disjoint (Set.image (act w) A) (Set.image (act u) A)) ∧
  (∀ w : W, Set.image (act w) C ∩ C =
    {f : E | f ∈ C ∧ ∀ s : S, s ∈ support w → f.val (α s) = 0}) ∧
  (∀ w : W, Set.Nonempty (interior (Set.image (act w) C ∩ C)) → w = 1) ∧
  (∃ b : S → Real, ∀ (f : E) (s : S),
    Inner.inner Real (e f) (normal s) - b s = f.val (α s))
```

Immediate internal dependencies: AffinePositiveRadical.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffineSliceEuclideanSimplex.json), [proof](ResearchProofs/AffineSliceEuclideanSimplex.lean), [compilation evidence](evidence/AffineSliceEuclideanSimplex-compile.json).

## AffineCrystallographicAlcoveModel: Crystallographic based alcove with a prescribed connected affine Coxeter Gram matrix

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S be finite and let M:CoxeterMatrix S have nonempty connected diagram (edges i≠j with M i j≠2). Assume its canonical real geometric form B on V=S→₀Real is positive semidefinite of corank one. In F=EuclideanSpace Real (Fin (Nat.card S-1)) there exist a finite nonempty root set Φ, s₀:S, a basis β:Module.Basis {s:S // s≠s₀} Real F, and θ:F with the following properties. Zero is not in Φ and span Real Φ=⊤. Φ is closed under b↦b-(2*inner b a/inner a a)•a for a∈Φ; these pairings are integers for all a,b∈Φ; if b=c•a with a,b∈Φ, then c=1 or c=-1. Any two roots are joined by a ReflTransGen chain of nonorthogonal roots. Every β_i belongs to Φ. Define positive x by existence of a finitely supported integer coefficient family c on {s // s≠s₀}, all c_i≥0, with x=Σ_i(c_i:Real)•β_i. Then θ∈Φ, positive θ, every a∈Φ has positive a or positive(-a), and every positive a∈Φ has positive(θ-a). Define coroot a=(2/inner a a)•a and reflection a k x=x-(inner x a-(k:Real))•coroot a. For each s let r_s be the actual permutation x↦reflection θ 1 x if s=s₀, and x↦reflection (β ⟨s,hs⟩) 0 x otherwise. Then orderOf(r_s*r_t)=M s t for all s,t, including the infinity convention M s t=0. Set u_s=-(norm θ)⁻¹•θ for s=s₀ and u_s=(norm (β ⟨s,hs⟩))⁻¹•β ⟨s,hs⟩ otherwise. Their Gram matrix is exactly B(α_s,α_t), with α_s=Finsupp.single s 1. This is an existence theorem for the matching crystallographic based affine alcove; no affine Weyl presentation, tiling, or canonical slice comparison is assumed. Include the rank-one infinite-dihedral case.

[Statement (1), (2), (4); existence for the raw affine form hypotheses uses lem-cg-affine-diagram-enumeration, proof 1.1–6.1; parent proof 1.1 and 1.3](https://alphabetamath.cc/item/lem-cg-affine-type-crystallographic-alcove-diagrams)

### Lean translation

Translation source: portal. AffineCrystallographicAlcoveModel has item.article = null, so no original article statement exists for this selected result. The user explicitly directs: “If no original article statement exists ... translate the Alphabeta Math endpoint” and “Treat the report as the original statement for new results”. The selected endpoint is item.portal.statement at https://alphabetamath.cc/item/lem-cg-affine-type-crystallographic-alcove-diagrams, locator “Statement (1), (2), (4)”, with existence under the raw affine-form hypotheses attributed to lem-cg-affine-diagram-enumeration. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none identifies this endpoint as a defective statement, so no defect correction is invoked. The type uses the canonical CoxeterMatrix.geometricForm, radical dimension one, and diagram edges between distinct indices with label different from 2. All root-system, basis, positivity, highest-root, reflection-order and normalized Gram conclusions belong to the same existential witnesses. Nonorthogonal chains stay inside the root set. The permutations are required to equal the stated affine reflections pointwise. Coxeter entry 0 and orderOf 0 express infinite order. No lower bound excluding the rank-one infinite-dihedral case is added. Finite S does not assert finite Coxeter group. No presentation, tiling or slice-comparison conclusion or hypothesis is added. Only the selected endpoint is translated. The type expression elaborated successfully with exactly input.imports and autoImplicit disabled; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem AffineCrystallographicAlcoveModel : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
let V := Finsupp S Real;
let B := CoxeterMatrix.geometricForm M;
(Nonempty S ∧ ∀ s t : S,
  Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t) →
(∀ v : V, 0 ≤ B v v) →
Module.finrank Real (LinearMap.ker B) = 1 →
let F := EuclideanSpace Real (Fin (Nat.card S - 1));
∃ Φ : Set F, Set.Finite Φ ∧ Set.Nonempty Φ ∧
∃ (s₀ : S) (β : Module.Basis {s : S // s ≠ s₀} Real F) (θ : F),
  (0 : F) ∉ Φ ∧
  Submodule.span Real Φ = ⊤ ∧
  (∀ a ∈ Φ, ∀ b ∈ Φ,
    b - (2 * Inner.inner Real b a / Inner.inner Real a a) • a ∈ Φ) ∧
  (∀ a ∈ Φ, ∀ b ∈ Φ, ∃ z : Int,
    2 * Inner.inner Real b a / Inner.inner Real a a = (z : Real)) ∧
  (∀ a ∈ Φ, ∀ b ∈ Φ, ∀ c : Real,
    b = c • a → c = 1 ∨ c = -1) ∧
  (∀ a b : Φ,
    Relation.ReflTransGen
      (fun x y : Φ => Inner.inner Real (Subtype.val x) (Subtype.val y) ≠ 0) a b) ∧
  (∀ i : {s : S // s ≠ s₀}, β i ∈ Φ) ∧
  let positive : F → Prop := fun x =>
    ∃ c : Finsupp {s : S // s ≠ s₀} Int,
      (∀ i : {s : S // s ≠ s₀}, 0 ≤ c i) ∧
      x = Finsupp.sum c (fun i z => (z : Real) • β i);
  θ ∈ Φ ∧ positive θ ∧
  (∀ a ∈ Φ, positive a ∨ positive (-a)) ∧
  (∀ a ∈ Φ, positive a → positive (θ - a)) ∧
  let coroot : F → F := fun a => (2 / Inner.inner Real a a) • a;
  let reflection : F → Int → F → F := fun a k x =>
    x - (Inner.inner Real x a - (k : Real)) • coroot a;
  letI : DecidableEq S := Classical.decEq S;
  ∃ r : S → Equiv.Perm F,
    (∀ (s : S) (x : F),
      r s x = if h : s = s₀ then reflection θ 1 x
        else reflection (β ⟨s, h⟩) 0 x) ∧
    (∀ s t : S, orderOf (r s * r t) = M s t) ∧
    let u : S → F := fun s =>
      if h : s = s₀ then -(Norm.norm θ)⁻¹ • θ
      else (Norm.norm (β ⟨s, h⟩))⁻¹ • β ⟨s, h⟩;
    ∀ s t : S,
      Inner.inner Real (u s) (u t) =
        B (Finsupp.single s 1) (Finsupp.single t 1)
```

Immediate internal dependencies: AffinePositiveRadical.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/AffineCrystallographicAlcoveModel.json), [proof](ResearchProofs/AffineCrystallographicAlcoveModel.lean), [compilation evidence](evidence/AffineCrystallographicAlcoveModel-compile.json).

## CrystallographicAffineAlcoveGeometry: Affine Weyl presentation, lattice decomposition, proper alcove tiling and separating-wall length

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let F be a finite-dimensional real Euclidean vector space of positive dimension. Suppose a finite nonempty spanning reduced crystallographic root set Φ⊂F is given, irreducible by chains of nonorthogonal roots, together with a simple basis β:I→F whose roots have one sign of integral coordinates and a highest root θ dominating every positive root in the nonnegative integer root cone. Let S be finite with distinguished s₀ and identify I={s:S // s≠s₀}. Write coroot a=(2/inner a a)•a, reflection a k x=x-(inner x a-(k:Real))•coroot a, and let r_s be reflection θ 1 when s=s₀ and reflection β_s 0 otherwise, as actual permutations. Let Wfin be the subgroup of Equiv.Perm F algebraically generated by all reflection a 0 with a∈Φ, Wa that generated by all reflection a k with a∈Φ and k:Int, and Q the AddSubgroup algebraically generated by the coroots. Define ℓ_s(x)=1-inner x θ when s=s₀ and inner x β_s otherwise; H_s={x | ℓ_s(x)=0}, AΦ={x | ∀s,0<ℓ_s(x)}, CΦ={x | ∀s,0≤ℓ_s(x)}. Then Wfin is finite, and g∈Wa iff there exists a unique (q,u):Q×Wfin such that ∀x,g x=q.val+u.val x. CΦ is a compact full-dimensional simplex, closure AΦ=CΦ and interior CΦ=AΦ, its distinct facets are CΦ∩H_s with unit inward normals -θ/‖θ‖ and β_s/‖β_s‖. AΦ is nonempty. Whenever M:CoxeterMatrix S satisfies orderOf(r_s*r_t)=M s t, there exists ψ:MulEquiv M.Group Wa with (ψ(simple M s)).val=r_s. The Wa-translates of CΦ cover F; CΦ meets every Wa-orbit in exactly one point; Wa acts simply transitively on open alcoves. For every compact K⊂F, {g:Wa | (g.val''K∩K).Nonempty} is finite. The affine-root wall family { {x | inner x a=(k:Real)} | a∈Φ,k:Int } is precisely {g.val''H_s | g:Wa,s:S}. For its complement O, connectedComponentIn O x=g.val''AΦ whenever x∈g.val''AΦ. For every w:M.Group the set Sep(w) of distinct translated facet walls separating AΦ and (ψ w).val''AΦ is finite and Nat.card {L:Set F // L∈Sep(w)}=CoxeterSystem.length M.toCoxeterSystem w. Define separation exactly by the two strict sign alternatives: L=v.val''H_s, and either ℓ_s(v.val⁻¹ x)>0 on all of AΦ and <0 on all of (ψ w).val''AΦ, or the reversed inequalities. Quantify over actual wall sets, not wall presentations, so coinciding hyperplanes are counted once. All conclusions concern the actual permutations and inherited Euclidean topology, with no assumed Coxeter presentation, covering, properness, or alcove transitivity. The coroot lattice is algebraic AddSubgroup.closure, not topological closure.

[Statement (1)–(3), proof 1.1–5.1; decomposition/local finiteness from lem-cg-affine-reflection-identities-and-local-finiteness (3)–(4); compact tiling and properness in parent proof 2.1 and 3.2](https://alphabetamath.cc/item/thm-cg-affine-alcove-transitivity-presentation-and-length)

### Lean translation

Translation source: portal. CrystallographicAffineAlcoveGeometry has item.article = null: no original article statement is selected for this prerequisite. The explicit user direction is: “If no original article statement exists ... translate the Alphabeta Math endpoint”. The selected endpoint is item.portal.statement, attributed to https://alphabetamath.cc/item/thm-cg-affine-alcove-transitivity-presentation-and-length, Statement (1)–(3), with the lattice decomposition from https://alphabetamath.cc/item/lem-cg-affine-reflection-identities-and-local-finiteness, Statement (3)–(4), and the fundamental-simplex and tiling conclusions specified in the selected endpoint. Its report context is Research question 01, immediate dependencies, at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions. Checked the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this exact endpoint, so no defect correction is invoked. The selected scope is the positive-dimensional irreducible crystallographic case, with finite rank and no assumed finiteness of the affine Coxeter group. The root-system axioms, simple basis, sign-integral root expansions, and highest-root dominance are explicit hypotheses. Wfin and Wa are algebraic subgroup closures of actual permutations with exactly the prescribed reflection formulas; Q is algebraic AddSubgroup.closure. The existential facet permutations r are constrained pointwise to those formulas, and no action, presentation, covering, properness, or transitivity is assumed. An affinely independent spanning vertex family, its convex hull, and the opposite-vertex facet equalities specify the full-dimensional simplex and every distinct facet. The specified unit normals satisfy the inward affine-functional identity. Alcoves are connected components of the complement of the actual affine-root walls in the inherited Euclidean topology. The separating set uses both strict-sign alternatives and contains actual wall subsets, so coincident wall presentations count once. Intended declaration name: CrystallographicAffineAlcoveGeometry. The type expression was checked with the configured Lean 4.36.0-rc2 toolchain and all four configured imports; no theorem proof is supplied. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem CrystallographicAffineAlcoveGeometry : ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace Real F]
  [FiniteDimensional Real F],
  0 < Module.finrank Real F →
  ∀ (Φ : Set F),
  Set.Finite Φ → Set.Nonempty Φ → (0 : F) ∉ Φ →
  Submodule.span Real Φ = ⊤ →
  (∀ a b : F, a ∈ Φ → b ∈ Φ →
    b - (2 * Inner.inner Real b a / Inner.inner Real a a) • a ∈ Φ) →
  (∀ a b : F, a ∈ Φ → b ∈ Φ →
    ∃ k : Int, 2 * Inner.inner Real b a / Inner.inner Real a a = (k : Real)) →
  (∀ a b : F, a ∈ Φ → b ∈ Φ → ∀ c : Real,
    b = c • a → c = 1 ∨ c = -1) →
  (∀ a b : Φ, Relation.ReflTransGen
    (fun x y : Φ => Inner.inner Real x.val y.val ≠ 0) a b) →
  ∀ (S : Type) [Finite S] (s₀ : S),
  letI : DecidableEq S := Classical.typeDecidableEq S;
  ∀ (β : Module.Basis {s : S // s ≠ s₀} Real F) (θ : F),
  (∀ i : {s : S // s ≠ s₀}, β i ∈ Φ) →
  let positive : F → Prop := fun x =>
    ∃ c : Finsupp {s : S // s ≠ s₀} Int,
      (∀ i, 0 ≤ c i) ∧
      x = Finsupp.sum c (fun i k => (k : Real) • β i);
  θ ∈ Φ → positive θ →
  (∀ a : F, a ∈ Φ → positive a ∨ positive (-a)) →
  (∀ a : F, a ∈ Φ → positive a → positive (θ - a)) →
  let coroot : F → F := fun a => (2 / Inner.inner Real a a) • a;
  let reflection : F → Int → F → F := fun a k x =>
    x - (Inner.inner Real x a - (k : Real)) • coroot a;
  let Wfin : Subgroup (Equiv.Perm F) :=
    Subgroup.closure {g | ∃ a : F, a ∈ Φ ∧ ∀ x : F, g x = reflection a 0 x};
  let Wa : Subgroup (Equiv.Perm F) :=
    Subgroup.closure {g | ∃ a : F, a ∈ Φ ∧
      ∃ k : Int, ∀ x : F, g x = reflection a k x};
  let Q : AddSubgroup F := AddSubgroup.closure (Set.image coroot Φ);
  let root : S → F := fun s =>
    if hs : s = s₀ then θ else β ⟨s, hs⟩;
  let ℓ : S → F → Real := fun s x =>
    if hs : s = s₀ then 1 - Inner.inner Real x θ
    else Inner.inner Real x (β ⟨s, hs⟩);
  let H : S → Set F := fun s => {x | ℓ s x = 0};
  let A : Set F := {x | ∀ s : S, 0 < ℓ s x};
  let C : Set F := {x | ∀ s : S, 0 ≤ ℓ s x};
  let normal : S → F := fun s =>
    if hs : s = s₀ then -(Norm.norm θ)⁻¹ • θ
    else (Norm.norm (β ⟨s, hs⟩))⁻¹ • β ⟨s, hs⟩;
  let walls : Set (Set F) :=
    {L | ∃ a : F, a ∈ Φ ∧ ∃ k : Int,
      L = {x : F | Inner.inner Real x a = (k : Real)}};
  let O : Set F := {x | ∀ L : Set F, L ∈ walls → x ∉ L};
  Set.Finite (Wfin : Set (Equiv.Perm F)) ∧
  (∀ g : Equiv.Perm F, g ∈ Wa ↔
    ∃! qu : Q × Wfin, ∀ x : F, g x = qu.1.val + qu.2.val x) ∧
  IsCompact C ∧
  (∃ vertex : S → F,
    AffineIndependent Real vertex ∧
    affineSpan Real (Set.range vertex) = ⊤ ∧
    C = convexHull Real (Set.range vertex) ∧
    (∀ s : S, C ∩ H s =
      convexHull Real (Set.range (fun t : {t : S // t ≠ s} => vertex t.val))) ∧
    Function.Injective (fun s : S => C ∩ H s)) ∧
  closure A = C ∧ interior C = A ∧
  (∀ s : S, Norm.norm (normal s) = 1) ∧
  (∀ (s : S) (x y : F), y ∈ H s →
    ℓ s x = Norm.norm (root s) * Inner.inner Real (x - y) (normal s)) ∧
  Set.Nonempty A ∧
  (∀ x : F, ∃ (g : Wa) (y : F), y ∈ C ∧ g.val y = x) ∧
  (∀ x : F, ∃! y : F, y ∈ C ∧ ∃ g : Wa, g.val x = y) ∧
  (∀ U V : Set F,
    (∃ x : F, x ∈ O ∧ connectedComponentIn O x = U) →
    (∃ y : F, y ∈ O ∧ connectedComponentIn O y = V) →
    ∃! g : Wa, Set.image g.val U = V) ∧
  (∀ K : Set F, IsCompact K →
    Set.Finite {g : Wa | Set.Nonempty (Set.image g.val K ∩ K)}) ∧
  walls = {L | ∃ (g : Wa) (s : S), L = Set.image g.val (H s)} ∧
  (∀ (g : Wa) (x : F), x ∈ Set.image g.val A →
    connectedComponentIn O x = Set.image g.val A) ∧
  (∃ r : S → Equiv.Perm F,
    (∀ (s : S) (x : F), r s x =
      if hs : s = s₀ then reflection θ 1 x
      else reflection (β ⟨s, hs⟩) 0 x) ∧
    ∀ M : CoxeterMatrix S,
      (∀ s t : S, orderOf (r s * r t) = M s t) →
      ∃ ψ : MulEquiv (CoxeterMatrix.Group M) Wa,
        (∀ s : S, (ψ (CoxeterMatrix.simple M s)).val = r s) ∧
        (let separating : CoxeterMatrix.Group M → Set (Set F) := fun w =>
          {L | ∃ (v : Wa) (s : S),
            L = Set.image v.val (H s) ∧
            (((∀ x : F, x ∈ A → 0 < ℓ s (v.val.symm x)) ∧
              (∀ x : F, x ∈ Set.image (ψ w).val A → ℓ s (v.val.symm x) < 0)) ∨
             ((∀ x : F, x ∈ A → ℓ s (v.val.symm x) < 0) ∧
              (∀ x : F, x ∈ Set.image (ψ w).val A → 0 < ℓ s (v.val.symm x))))};
         ∀ w : CoxeterMatrix.Group M,
           Set.Finite (separating w) ∧
           Nat.card {L : Set F // L ∈ separating w} =
             CoxeterSystem.length (CoxeterMatrix.toCoxeterSystem M) w))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/CrystallographicAffineAlcoveGeometry.json), [proof](ResearchProofs/CrystallographicAffineAlcoveGeometry.lean), [compilation evidence](evidence/CrystallographicAffineAlcoveGeometry-compile.json).

## FacetNormalGramSimplexSimilarity: Facet-labelled similarity of Euclidean simplices with equal unit-normal Gram matrices

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let I be finite with Nat.card I=n+1, n≥1. Let F and F' be finite-dimensional real Euclidean vector spaces both of dimension n. Suppose unit inward normal families u:I→F, u':I→F' and offsets b,b':I→Real define C={x | ∀i,b_i≤inner x u_i}, C'={x | ∀i,b'_i≤inner x u'_i}. Suppose each set is a bounded nonempty full-dimensional simplex, each displayed halfspace is one of its distinct facets (all facets occur exactly once), and inner u_i u_j=inner u'_i u'_j for every i,j. Then there exist a surjective linear isometry T:F≃ₗᵢ[Real]F', y₀:F' and c:Real with c>0, T(u_i)=u'_i, and inner y₀ u'_i=b'_i-c*b_i for every i. The affine equivalence h(x)=y₀+c•T x has distance scaling dist(h x,h y)=c*dist(x,y). It maps C onto C', the strict halfspace simplex A={x | ∀i,b_i<inner x u_i} onto A', and every entire facet hyperplane H_i={x | inner x u_i=b_i} onto H'_i. It conjugates the actual affine facet reflection x↦x+2*(b_i-inner x u_i)•u_i to its primed counterpart for each label i, and hence conjugates the two subgroups of actual permutations generated by those reflections. The theorem is for arbitrary labelled Euclidean simplices; no Coxeter or crystallographic premise is imposed.

[Statement and complete proof 1.1–6.1; parent proof 1.3](https://alphabetamath.cc/item/lem-cg-similar-euclidean-simplices-from-shared-facet-normal-gram)

### Lean translation

Translation source: portal. FacetNormalGramSimplexSimilarity has item.article = null, so no original article statement exists for this selected result. The user explicitly directs: “For a result not stated in the article set item.article to null” and “Treat the report as the original statement for new results”. The selected endpoint is https://alphabetamath.cc/item/lem-cg-similar-euclidean-simplices-from-shared-facet-normal-gram, Statement and Facts & Assumptions, with the selected explicit similarity, hyperplane and conjugacy conclusions located at 5.1–6.1 (item.portal locator: Statement and complete proof 1.1–6.1; parent proof 1.3). Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this endpoint; no correction is invoked, and defects in article proof steps are not treated as defective theorem statements. Origins identify both affine spaces with their real Euclidean direction spaces. The hypotheses retain n ≥ 1, cardinality n+1, both dimensions n, unit inward normals, bounded nonempty full-dimensional simplices, every distinct facet exactly once, and the common Gram matrix. The vertex families indexed by opposite facet labels, their affine independence, and the convex-hull descriptions of all facets express precisely the labelled-simplex assumptions. The conclusion includes a surjective linear isometry, the positive scale and translation equations, the affine equivalence with its specified formula and distance scaling, images of both closed and strict simplices, all entire facet hyperplanes and facets, and labelwise conjugation of the actual affine reflections. The generated groups are subgroups of actual permutations defined by subgroup closure of those pointwise reflection formulas; setwise conjugacy and a group isomorphism implementing that same conjugation are explicit. No Coxeter or crystallographic assumption is introduced. The internal declaration name is FacetNormalGramSimplexSimilarity; value is null because this endpoint is a theorem. The type expression elaborates with the four configured imports under Lean v4.36.0-rc2. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FacetNormalGramSimplexSimilarity : ∀ (I : Type) [Finite I] (n : Nat),
  1 ≤ n → Nat.card I = n + 1 →
  ∀ (F F' : Type)
    [NormedAddCommGroup F] [InnerProductSpace Real F] [FiniteDimensional Real F]
    [NormedAddCommGroup F'] [InnerProductSpace Real F'] [FiniteDimensional Real F'],
  Module.finrank Real F = n → Module.finrank Real F' = n →
  ∀ (u : I → F) (u' : I → F') (b b' : I → Real),
  (∀ i : I, Norm.norm (u i) = 1) →
  (∀ i : I, Norm.norm (u' i) = 1) →
  let C : Set F := {x | ∀ i : I, b i ≤ Inner.inner Real x (u i)};
  let C' : Set F' := {x | ∀ i : I, b' i ≤ Inner.inner Real x (u' i)};
  let A : Set F := {x | ∀ i : I, b i < Inner.inner Real x (u i)};
  let A' : Set F' := {x | ∀ i : I, b' i < Inner.inner Real x (u' i)};
  let H : I → Set F := fun i => {x | Inner.inner Real x (u i) = b i};
  let H' : I → Set F' := fun i => {x | Inner.inner Real x (u' i) = b' i};
  Set.Nonempty C → Bornology.IsBounded C → Set.Nonempty (interior C) →
  (∃ v : I → F, AffineIndependent Real v ∧
    C = convexHull Real (Set.range v) ∧
    ∀ i : I, C ∩ H i = convexHull Real
      (Set.range (fun j : {j : I // j ≠ i} => v j.val))) →
  Function.Injective (fun i : I => C ∩ H i) →
  Set.Nonempty C' → Bornology.IsBounded C' → Set.Nonempty (interior C') →
  (∃ v' : I → F', AffineIndependent Real v' ∧
    C' = convexHull Real (Set.range v') ∧
    ∀ i : I, C' ∩ H' i = convexHull Real
      (Set.range (fun j : {j : I // j ≠ i} => v' j.val))) →
  Function.Injective (fun i : I => C' ∩ H' i) →
  (∀ i j : I, Inner.inner Real (u i) (u j) =
    Inner.inner Real (u' i) (u' j)) →
  let reflection : I → F → F := fun i x =>
    x + (2 * (b i - Inner.inner Real x (u i))) • u i;
  let reflection' : I → F' → F' := fun i x =>
    x + (2 * (b' i - Inner.inner Real x (u' i))) • u' i;
  let G : Subgroup (Equiv.Perm F) :=
    Subgroup.closure {g | ∃ i : I, ∀ x : F, g x = reflection i x};
  let G' : Subgroup (Equiv.Perm F') :=
    Subgroup.closure {g | ∃ i : I, ∀ x : F', g x = reflection' i x};
  ∃ (T : LinearIsometryEquiv (RingHom.id Real) F F') (y₀ : F') (c : Real),
    0 < c ∧
    (∀ i : I, T (u i) = u' i) ∧
    (∀ i : I, Inner.inner Real y₀ (u' i) = b' i - c * b i) ∧
    ∃ h : AffineEquiv Real F F',
      (∀ x : F, h x = y₀ + c • T x) ∧
      (∀ x y : F, Dist.dist (h x) (h y) = c * Dist.dist x y) ∧
      Set.image h C = C' ∧ Set.image h A = A' ∧
      (∀ i : I, Set.image h (H i) = H' i) ∧
      (∀ i : I, Set.image h (C ∩ H i) = C' ∩ H' i) ∧
      (∀ (i : I) (y : F'), h (reflection i (h.symm y)) = reflection' i y) ∧
      Set.image (fun g : Equiv.Perm F =>
        Equiv.trans (Equiv.trans h.toEquiv.symm g) h.toEquiv)
        (G : Set (Equiv.Perm F)) = (G' : Set (Equiv.Perm F')) ∧
      ∃ φ : MulEquiv G G',
        ∀ (g : G) (x : F), (φ g).val (h x) = h (g.val x)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FacetNormalGramSimplexSimilarity.json), [proof](ResearchProofs/FacetNormalGramSimplexSimilarity.lean), [compilation evidence](evidence/FacetNormalGramSimplexSimilarity-compile.json).

## FiniteRankTitsConeConvexity: Convexity of the ordinary finite-rank canonical Tits cone

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every finite type S (including the empty type) and CoxeterMatrix M on S, let E = ArtinNormalisers.Theorem18.Dual S, C = {f : E | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}, and U = {f : E | ∃ (w : CoxeterMatrix.Group M) (g : E), g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f}. Then Convex ℝ U. Do not assume that W or the root arrangement is finite. The representation and topology are exactly the existing canonical geometric/contragredient ones; no alternative realization or model may replace them. This is an established standalone geometric prerequisite, not a new page-level main theorem. Intended declaration binders are (S : Type) [Finite S] (M : CoxeterMatrix S), followed by the above lets and Convex ℝ U. Exact suggested Lean endpoint: ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let E := ArtinNormalisers.Theorem18.Dual S
  let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}
  Convex ℝ {f : E | ∃ (w : CoxeterMatrix.Group M) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f}

[Potential solution 01, numbered argument step 5 and immediate dependencies D-geometry/D-classical; classical supplier Paris, K(pi,1) conjecture for Artin groups, Theorem 1.1(2), printed pp.365–366, applied through the canonical dual realization in Theorem 2.5, printed pp.378–379. This intermediate result is not separately stated in the original Artin-normalisers article.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteRankTitsConeConvexity has item.article = null: this standalone convexity endpoint is not separately stated in the original article. The user explicitly directs the Alphabeta Math endpoint when no original article statement exists. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered argument 5, dependencies D-geometry/D-classical, as selected by item.portal.statement. Checked all ten findings in the complete local copy of input.defectReport (https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects); none reports this convexity statement defective, so no correction is invoked. In particular, pdf-lemma35-boundary-inferences and pdf-prop36-ambient-ball-inference concern proof inferences, not a defective convexity statement. The endpoint retains finite rank including empty S, the existing canonical dual representation and contragredient action, and the union of all translates of the closed dominant chamber. No finiteness hypothesis on the Coxeter group or root arrangement is imposed. Intended declaration name: FiniteRankTitsConeConvexity. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteRankTitsConeConvexity : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let E := ArtinNormalisers.Theorem18.Dual S
  let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}
  Convex Real {f : E | ∃ (w : CoxeterMatrix.Group M) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f}
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: ParisClassicalGeometry, TitsComplementDualCoordinates (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteRankTitsConeConvexity.json), [proof](ResearchProofs/FiniteRankTitsConeConvexity.lean), [compilation evidence](evidence/FiniteRankTitsConeConvexity-compile.json).

## TitsInteriorFiniteZeroParabolic: A dominant interior point has finite zero-coordinate parabolic

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S : Type be finite and M : CoxeterMatrix S, without any finiteness assumption on W = CoxeterMatrix.Group M. Use E = ArtinNormalisers.Theorem18.Dual S with its existing coordinate topology and the existing contragredient dualAction. Put C = {f : E | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)} and U = {x : E | ∃ (w : W) (g : E), g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = x}. For every f : E, if f ∈ C and f ∈ interior U, then Finite (ArtinNormalisers.Artin.coxeterParabolic M (ArtinNormalisers.Landmark1.zeroIndices f)). Include empty S and the vertex when it belongs to the interior. This is only the forward direction of the interior criterion; no spherical hypothesis on the ambient group and no positive-definiteness assumption is added.

[Statement (1), interior-to-finite direction, proved by the contrapositive in Proof 2.2 and used in Proof 5.1. Standalone missing geometric input hfinite of the compiled internal Reduction.lean.](https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness)

### Lean translation

Translation source: portal. TitsInteriorFiniteZeroParabolic has item.article = null. The user explicitly directs the Alphabeta Math endpoint when no original article statement exists. Source: https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness, Statement (1), interior-to-finite direction, with its Facts & Assumptions. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none of its ten findings concerns this endpoint, so no defect correction is invoked. The existing Dual, its coordinate topology, contragredient dualAction, zeroIndices and generated coxeterParabolic are used directly. Finite S asserts finite rank without assuming finite ambient W or positive definiteness. Empty S and f = 0 are included. Only the selected forward implication is translated. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem TitsInteriorFiniteZeroParabolic : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {g : E | ∀ s : S, 0 ≤ g (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {x : E | ∃ (w : CoxeterMatrix.Group M) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = x};
  ∀ f : E, f ∈ C → f ∈ interior U →
    Finite (ArtinNormalisers.Artin.coxeterParabolic M
      (ArtinNormalisers.Landmark1.zeroIndices f))
```

Immediate internal dependencies: RelativeProductConeComplement, ChamberPointStabilizers.

Existing repository dependencies: none.

Immediate external dependencies: DominantPointStabilizer (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/TitsInteriorFiniteZeroParabolic.json), [proof](ResearchProofs/TitsInteriorFiniteZeroParabolic.lean), [compilation evidence](evidence/TitsInteriorFiniteZeroParabolic-compile.json).

## FiniteParabolicDominantChamberStar: Local chamber labels at a dominant point with finite zero parabolic

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let S : Type be finite and M : CoxeterMatrix S, W = CoxeterMatrix.Group M and E = ArtinNormalisers.Theorem18.Dual S with its existing coordinate topology. Put C = {g : E | ∀ s : S, 0 ≤ g (ArtinNormalisers.Theorem18.simpleRoot s)}. For every f : E with f ∈ C, put P = ArtinNormalisers.Artin.coxeterParabolic M (ArtinNormalisers.Landmark1.zeroIndices f). If Finite P, then there is an ambient open set O : Set E with f ∈ O such that, for every v : W, Set.Nonempty ((ArtinNormalisers.Theorem18.dualAction M v  C) ∩ O) implies v ∈ P. This is membership of the group LABEL v itself in the actual generated parabolic, including closed-chamber boundary intersections. No Finite W assumption, root-hyperplane replacement, or restriction to open chambers is permitted. Include empty S and zero-dimensional cases.

[Proof 2.1, 3.1 and the chamber-label argument in 4.1, subsequently transported in 5.1. This is the dominant finite-parabolic local-star assertion used in Statement (3)(ii); openness rather than a specified coordinate radius is sufficient. Standalone missing geometric input hstar of the compiled internal Reduction.lean.](https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness)

### Lean translation

Translation source: portal. The selected result FiniteParabolicDominantChamberStar has no original article statement (item.article is null), and input.request explicitly directs the Alphabeta endpoint for results absent from the article. Source: https://alphabetamath.cc/item/thm-cg-tits-cone-interior-and-local-finiteness, Statement (3)(ii), specialized to a dominant point with finite zero parabolic, as selected in item.portal; its locator identifies Proof 2.1, 3.1 and the chamber-label assertion in 4.1, transported in 5.1. Checked the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. No finding declares this selected statement defective. Finding pdf-lemma35-boundary-inferences concerns a proof inference, and its exact correction is to use only g(α)<0 ⇒ w⁻¹α ∈ Φ⁻ and count separating hyperplanes by inversions, without induction. Finding pdf-prop36-ambient-ball-inference concerns an ambient-ball inference for a relative-cone point; its exact correction is a relative-ball argument using finitely many opposite coordinate vertices and the inversion-set separation bound. Neither finding replaces this finite-zero-parabolic ambient local-star statement. The translation uses the existing coordinate topology on Dual S, closed-chamber images, and membership of the label v itself in the generated parabolic. It assumes finite S and finite P, permits empty S, and imposes no finiteness assumption on the whole Coxeter group. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteParabolicDominantChamberStar : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let E := ArtinNormalisers.Theorem18.Dual S
  let C : Set E := {g : E | ∀ s : S, 0 ≤ g (ArtinNormalisers.Theorem18.simpleRoot s)}
  ∀ f : E, f ∈ C →
    let P := ArtinNormalisers.Artin.coxeterParabolic M
      (ArtinNormalisers.Landmark1.zeroIndices f)
    Finite P →
      ∃ O : Set E, IsOpen O ∧ f ∈ O ∧
        ∀ v : CoxeterMatrix.Group M,
          Set.Nonempty (Set.inter
            (Set.image (ArtinNormalisers.Theorem18.dualAction M v) C) O) →
          v ∈ P
```

Immediate internal dependencies: RelativeProductConeComplement, ChamberPointStabilizers.

Existing repository dependencies: none.

Immediate external dependencies: DominantPointStabilizer, TitsDominantCollision, TitsDualActionContinuity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteParabolicDominantChamberStar.json), [proof](ResearchProofs/FiniteParabolicDominantChamberStar.lean), [compilation evidence](evidence/FiniteParabolicDominantChamberStar-compile.json).

## FiniteSimplexBallCharacteristicHomeomorph: Closed-ball parametrization of a finite simplex with its open face and boundary

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every n ≥ 0 and finite type I with cardinality n+1, the literal barycentric nonnegative sum-one simplex on I admits a homeomorphism from Mathlib's closed sup-norm unit ball in Fin n -> Real. The homeomorphism identifies the open ball exactly with the locus of strictly positive barycentric coordinates, and the unit sphere exactly with the locus having at least one zero coordinate. Include n=0, where the sphere is empty. This is the standalone finite-dimensional characteristic-disk result needed to turn a triangulation into the actual classical CWComplex structure, not a separate reviewed item for each CW constructor field. Exact proposed Lean endpoint:

∀ (n : Nat) (I : Type) [Fintype I], Fintype.card I = n + 1 →
  let S := {a : I → Real // (∀ i : I, 0 ≤ a i) ∧ Finset.sum Finset.univ a = 1};
  ∃ e : Homeomorph {x : Fin n → Real // x ∈ Metric.closedBall 0 1} S,
    (∀ x, (∀ i : I, 0 < (e x).val i) ↔ x.val ∈ Metric.ball 0 1) ∧
    (∀ x, (∃ i : I, (e x).val i = 0) ↔ x.val ∈ Metric.sphere 0 1)

[Potential solution 01, numbered step 11 and D-triangulation; the finite-simplex characteristic-disk ingredient of the asserted triangulation-to-CW implication](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteSimplexBallCharacteristicHomeomorph has item.article = null, so no original article statement exists for this selected result. The user explicitly directs the Alphabeta Math endpoint in this case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered step 11 and D-triangulation, as specified by item.portal.statement. Checked all ten findings in the complete local copy of input.defectReport at https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none reports this finite-simplex statement defective, so no correction is invoked. The endpoint retains every finite I of cardinality n+1, all n including zero, the literal nonnegative sum-one barycentric simplex, the closed sup-norm unit ball, and both exact open-ball and sphere correspondences. No finiteness of a Coxeter group or proof-step assertion is added. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteSimplexBallCharacteristicHomeomorph : ∀ (n : Nat) (I : Type) [Fintype I], Fintype.card I = n + 1 →
  let S := {a : I → Real // (∀ i : I, 0 ≤ a i) ∧ Finset.sum Finset.univ a = 1};
  ∃ e : Homeomorph {x : Fin n → Real // x ∈ Metric.closedBall 0 1} S,
    (∀ x, (∀ i : I, 0 < (e x).val i) ↔ x.val ∈ Metric.ball 0 1) ∧
    (∀ x, (∃ i : I, (e x).val i = 0) ↔ x.val ∈ Metric.sphere 0 1)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteSimplexBallCharacteristicHomeomorph.json), [proof](ResearchProofs/FiniteSimplexBallCharacteristicHomeomorph.lean), [compilation evidence](evidence/FiniteSimplexBallCharacteristicHomeomorph-compile.json).

## SecondCountableWhiteheadSmoothTriangulation: Whitehead smooth triangulation construction for second-countable manifolds

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Every finite-dimensional Hausdorff paracompact second-countable smooth real manifold without boundary admits a locally finite Whitehead triangulation in the exact closed-simplex sense below. No compactness or connectedness is assumed; the empty manifold and dimension zero are included. This is the classical second-countable existence construction remaining after the parent's independently proved component reduction and disjoint assembly. It does not assume any global triangulation theorem. The parent's full non-second-countable endpoint is retained and follows by the compiled conditional bridge in support. Exact proposed Lean endpoint:

∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M] [SecondCountableTopology M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.decEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, {σ : Finset V | σ ∈ A.faces ∧ v ∈ σ}.Finite) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ A.faces ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (σ.card : Real)) + x.val v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ A.faces →
        IsOpen {a : simplex σ | ∃ k : K,
          k.val = extend σ a.val ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ A.faces →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              k.val = extend σ (bary σ y) → e k = F y)

[Potential solution 01, numbered step 11 and immediate dependencies D-triangulation and D-manifold-convention; the second-countable special case of the invoked Whitehead existence theorem. Classical source: Jacob Lurie, Whitehead Triangulations (Lecture 3), p.1, Definition 1 and assertion (1), https://www.math.ias.edu/~lurie/937notes/937Lecture3.pdf. The report invokes the classical theorem; it does not contain the smooth triangulation construction. This standalone prerequisite is a proof decomposition, not another main result or a claim of an original-article theorem.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. The selected prerequisite SecondCountableWhiteheadSmoothTriangulation has item.article = null, so no original article statement exists for this endpoint. The user explicitly directs the Alphabeta Math endpoint in this case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Potential solution 01, numbered step 11 and immediate dependencies D-triangulation and D-manifold-convention, specifically the second-countable Whitehead existence endpoint supplied in item.portal.statement. Its classical attribution is Jacob Lurie, Whitehead Triangulations (Lecture 3), p.1, Definition 1 and assertion (1), https://www.math.ias.edu/~lurie/937notes/937Lecture3.pdf. Checked all ten findings in the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none concerns this exact endpoint, so no mathematical correction is invoked. The translation preserves finite dimension, Hausdorffness, paracompactness, second countability, smoothness without boundary, local finiteness, the exact weak topology, and smooth local extensions with injective differential at every point of each closed simplex, including its boundary. Empty manifolds and dimension zero are included; compactness and connectedness are not assumed. Classical.typeDecidableEq supplies the same classical decidable equality as the proposed notation. The type elaborates as Prop with all four configured imports under the configured Lean toolchain. Intended declaration name: SecondCountableWhiteheadSmoothTriangulation; this is a theorem, so value is null. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem SecondCountableWhiteheadSmoothTriangulation : ∀ (n : Nat) (M : Type) [TopologicalSpace M]
  [ChartedSpace (Fin n → Real) M]
  [IsManifold (modelWithCornersSelf Real (Fin n → Real))
    ((⊤ : ENat) : WithTop ENat) M]
  [T2Space M] [ParacompactSpace M] [SecondCountableTopology M],
∃ V : Type,
  letI : (p : Prop) → Decidable p := Classical.propDecidable;
  letI : DecidableEq V := Classical.typeDecidableEq V;
  ∃ A : PreAbstractSimplicialComplex V,
    (∀ v : V, Set.Finite {σ : Finset V | σ ∈ PreAbstractSimplicialComplex.faces A ∧ v ∈ σ}) ∧
    let K := {a : V → Real // ∃ σ : Finset V, σ ∈ (PreAbstractSimplicialComplex.faces A) ∧
      (∀ v : V, 0 ≤ a v) ∧ (∀ v : V, v ∉ σ → a v = 0) ∧
      Finset.sum σ a = 1};
    let simplex := fun σ : Finset V =>
      {a : σ → Real // (∀ v : σ, 0 ≤ a v) ∧
        Finset.sum Finset.univ a = 1};
    let extend : (σ : Finset V) → (σ → Real) → V → Real :=
      fun σ a v => if h : v ∈ σ then a ⟨v, h⟩ else 0;
    let T := fun σ : Finset V => LinearMap.ker
      (Finset.sum Finset.univ (fun v : σ =>
        (LinearMap.proj v : (σ → Real) →ₗ[Real] Real)));
    let bary := fun (σ : Finset V) (x : T σ) (v : σ) =>
      (1 / (Finset.card σ : Real)) + (Subtype.val x) v;
    ∃ tK : TopologicalSpace K,
      letI : TopologicalSpace K := tK;
      (∀ U : Set K, IsOpen U ↔ ∀ σ : Finset V, σ ∈ (PreAbstractSimplicialComplex.faces A) →
        IsOpen {a : simplex σ | ∃ k : K,
          Subtype.val k = extend σ (Subtype.val a) ∧ k ∈ U}) ∧
      ∃ e : Homeomorph K M,
        (∀ (σ : Finset V), σ ∈ (PreAbstractSimplicialComplex.faces A) →
          ∀ x : T σ, (∀ v : σ, 0 ≤ bary σ x v) →
          ∃ (F : T σ → M) (U : Set (T σ)),
            IsOpen U ∧ x ∈ U ∧
            ContMDiffOn (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real))
              ((⊤ : ENat) : WithTop ENat) F U ∧
            Function.Injective (mfderiv
              (modelWithCornersSelf Real (T σ))
              (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
            ∀ y : T σ, y ∈ U → ∀ k : K,
              Subtype.val k = extend σ (bary σ y) → e k = F y)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/SecondCountableWhiteheadSmoothTriangulation.json), [proof](ResearchProofs/SecondCountableWhiteheadSmoothTriangulation.lean), [compilation evidence](evidence/SecondCountableWhiteheadSmoothTriangulation-compile.json).

## CWAsphericalFundamentalGroupRealization: Realizing fundamental-group homomorphisms from connected CW complexes into aspherical spaces

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let K,L : TopCat.{0}. Assume an actual Topology.CWComplex structure on all of K and PathConnectedSpace K. For arbitrary x : K, y : L with TauCeti.IsAspherical L y and any homomorphism φ : FundamentalGroup K x →* FundamentalGroup L y, there exist an actual continuous map f : ContinuousMap K L and path γ : Path (f x) y such that the homomorphism induced by f followed by basepoint transport along γ equals φ. No finiteness, chosen zero-cell, or CW assumption on L is imposed. This is the standalone existence half of the classical CW-to-K(pi,1) mapping theorem, not a new page-level result. Exact Lean endpoint:

∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  PathConnectedSpace K →
  ∀ (x : K) (y : L), TauCeti.IsAspherical L y →
  ∀ φ : FundamentalGroup K x →* FundamentalGroup L y,
  ∃ (f : ContinuousMap K L) (γ : Path (f x) y),
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
      (FundamentalGroup.map f x) = φ

[Research insight 02, steps 5–7, standalone classical map-realization ingredient for the CW-model-independence supplier. Hatcher, Algebraic Topology, §1.B, Proposition 1B.9 (existence part). The selected report invokes uniqueness rather than proving this cellular construction. Pinned TauCeti ClassifyingSpace/Cellular.lean, exists_mapOfEq_cellularClassifyingSpace, is useful special-case proof source, not this general endpoint. Declaration name CWAsphericalFundamentalGroupRealization. Its type and its use in conditionalAssembly elaborate under the four configured imports.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. CWAsphericalFundamentalGroupRealization has item.article = null, so no original article statement exists for this selected prerequisite. The user explicitly directs the Alphabeta Math endpoint in this case. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, steps 5–7, standalone classical map-realization ingredient, as specified in item.portal.statement; classical attribution: Hatcher, Algebraic Topology, §1.B, Proposition 1B.9, existence part. Checked all ten findings in the complete local Markdown copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: none concerns this endpoint, so no correction is invoked. The endpoint retains TopCat.{0}, an actual CW structure on all of K, path connectedness, arbitrary basepoints, asphericity of L at y, every fundamental-group homomorphism, and an actual continuous map and path from f x to y giving exactly that homomorphism after transport. It imposes no finiteness, zero-cell basepoint, or CW hypothesis on L. Intended declaration name: CWAsphericalFundamentalGroupRealization. The type elaborates under the four configured imports with Lean v4.36.0-rc2; value is null because this is a theorem. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem CWAsphericalFundamentalGroupRealization : ∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  PathConnectedSpace K →
  ∀ (x : K) (y : L), TauCeti.IsAspherical L y →
  ∀ φ : FundamentalGroup K x →* FundamentalGroup L y,
  ∃ (f : ContinuousMap K L) (γ : Path (f x) y),
    MonoidHom.comp
      (MulEquiv.toMonoidHom (FundamentalGroup.fundamentalGroupMulEquivOfPath γ))
      (FundamentalGroup.map f x) = φ
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: cw-uniqueness-realization-candidate (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/CWAsphericalFundamentalGroupRealization.json), [proof](ResearchProofs/CWAsphericalFundamentalGroupRealization.lean), [compilation evidence](evidence/CWAsphericalFundamentalGroupRealization-compile.json).

## ConnectedCWWhitehead: Whitehead theorem for path-connected actual CW complexes

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Alphabeta Math states: “Assume the Axiom of Choice. Every weak homotopy equivalence f:X→Y between CW complexes is a homotopy equivalence. If X,Y are finite CW complexes, the same conclusion holds without any choice principle.” The selected endpoint is its path-connected, single-basepoint specialization: Let K,L : TopCat.{0} carry actual CW structures on their entire underlying spaces and be path connected. Let x : K and f : ContinuousMap K L. If FundamentalGroup.map f x is bijective and, for every n ≥ 2, HomotopyGroup.map (N := Fin n) f rfl from the homotopy group based at x to that based at f(x) is bijective, then there exists an actual ContinuousMap.HomotopyEquiv K L whose forward continuous map is f. Both inverse homotopies are required by this structure. No finiteness or asphericity assumption is imposed. This is a standalone classical supplier. Exact Lean endpoint:

∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (f : ContinuousMap K L),
    Function.Bijective (FundamentalGroup.map f x) →
    (∀ n : Nat, 2 ≤ n →
      Function.Bijective (HomotopyGroup.map (N := Fin n) f (rfl : f x = f x))) →
    ∃ e : ContinuousMap.HomotopyEquiv K L, e.toFun = f

[Alphabeta Math Library, Whitehead theorem, Statement; Hatcher, Algebraic Topology, §4.1, Theorem 4.5, printed p. 346](https://alphabetamath.cc/item/thm-whitehead-theorem)

### Lean translation

Translation source: portal. ConnectedCWWhitehead has no original article statement (item.article is null). The selected endpoint explicitly directs the path-connected, single-basepoint specialization of Alphabeta Math, Whitehead theorem, Statement: https://alphabetamath.cc/item/thm-whitehead-theorem (Hatcher, §4.1, Theorem 4.5, p. 346). Checked the local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects: it contains no finding about this result, so no statement correction applies. The classical endpoint retains actual CW structures on both entire spaces, both path-connectedness hypotheses, bijectivity at the selected basepoint in degree one and all degrees at least two, and a homotopy equivalence with forward map exactly f. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem ConnectedCWWhitehead : ∀ (K L : TopCat.{0}),
  Topology.CWComplex (Set.univ : Set K) →
  Topology.CWComplex (Set.univ : Set L) →
  PathConnectedSpace K → PathConnectedSpace L →
  ∀ (x : K) (f : ContinuousMap K L),
    Function.Bijective (FundamentalGroup.map f x) →
    (∀ n : Nat, 2 ≤ n →
      Function.Bijective (HomotopyGroup.map (N := Fin n) f (Eq.refl (f x)))) →
    ∃ e : ContinuousMap.HomotopyEquiv K L, ContinuousMap.HomotopyEquiv.toFun e = f
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: cw-uniqueness-whitehead-candidate, cw-uniqueness-higher-map (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/ConnectedCWWhitehead.json), [proof](ResearchProofs/ConnectedCWWhitehead.lean), [compilation evidence](evidence/ConnectedCWWhitehead-compile.json).

## FiniteCWSkeletalExactLadder: Exact rational skeletal homology ladder for a specified finite CW structure

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every X : TopCat.{0} and specified c : Topology.CWComplex (Set.univ : Set X), install c and suppose that same structure is finite. Put X^n equal to the subspace consisting of the union of c's open cells of dimensions at most n; set D_n = Q[cells_n(c)] and A_n = H_n(X^n;Q), with ordinary unreduced singular homology. Let p_n : A_n → H_n(X^(n+1);Q) be the actual inclusion-induced map. There exist coherent families of Q-linear maps j_n : A_n → D_n and delta_n : D_(n+1) → A_n such that every j_n is injective, j_0 is surjective, every p_n is surjective, range(j_(n+1)) = ker(delta_n), and range(delta_n) = ker(p_n). No connectedness, nonemptiness or extra separation hypothesis is imposed. The empty CW complex and degree zero are included. This is a geometric exact-ladder existence theorem, not an assertion of a cellular comparison complex. The internal definitions in support specify every space, cell module, homology group and actual inclusion. Exact proposed Lean endpoint (definitionally FiniteCWCellularProof.SkeletalLadderExists):

∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
  ∃ (j : ∀ n, FiniteCWCellularProof.rationalHomology n
        (FiniteCWCellularProof.skeletonSpace X c n) ⟶ FiniteCWCellularProof.cells X c n)
    (delta : ∀ n, FiniteCWCellularProof.cells X c (n + 1) ⟶
        FiniteCWCellularProof.rationalHomology n (FiniteCWCellularProof.skeletonSpace X c n)),
    (∀ n, Function.Injective (j n)) ∧ Function.Surjective (j 0) ∧
    (∀ n, Function.Surjective (FiniteCWCellularProof.skeletalHomologyStep X c n)) ∧
    (∀ n, LinearMap.range (j (n + 1)).hom = LinearMap.ker (delta n).hom) ∧
    (∀ n, LinearMap.range (delta n).hom =
      LinearMap.ker (FiniteCWCellularProof.skeletalHomologyStep X c n).hom)

[Research insight 02, numbered arguments 3, 5 and 6 and dependencies homology-functoriality-and-finiteness and euler-characteristic. Classical construction: Hatcher, Algebraic Topology, §2.2, Lemma 2.34 and proof of Theorem 2.35, printed pp.137–140, coefficients p.153. This new standalone prerequisite isolates the missing geometric exact ladder; the subsequent chain construction and homology identification already compile in the supplied support. It must be proved before resuming FiniteCWCellularSingularComparison.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteCWSkeletalExactLadder has item.article = null, so no original article statement exists. The user explicitly directs the Alphabeta endpoint for such items and states: “Treat the report as the original statement for new results”. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, numbered arguments 3, 5 and 6, dependencies homology-functoriality-and-finiteness and euler-characteristic, with the exact standalone endpoint specified in item.portal.statement. Checked all ten findings in the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects; none reports this endpoint defective, and no correction is invoked. The finding pdf-unrestricted-finite-cw concerns article Remark 3.27, not this theorem with its explicit finite-CW hypothesis. The local definitions expand the supplied support definitions so the expression requires only input.imports. Its elaboration under the internal declaration name FiniteCWSkeletalExactLadder and its definitional equality to FiniteCWCellularProof.SkeletalLadderExists were checked with Lean 4.36.0-rc2, autoImplicit disabled and --trust=0. This checks the endpoint, not a proof of the theorem. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteCWSkeletalExactLadder : ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  let skeletonSet : Nat → Set X := fun n =>
    ⋃ (m : Nat) (_ : m ≤ n)
      (i : Topology.RelCWComplex.cell (Set.univ : Set X) m),
      Topology.RelCWComplex.openCell (C := (Set.univ : Set X)) m i;
  let skeletonSpace : Nat → TopCat.{0} := fun n => TopCat.of (skeletonSet n);
  let H : Nat → TopCat.{0} → ModuleCat.{0} Rat := fun n Y =>
    CategoryTheory.Functor.obj
      (CategoryTheory.Functor.obj
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n)
        (ModuleCat.of Rat Rat)) Y;
  let D : Nat → ModuleCat.{0} Rat := fun n =>
    ModuleCat.of Rat (Finsupp (Topology.RelCWComplex.cell (Set.univ : Set X) n) Rat);
  let p : ∀ n : Nat, Quiver.Hom (H n (skeletonSpace n))
      (H n (skeletonSpace (n + 1))) := fun n =>
    CategoryTheory.Functor.map
      (CategoryTheory.Functor.obj
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) n)
        (ModuleCat.of Rat Rat))
      (TopCat.ofHom (ContinuousMap.inclusion (fun x hx =>
        let ⟨m, hm⟩ := Set.mem_iUnion.mp hx;
        let ⟨h, hm⟩ := Set.mem_iUnion.mp hm;
        let ⟨i, hi⟩ := Set.mem_iUnion.mp hm;
        Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
          ⟨Nat.le_trans h (Nat.le_succ n), Set.mem_iUnion.mpr ⟨i, hi⟩⟩⟩)));
  Topology.CWComplex.Finite (Set.univ : Set X) →
    ∃ (j : ∀ n : Nat, Quiver.Hom (H n (skeletonSpace n)) (D n))
      (delta : ∀ n : Nat, Quiver.Hom (D (n + 1)) (H n (skeletonSpace n))),
      (∀ n : Nat, Function.Injective (j n)) ∧
      Function.Surjective (j 0) ∧
      (∀ n : Nat, Function.Surjective (p n)) ∧
      (∀ n : Nat, LinearMap.range (ModuleCat.Hom.hom (j (n + 1))) =
        LinearMap.ker (ModuleCat.Hom.hom (delta n))) ∧
      (∀ n : Nat, LinearMap.range (ModuleCat.Hom.hom (delta n)) =
        LinearMap.ker (ModuleCat.Hom.hom (p n)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteCWSkeletalExactLadder.json), [proof](ResearchProofs/FiniteCWSkeletalExactLadder.lean), [compilation evidence](evidence/FiniteCWSkeletalExactLadder-compile.json).

## FiniteCWAttachmentHomologyStability: Rational homology below the top two degrees is unchanged by one skeletal attachment

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

For every X : TopCat.{0}, specified c : Topology.CWComplex (Set.univ : Set X), and finiteness of that same c, let X^m be the union of open c-cells of dimensions at most m with its subspace topology. For all natural k,m with k+1 ≤ m, the actual inclusion X^m → X^(m+1) induces an isomorphism H_k(X^m;Q) → H_k(X^(m+1);Q). Use ordinary unreduced singular homology. No connectedness, nonemptiness or extra separation hypothesis is imposed. In particular k=0 is included whenever m≥1. This is a one-attachment statement, not stabilization directly to all of X and not cellular comparison. The supplied support independently proves finite exhaustion and transports this one-attachment property to the actual map H_k(X^(k+1);Q) → H_k(X;Q). Exact proposed Lean endpoint (definitionally FiniteCWCellularProof.AttachmentStabilityBelowTop):

∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
  ∀ k m : ℕ, k + 1 ≤ m → CategoryTheory.IsIso
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (FiniteCWCellularProof.skeletonStep X c m))

[Research insight 02, finite-CW singular-homology input in numbered arguments 3, 5 and 6. Classical supplier: Hatcher, Algebraic Topology, §2.2, Lemma 2.34 and skeletal-pair long exact sequence, printed pp.137–140, coefficients p.153. Finite exhaustion and assembly to the final comparison are proved in support, so they are not requested again. This substantial geometric prerequisite must be proved before resuming FiniteCWCellularSingularComparison.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions)

### Lean translation

Translation source: portal. FiniteCWAttachmentHomologyStability has item.article = null: no original article statement exists for this endpoint. The user explicitly directs the Alphabeta endpoint for such items. Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions, Research insight 02, finite-CW singular-homology input in numbered arguments 3, 5 and 6, with the exact one-attachment endpoint specified in item.portal.statement. Classical attribution: Hatcher, Algebraic Topology, §2.2, Lemma 2.34 and the skeletal-pair long exact sequence, printed pp.137–140, coefficients p.153. Checked all ten findings in the complete local copy of input.defectReport, https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects. None reports this endpoint defective; no correction is invoked. Finding pdf-unrestricted-finite-cw concerns the unrestricted finite-CW assertion in article Remark 3.27, whereas this endpoint explicitly assumes finiteness of the specified structure c. The supplied FiniteCWCellularProof.skeletonStep is the actual inclusion between subspaces formed from the unions of open c-cells of dimensions at most m and m+1. Homology is ordinary unreduced rational singular homology. The endpoint includes k = 0 whenever m ≥ 1 and imposes no connectedness, nonemptiness or additional separation hypothesis. [Defect report](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects).

```lean
theorem FiniteCWAttachmentHomologyStability : ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
  letI : Topology.CWComplex (Set.univ : Set X) := c;
  Topology.CWComplex.Finite (Set.univ : Set X) →
    ∀ k m : Nat, k + 1 ≤ m →
      CategoryTheory.IsIso
        (CategoryTheory.Functor.map
          (CategoryTheory.Functor.obj
            (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} Rat) k)
            (ModuleCat.of Rat Rat))
          (FiniteCWCellularProof.skeletonStep X c m))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteCWAttachmentHomologyStability.json), [proof](ResearchProofs/FiniteCWAttachmentHomologyStability.lean), [compilation evidence](evidence/FiniteCWAttachmentHomologyStability-compile.json).

## FiniteArrangementSignIncidenceOrderAction: Finite sign-facet incidence geometry and the induced finite ordered pair action

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let E : Type be a finite-dimensional normed real vector space, A : Finset (Submodule Real E), and l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real satisfy ∀ H, l H ≠ 0 ∧ LinearMap.ker (l H) = H.val. Use EXACTLY the sign, facet, chamber, localized, P and order let-definitions of the accepted FiniteArrangementInvariantChainGoodCover endpoint: sign(t)=if t<0 then -1 else if t=0 then 0 else 1; facet F means ∃ x, F={y | ∀ H, sign(l H y)=sign(l H x)}; chamber C means facet C and ∀ x∈C, ∀ H, l H x≠0; localized F C={x | ∀ H, (∀ y∈F, l H y=0) → ∀ y∈C, sign(l H x)=sign(l H y)}; P={p : Set E × Set E // facet p.1 ∧ chamber p.2 ∧ p.1⊆closure p.2}; order p q means p.val.1⊆closure q.val.1 and localized p.val.1 p.val.2⊆localized q.val.1 q.val.2. All closures and topologies are inherited from E. Empty A and zero-dimensional E are allowed. Let G : Type be a finite group acting on E by maps IsLinearMap Real, and assume precisely the parent's arrangement-permutation condition: ∀ g (H : {H : Submodule Real E // H ∈ A}), ∃ H' of the same subtype, (H'.val : Set E)=(fun x => g • x) '' (H.val : Set E). Do not assume literal permutation of the defining forms, faithfulness, or a free complement action. Then (i) each facet is nonempty and convex over Real, and the subtype {F : Set E // facet F} is finite; (ii) for every g, the image gF of a facet is a facet and the image gC of a chamber is a chamber; (iii) for every incident pair p and every g, localized (g '' p.val.1) (g '' p.val.2) = (fun x => g • x) '' localized p.val.1 p.val.2; (iv) there exists actionP : MulAction G P whose action sends both entries of p to their g-images, and there exists partialP : PartialOrder P for which Finite P, p ≤ q ↔ order p q, and order (g • p) (g • q) ↔ order p q. The two actions in these formulas are E's given action and the displayed actionP, respectively. Package these as one finite-arrangement incidence and symmetry theorem, not separate numbered-step prerequisites.

[Facet incidence and localized chamber signs, Statement and proof 1.1–3.1; The incident facet and chamber poset, Justification 1.1–1.3; Linear symmetries act on the Salvetti model, proof 1.1–2.1; Natural finite Salvetti good covers, proof 3.1 (finite sign patterns).](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-5a1e77100001-facet-incidence)

### Lean translation

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteArrangementSignIncidenceOrderAction.json), [proof](ResearchProofs/FiniteArrangementSignIncidenceOrderAction.lean), [compilation evidence](evidence/FiniteArrangementSignIncidenceOrderAction-compile.json).

## FiniteArrangementChainExtensionGoodCoverGeometry: The explicit finite chain-extension Salvetti cover and its contractible intersections

Prerequisite; pending.

### Article

No original article statement; this result originates in the linked Alphabeta Math report.

### Alphabeta Math

Let E : Type be a finite-dimensional normed real vector space, A : Finset (Submodule Real E), and l : (H : {H : Submodule Real E // H ∈ A}) → E →ₗ[Real] Real satisfy ∀ H, l H ≠ 0 ∧ LinearMap.ker (l H) = H.val. Use EXACTLY the sign, facet, chamber, localized, P and order let-definitions of the accepted FiniteArrangementInvariantChainGoodCover endpoint: sign(t)=if t<0 then -1 else if t=0 then 0 else 1; facet F means ∃ x, F={y | ∀ H, sign(l H y)=sign(l H x)}; chamber C means facet C and ∀ x∈C, ∀ H, l H x≠0; localized F C={x | ∀ H, (∀ y∈F, l H y=0) → ∀ y∈C, sign(l H x)=sign(l H y)}; P={p : Set E × Set E // facet p.1 ∧ chamber p.2 ∧ p.1⊆closure p.2}; order p q means p.val.1⊆closure q.val.1 and localized p.val.1 p.val.2⊆localized q.val.1 q.val.2. All closures and topologies are inherited from E. Empty A and zero-dimensional E are allowed. There is no G parameter or freeness assumption in this supplier. Set M={z : E×E // ∀ H : {H : Submodule Real E // H ∈ A}, z.1∉H.val ∨ z.2∉H.val}. For EVERY x : Set E → E with ∀ F, facet F → x F∈F, define omega_x(F) as the set of z : E for which there exist n : Nat, fs : Fin (n+1) → Set E, y : E and t : Fin n → Real with fs 0=F, every fs i a facet, for all i<j both fs i≠fs j and fs i⊆closure(fs j), y∈F, every t i>0, and z=y+∑ i : Fin n, t i • x(fs i.succ). The n=0 sum is zero. Define the ACTUAL subspace cover U_x : P → Set M by U_x(p)={z : M | z.val.1∈omega_x(p.val.1) ∧ z.val.2∈localized p.val.1 p.val.2}. Then Function.Injective U_x; every U_x p is nonempty and IsOpen; Set.iUnion U_x=Set.univ; and for every nonempty sigma : Finset P, writing I={z : M | ∀ p∈sigma, z∈U_x p}, I.Nonempty iff ∀ p∈sigma, ∀ q∈sigma, order p q ∨ order q p, and I.Nonempty implies ContractibleSpace I. The quantified points need not have any group invariance. The formula is the union of all Delta chains starting at F from Natural finite Salvetti good covers, step 1.1. This theorem must be proved in Lean: Paris's cited Claims are mathematical source material, not new axioms or unchecked dependencies. Expand the given let-definitions when translating, or use independently proved available definitions with verified definitional adapters; the parent's temporary Support.lean is internal working code, not an imported endpoint.

[Natural finite Salvetti good covers, Statement, Facts F99, proof 1.1–2.1; its precise external mathematical source is Paris, K(pi,1) conjecture for Artin groups (2014), §3.1, Claims 1–7 and 9–15, printed pp.387–392. This is only the finite-arrangement, full-space specialization and assumes no equivariant comparison or Coxeter conclusion.](https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/item-lem-author-e61520261113-natural-salvetti-cover)

### Lean translation

```lean
-- pending
```

Immediate internal dependencies: FiniteArrangementSignIncidenceOrderAction.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [translation](translations/FiniteArrangementChainExtensionGoodCoverGeometry.json), [proof](ResearchProofs/FiniteArrangementChainExtensionGoodCoverGeometry.lean), [compilation evidence](evidence/FiniteArrangementChainExtensionGoodCoverGeometry-compile.json).
