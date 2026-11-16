import Planar

/- These are definitions of remaining proof obligations. No theorem below
   asserts any of these propositions. No axioms or sorry declarations are used. -/
namespace Planar

def Separated {k : ℕ} (c : Fin k → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j, i ≠ j → 2 * ε < |c i - c j|

def Bounds {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) : Prop :=
  a ≤ b ∧ ∀ i, a ≤ c i - ε ∧ c i + ε ≤ b

abbrev CSpine {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :=
  {z : ℂ // a ≤ z.re ∧ z.re ≤ b ∧ |z.im| = diskHeight c ε z.re}

def CTree {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) : Set (CSpine c ε a b) :=
  {z | z.val.im = -diskHeight c ε z.val.re}

def spineRel {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (z w : CSpine c ε a b) : Prop :=
  z = w ∨ (z ∈ CTree c ε a b ∧ w ∈ CTree c ε a b)

abbrev SpineQuot {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) :=
  Quot (@spineRel k c ε a b)

def collapse {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (z : CSpine c ε a b) : SpineQuot c ε a b := Quot.mk _ z

def Round {k : ℕ} {p : Fin k → ℂ} (i : Fin k) (r : ℝ)
    {a : Complement p} (γ : Path a a) : Prop :=
  a.val = p i + Complex.ofReal r ∧ ∀ t, (γ t).val = meridianValue p i r t

/- Steps 1.3, 2.1, and the ray trimming in 3.1. The provided proof of
   verticalEquiv discharges the vertical stage once the exterior is identified.
   No wedge occurs in this obligation. -/
def MissingDiskSpineComparison : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℝ) (ε a b : ℝ), Separated c ε → Bounds c ε a b →
    ∃ e : ContinuousMap.HomotopyEquiv
      (Complement (fun i => Complex.ofReal (c i))) (CSpine c ε a b),
      (∀ z : CSpine c ε a b, (e.invFun z).val = z.val) ∧
      ∀ z : CSpine c ε a b, e (e.invFun z) = z

/- Step 3.1 and step 4.1, with the positive loop convention needed for
   integration. This is a specific geometric finite-graph quotient obligation,
   not a generic unproved CW collapse axiom. -/
def MissingSpineCollapse : Prop :=
  ∀ (k : ℕ) (c : Fin k → ℝ) (ε a b : ℝ), Separated c ε → Bounds c ε a b →
    ∃ e : ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b),
      (∀ z, e z = collapse z) ∧
      ∃ w : SpineQuot c ε a b ≃ₜ W k,
        (∀ z ∈ CTree c ε a b, w (collapse z) = wedgePoint k) ∧
        ∃ root : CSpine c ε a b, root ∈ CTree c ε a b ∧
          ∃ hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint k,
          ∀ i : Fin k, ∃ aᵢ : CSpine c ε a b, aᵢ ∈ CTree c ε a b ∧
            aᵢ.val = Complex.ofReal (c i) + Complex.ofReal ε ∧
            ∃ α : Path root aᵢ, (∀ t, α t ∈ CTree c ε a b) ∧
              ∃ γ : Path aᵢ aᵢ,
                (∀ t, (γ t).val = meridianValue (fun j => Complex.ofReal (c j)) i ε t) ∧
                (((α.trans γ).trans α.symm).map (e.trans w.toHomotopyEquiv).continuous).Homotopic
                  ((standardLoop i).cast hbase hbase)

/- Step 1.2 integration with the accepted round meridian parametrisation.
   The formula specifies precisely the shear/interpolation homeomorphisms
   constructed by exists_lineStraightening. The path δ accounts for the
   different startpoints of the transported and round target circles. -/
def MissingRoundMeridianTransport : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ) (c : Fin k → ℝ) (s : ℝ) (q : Polynomial ℝ)
    (h : ℂ ≃ₜ ℂ), Function.Injective p →
    ∀ hpq : ∀ i, h (p i) = Complex.ofReal (c i),
    (∀ z, h z = Complex.ofReal (z.re + s * z.im) +
      Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I) →
    ∀ ε : ℝ, Separated c ε →
    ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧
      (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j, z = p j → j = i) ∧
      ∃ a : Complement p, ∃ γ : Path a a, Round i r γ ∧
        ∃ a' : Complement (fun j => Complex.ofReal (c j)), ∃ γ' : Path a' a',
          Round i ε γ' ∧
          ∃ δ : Path ((complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq) a) a',
            (((γ.map (complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq).continuous).trans δ)).Homotopic
              (δ.trans γ')

#check MissingDiskSpineComparison
#check MissingSpineCollapse
#check MissingRoundMeridianTransport

end Planar
