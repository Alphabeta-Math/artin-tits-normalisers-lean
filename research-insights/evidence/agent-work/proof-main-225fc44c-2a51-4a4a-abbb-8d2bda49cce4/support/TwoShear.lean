import Meridian
import Preparation

namespace Planar

/- Alphabeta 1.2 and 5.1. The actual straightening used in Planar is two
   shears, rather than the source's rotation followed by one shear. This
   centered family matches those exact shears and contracts through maps
   which fix the puncture and do not map any nonzero displacement to zero.
   In particular orientation alone is not used to assert a round-loop formula. -/
noncomputable def twoShearCore (x₀ s : ℝ) (q : Polynomial ℝ) (τ : ℝ) (v : ℂ) : ℂ :=
  Complex.ofReal (v.re + τ * s * v.im) +
    Complex.ofReal (v.im - τ * (q.eval (x₀ + (v.re + τ * s * v.im)) - q.eval x₀)) * Complex.I

theorem twoShearCore_ne (x₀ s : ℝ) (q : Polynomial ℝ) (τ : ℝ)
    {v : ℂ} (hv : v ≠ 0) : twoShearCore x₀ s q τ v ≠ 0 := by
  intro he
  have hx : v.re + τ * s * v.im = 0 := by
    simpa [twoShearCore] using congrArg Complex.re he
  have hy : v.im = 0 := by
    simpa [twoShearCore, hx] using congrArg Complex.im he
  apply hv
  apply Complex.ext
  · simpa [hy] using hx
  · exact hy

-- The first coordinate of the centered chart is the first coordinate AFTER
-- the horizontal shear, so it can be different from the original real part.
-- This explicit chart version permits that coordinate to be supplied.
noncomputable def chartAnchored (a : ℂ) (x₀ s : ℝ) (q : Polynomial ℝ) :
    Meridian.Anchored a where
  F := ⟨fun tv => a + twoShearCore x₀ s q (1 - (tv.1 : ℝ)) tv.2,
    by unfold twoShearCore; fun_prop⟩
  center t := by simp [twoShearCore]
  avoids t v hv := by
    intro he
    apply twoShearCore_ne x₀ s q (1 - (t : ℝ)) hv
    exact add_left_cancel (he.trans (add_zero a).symm)
  finish v := by
    change a + twoShearCore x₀ s q (1 - (1 : ℝ)) v = a + v
    simp only [sub_self, twoShearCore, zero_mul, add_zero, zero_sub, sub_zero]
    rw [Complex.re_add_im]

theorem chartAnchored_start (h : ℂ ≃ₜ ℂ) (s : ℝ) (q : Polynomial ℝ)
    (hh : ∀ z, h z = Complex.ofReal (z.re + s * z.im) +
      Complex.ofReal (z.im - q.eval (z.re + s * z.im)) * Complex.I)
    (p v : ℂ) :
    (chartAnchored (h p) (p.re + s * p.im) s q).F (0, v) = h (p + v) := by
  have hx : p.re + s * p.im + (v.re + s * v.im) =
      p.re + v.re + s * (p.im + v.im) := by ring
  change h p + twoShearCore (p.re + s * p.im) s q (1 - (0 : ℝ)) v = _
  simp only [hh, sub_zero, twoShearCore, one_mul, Complex.add_re, Complex.add_im, hx]
  apply Complex.ext <;> simp <;> ring

#print axioms twoShearCore_ne
#print axioms chartAnchored
#print axioms chartAnchored_start
end Planar
