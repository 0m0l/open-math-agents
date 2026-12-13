import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit stationary scattering matrix on the line

Source: https://mathoverflow.net/questions/345869
Credit: @yuanli19960805

We use the stationary definition at positive energy. Order both incoming
and outgoing coefficients by momentum (+p,−p). In particular the image of
the positive momentum plane wave is the output for input (1,0).

V is given on [l,r] and extended by zero outside it. The equation for the
Cauchy data (ψ,φ) is ψ' = φ, φ' = (2mV−p²)ψ. Its weak form below tests both
rows on arbitrary subintervals, allowing integrable potentials with jumps.
The free waves outside are fixed by matching values and first derivatives.

For clarity we give independent integral and matching descriptions.
In the stationary wave relations the two amplitudes, multiplied by 2ip,
are exp(∓ipx)(ipψ ± φ). Their integral terms use the outgoing free Green
kernel in the incoming relation and its incoming counterpart in the
outgoing relation. Adding the two equations after restoring the phases and
dividing by 2ip gives the usual Lippmann–Schwinger formula. The stationary
S relation equates the interacting waves from the two data sets. This
avoids applying Hilbert-space operators to non-square-integrable waves.

The second assertion evaluates the entire matrix for the rectangular
barrier in the question, including the threshold p² = 2mV₀.
-/

namespace OMA.S_mo_345869

open Set MeasureTheory

abbrev Pair := ℂ × ℂ

noncomputable def z (p : ℝ) : ℂ := Complex.I * p
noncomputable def wave (k : ℂ) (x : ℝ) := Complex.exp (k*x)
noncomputable def q (m p v : ℝ) := p^2 - 2*m*v

def Solves (m p l r : ℝ) (V : ℝ → ℝ) (ψ φ : ℝ → ℂ) : Prop :=
  IntervalIntegrable V volume l r ∧ ContinuousOn ψ (Icc l r) ∧ ContinuousOn φ (Icc l r) ∧
  ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, ∀ f g df dg : ℝ → ℂ, Continuous df → Continuous dg →
    (∀ x, HasDerivAt f (df x) x) → (∀ x, HasDerivAt g (dg x) x) →
    (f b * ψ b + g b * φ b) - (f a * ψ a + g a * φ a) =
      ∫ x in a..b, (df x - g x * (q m p (V x) : ℂ)) * ψ x + (dg x + f x) * φ x

def FreeAt (p x : ℝ) (ψ φ : ℝ → ℂ) (u v : ℂ) : Prop :=
  ψ x = wave (z p) x * u + wave (-z p) x * v ∧
  φ x = z p * (wave (z p) x * u - wave (-z p) x * v)

def Matched (p l r : ℝ) (ψ φ : ℝ → ℂ) (U A : Pair) : Prop :=
  FreeAt p l ψ φ U.1 A.2 ∧ FreeAt p r ψ φ A.1 U.2

noncomputable def source (m : ℝ) (k : ℂ) (V : ℝ → ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  2*m * wave k x * V x * ψ x

def Waves (m p l r : ℝ) (V : ℝ → ℝ) (ψ φ : ℝ → ℂ) (a b : ℝ) (U : Pair) : Prop :=
  ∀ x ∈ Icc l r,
    wave (-z p) x * (z p * ψ x + φ x) =
      2*z p * U.1 + ∫ y in a..x, source m (-z p) V ψ y ∧
    wave (z p) x * (z p * ψ x - φ x) =
      2*z p * U.2 - ∫ y in b..x, source m (z p) V ψ y

def Scatters (m p l r : ℝ) (V : ℝ → ℝ) (U A : Pair) : Prop :=
  ∃ ψ φ, Solves m p l r V ψ φ ∧ Waves m p l r V ψ φ l r U ∧ Waves m p l r V ψ φ r l A

noncomputable def C (d x : ℝ) :=
  if d < 0 then Real.cosh (Real.sqrt (-d)*x) else Real.cos (Real.sqrt d*x)

noncomputable def S (d x : ℝ) :=
  if d < 0 then Real.sinh (Real.sqrt (-d)*x) / Real.sqrt (-d)
  else if d = 0 then x else Real.sin (Real.sqrt d*x) / Real.sqrt d

noncomputable def denominator (p d a : ℝ) : ℂ :=
  2*z p * C d a + ((d : ℂ) - z p ^ 2) * S d a

noncomputable def barrier (p d a : ℝ) (U : Pair) : Pair :=
  let e := wave (-z p) a
  let R := -((d : ℂ) + z p ^ 2) * S d a
  let D := denominator p d a
  (e * ((2*z p * U.1 + R * (e*U.2)) / D),
    (R * U.1 + 2*z p * (e*U.2)) / D)

theorem main :
    (∀ m p l r : ℝ, 0 < m → 0 < p → l < r →
      ∀ (V : ℝ → ℝ) (ψ φ : ℝ → ℂ) (U A : Pair), Solves m p l r V ψ φ →
        ((Waves m p l r V ψ φ l r U ∧ Waves m p l r V ψ φ r l A) ↔ Matched p l r ψ φ U A) ∧
        (Matched p l r ψ φ U A →
          A.1 = U.1 + (∫ y in l..r, source m (-z p) V ψ y) / (2*z p) ∧
          A.2 = U.2 + (∫ y in l..r, source m (z p) V ψ y) / (2*z p))) ∧
    (∀ m p v a : ℝ, 0 < m → 0 < p → 0 < v → 0 < a →
      denominator p (q m p v) a ≠ 0 ∧
        ∀ U A, Scatters m p 0 a (fun _ => v) U A ↔ A = barrier p (q m p v) a U) := by
  sorry

end OMA.S_mo_345869
