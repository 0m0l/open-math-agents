import Mathlib

/-!
# A formal implicit function theorem for one scalar differential equation

Source: https://mathoverflow.net/questions/472573
Credit: @samuelkahessay

The question asks for a precise algebraic sense under suitable regularity
conditions. We give both a linear answer and an exact test for the stronger
ring interpretation, using ordinary multiplication of solutions.

Write K[[x,y]] as K[[x]][[y]]. Take an order m equation at a point where
the coefficient of the pure m-th y derivative is a unit (noncharacteristic
Cauchy line). After division, put all the other terms on the right. We
allow arbitrary formal series as coefficients, including normalized
polynomial coefficients. The array also allows terms of larger total
order with strictly lower y order, e.g. evolution equations. To use only
terms of total order at most m, set a j i to zero when i+j > m.

Over any characteristic-zero field, each prescribed right hand side and
m initial series determine exactly one solution. Thus the homogeneous
space has m series as canonical linear coordinates, which can be interlaced
into one series. The kernel is a unital subalgebra exactly in order one
with vanishing term of order zero. In that case restriction to y=0 is
itself an algebra isomorphism. No convergence is assumed.
For any positive normal order the homogeneous Cauchy parametrization
itself is bijective exactly in characteristic zero.

The classical Cauchy–Kovalevskaya theorem motivates the noncharacteristic
condition. Compare C. Schnell, D-modules, Theorem 15.3, for analytic data.
-/

namespace OMA.S_mo_472573

open PowerSeries
noncomputable section

universe u

abbrev Series (K : Type u) [Field K] := PowerSeries (PowerSeries K)

abbrev Coeffs (K : Type u) [Field K] (m : ℕ) := Fin m → Fin (m+1) → Series K

variable {K : Type u} [Field K] {m : ℕ}

/-- The i-th x derivative acts coefficientwise in y. -/
def dx (i : ℕ) (f : Series K) : Series K :=
  PowerSeries.mk fun n => (derivative K)^[i] (coeff n f)

/-- All terms with fewer than m normal derivatives. -/
def lower (a : Coeffs K m) (f : Series K) : Series K :=
  ∑ j : Fin m, ∑ i : Fin (m+1),
    a j i * dx i.val ((derivative (PowerSeries K))^[j.val] f)

def op (a : Coeffs K m) (f : Series K) : Series K :=
  (derivative (PowerSeries K))^[m] f - lower a f

/-- Initial Taylor coefficients in the y direction. -/
def traces (m : ℕ) (f : Series K) (j : Fin m) : PowerSeries K := coeff j.val f

/-- A literal one-variable power series algebra, with isomorphism given
by restriction to the initial line. -/
def literal (a : Coeffs K m) : Prop :=
  ∃ S : Subalgebra K (Series K), (∀ f, f ∈ S ↔ op a f = 0) ∧
    ∃ e : S ≃ₐ[K] PowerSeries K, ∀ f : S, e f = constantCoeff (f : Series K)

theorem main : ∀ (K : Type u) [Field K] (m : ℕ) [NeZero m] (a : Coeffs K m),
    ((∀ d, ∃! f : Series K, op a f = 0 ∧ traces m f = d) ↔ CharZero K) ∧
    (CharZero K →
      (∀ (b : Series K) d, ∃! f : Series K, op a f = b ∧ traces m f = d) ∧
      (∃ S : Submodule K (Series K), (∀ f, f ∈ S ↔ op a f = 0) ∧
        Nonempty (S ≃ₗ[K] PowerSeries K)) ∧
      ((∀ f, op a f = 0 → op a (f*f) = 0) ↔ m = 1 ∧ op a 1 = 0) ∧
      (literal a ↔ m = 1 ∧ op a 1 = 0)) := by
  sorry

end
end OMA.S_mo_472573

