import Mathlib

/-!
# The logarithm over the field with one element

Source: https://mathoverflow.net/questions/161705
Reference: Yuri I. Manin, *Cyclotomy and analytic geometry over F₁*,
https://arxiv.org/abs/0809.1564, Sections 2.1–2.4 and 2.6.
Credit: @kent234535

In Manin's one-variable integral model, an analytic function is a compatible
family of polynomial residues modulo the products of the first cyclotomic
factors q^j - 1. A root of unity of order dividing n is a zero of the
nth product. Its value can therefore be read from any polynomial
representative at level n or above. These evaluations are natural in the
coefficient extension. At q = 1, the nth product is divisible by (q - 1)^n,
so the same residues give an integral Taylor expansion.

The source's discussion proposes integrating dq/q as the analogue of the
usual logarithm. In the coordinate X = q - 1 this asks for a primitive
with value zero at X = 0 and derivative 1/(1 + X). Such a primitive is
already impossible in the integral Taylor ring. With rational coefficients
the formal germ at q = 1 is the alternating series with coefficient
(-1)^(n-1)/n in degree n > 0.
-/

namespace OMA.S_mo_161705

open scoped Polynomial
open Ideal.Quotient

/-- The product of q^j - 1 for 1 ≤ j ≤ n, in the coordinate X = q - 1. -/
noncomputable def cyclotomicProduct : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => cyclotomicProduct n * ((1 + Polynomial.X) ^ (n + 1) - 1)

/-- The level n ideal defining the cyclotomic completion. -/
noncomputable def cyclotomicIdeal (n : ℕ) : Ideal ℤ[X] :=
  Ideal.span {cyclotomicProduct n}

/-- Reduction from level m to level n, where every factor at level n occurs at level m. -/
noncomputable def transition {m n : ℕ} (h : n ≤ m) :
    (ℤ[X] ⧸ cyclotomicIdeal m) →+* (ℤ[X] ⧸ cyclotomicIdeal n) :=
  factor ((show Antitone cyclotomicIdeal from by
    apply antitone_nat_of_succ_le
    intro k
    simp only [cyclotomicIdeal, Ideal.span_singleton_le_span_singleton]
    exact ⟨_, rfl⟩) h)

/-- The integral Habiro ring, with operations inherited from the product of quotient rings. -/
noncomputable def habiroRing : Subring (∀ n : ℕ, ℤ[X] ⧸ cyclotomicIdeal n) where
  carrier := {f | ∀ m n (h : n ≤ m),
    transition h (f m) = f n}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg m n h
    change transition h (f m + g m) = f n + g n
    rw [map_add, hf m n h, hg m n h]
  mul_mem' := by
    intro f g hf hg m n h
    change transition h (f m * g m) = f n * g n
    rw [map_mul, hf m n h, hg m n h]
  neg_mem' := by
    intro f hf m n h
    change transition h (-f m) = -f n
    rw [map_neg, hf m n h]

/-- Taylor expansion at q = 1. The coefficient of X^n is read at level n + 1. -/
noncomputable def taylorAtOne (f : habiroRing) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Quotient.out (f.val (n + 1))).coeff n

/-- Evaluation from level n at a root with ζ^n = 1 and n > 0. -/
noncomputable def rootValue {A : Type} [CommRing A]
    (f : habiroRing) (ζ : A) (n : ℕ) : A :=
  (Quotient.out (f.val n)).eval₂ (Int.castRingHom A) (ζ - 1)

/-- In the identity coordinate, a normalized primitive of dq/q. -/
def IsLog {R : Type} [CommRing R] (f : PowerSeries R) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧
    (1 + PowerSeries.X) * PowerSeries.derivative R f = 1

/-- The formal logarithm germ over the rationals. -/
noncomputable def rationalLog : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n - 1) / n

/-- Habiro values and Taylor coefficients stabilize, and the rational logarithm
germ has no integral Habiro realization. -/
theorem main :
    (∀ (f : habiroRing) (n m : ℕ) (p : ℤ[X]), n < m →
      Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m →
      PowerSeries.coeff n (taylorAtOne f) = p.coeff n) ∧
    (∀ (f : habiroRing) (A : Type) [CommRing A] (ζ : A) (n m : ℕ) (p : ℤ[X]),
      0 < n → n ≤ m → ζ ^ n = 1 →
      Ideal.Quotient.mk (cyclotomicIdeal m) p = f.val m →
      rootValue f ζ n = p.eval₂ (Int.castRingHom A) (ζ - 1)) ∧
    (¬ ∃ f : habiroRing, IsLog (taylorAtOne f)) ∧
    IsLog rationalLog ∧ (∀ f : PowerSeries ℚ, IsLog f → f = rationalLog) := by
  sorry

end OMA.S_mo_161705
