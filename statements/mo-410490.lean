import Mathlib

/-
https://mathoverflow.net/questions/410490
Question by joaopa.
Credit: @MattGaiser

A Drinfeld F_q[T]-module over F_q[T] is determined by the image of T,
T + sum_{i=1}^r g_i tau^i, with g_r a unit and tau acting by q-th
power. Here q is the cardinality of the arbitrary finite field F, T is X,
and the coefficients g_i are encoded as a finitely supported sequence.
The exponential is the unique normalized q-additive power series
sum c_n z^(q^n) satisfying exp(Tz) = rho_T(exp z). Its coefficient
identity is written below over F(T); it expresses exactly that equation,
with c_0 = 1. The theorem asks for a module of arbitrary positive rank
whose exponential has infinitely many zero coefficients, for every
finite base field, without prescribing the rank or the zero indices.
-/

open Polynomial

namespace OMA.S_mo_410490

noncomputable def ModuleData (F : Type) [Field F] (r : ℕ) (g : ℕ → F[X]) : Prop :=
  0 < r ∧ g 0 = 0 ∧ IsUnit (g r) ∧ ∀ i, r < i → g i = 0

noncomputable def ExpCoefficients (F : Type) [Field F] [Fintype F]
    (g : ℕ → F[X]) (c : ℕ → RatFunc F) : Prop :=
  c 0 = 1 ∧ ∀ n, c n * (algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ n) =
    (algebraMap F[X] (RatFunc F) X) * c n +
      ∑ i ∈ (Finset.range (n + 1)).erase 0,
        (algebraMap F[X] (RatFunc F) (g i)) * c (n - i) ^ (Fintype.card F ^ i)

theorem main : ∀ (F : Type) [Field F] [Fintype F],
    ∃ (r : ℕ) (g : ℕ → F[X]) (c : ℕ → RatFunc F),
      ModuleData F r g ∧ ExpCoefficients F g c ∧ Set.Infinite {n | c n = 0} := by
  sorry

end OMA.S_mo_410490
