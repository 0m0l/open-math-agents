import Mathlib

/-!
# MO 308001: the one-index contraction of the symmetric tensor of su(N)

Source: https://mathoverflow.net/questions/308001
Credit: @mjkang-estrella

The question. Let `T^a`, `a = 1, …, N² - 1`, be generators of `su(N)` in the defining
representation, normalized by `Tr(T^a T^b) = δ^{ab}/2`, and define the totally symmetric tensor
`d^{abc}` by `{T^a, T^b} = δ^{ab} I / N + d^{abc} T^c` (summed over `c`). It is known that
`d^{abc} d^{abh} = (N² - 4)/N δ^{ch}`. Question 1 asks whether there is a simple expression, in
terms of `N`, for the contraction over one index `d^{abc} d^{agh}`; question 2 asks for a simple
expression for `d^{abc}` itself.

Answer formalized here (question 1 only; question 2 is not addressed, since `d^{abc}` depends on
the choice of generators). Part one of `main` checks that `d^{abc} = 2 Tr({T^a, T^b} T^c)` gives
the expansion of the anticommutator defining `d`. Part two gives the general formula
`d^{abc} d^{agh} = 2 Tr({T^b, T^c} {T^g, T^h}) - (2/N) δ^{bc} δ^{gh}`, a trace of four
generators. Part three shows that for every `N ≥ 3` there is no expression in Kronecker deltas:
no numbers `α, β, γ` satisfy
`d^{abc} d^{agh} = α δ^{bc} δ^{gh} + β δ^{bg} δ^{ch} + γ δ^{bh} δ^{cg}` for all indices
(for `N = 2` the anticommutator of two Pauli generators is a multiple of `I`, so `d = 0` and the
zero expression works; this case is not part of `main`).

Status on MathOverflow: the one answer is marked partial and only points to a reference for the
fully symmetrized version of the contraction; question 1 is not settled there.

Encoding choices.
* Generators are a family `T : Fin (N^2 - 1) → Matrix (Fin N) (Fin N) ℂ` of Hermitian traceless
  matrices with `Tr(T^a T^b) = δ^{ab}/2` such that every Hermitian traceless matrix is a real
  linear combination of them (that is, they form an orthonormal basis of `su(N)` in the physics
  convention).
* `acomm A B = A B + B A` is the anticommutator, `delta a b` the Kronecker delta, and
  `d T a b c = 2 Tr({T^a, T^b} T^c)`; repeated indices are summed explicitly.
-/

namespace OMA.S_mo_308001

open Matrix

/-- The anticommutator `{A, B} = A B + B A`. -/
def acomm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := A * B + B * A

/-- The Kronecker delta. -/
def delta {n : ℕ} (a b : Fin n) : ℂ := if a = b then 1 else 0

/-- `T` is a family of generators of `su(N)` normalized by `Tr(T^a T^b) = δ^{ab}/2`. -/
def IsGenerators (N : ℕ) (T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ a, (T a).IsHermitian) ∧ (∀ a, (T a).trace = 0) ∧
  (∀ a b, (T a * T b).trace = delta a b / 2) ∧
  (∀ X : Matrix (Fin N) (Fin N) ℂ, X.IsHermitian → X.trace = 0 →
    ∃ c : Fin (N ^ 2 - 1) → ℝ, X = ∑ a, (c a : ℂ) • T a)

/-- The symmetric tensor `d^{abc} = 2 Tr({T^a, T^b} T^c)`. -/
noncomputable def d {N : ℕ} (T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ)
    (a b c : Fin (N ^ 2 - 1)) : ℂ :=
  2 * (acomm (T a) (T b) * T c).trace

/-- The anticommutator expansion defining `d`, the trace formula for `d^{abc} d^{agh}`, and the
nonexistence of an expression in Kronecker deltas for `N ≥ 3`. -/
theorem main : ∀ (N : ℕ) (T : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ), IsGenerators N T →
    (∀ a b, acomm (T a) (T b) = (delta a b / N) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ∑ c, d T a b c • T c) ∧
    (∀ b c g h, ∑ a, d T a b c * d T a g h =
      2 * (acomm (T b) (T c) * acomm (T g) (T h)).trace - 2 / N * delta b c * delta g h) ∧
    (3 ≤ N → ¬ ∃ α β γ : ℂ, ∀ b c g h, ∑ a, d T a b c * d T a g h =
      α * delta b c * delta g h + β * delta b g * delta c h + γ * delta b h * delta c g) := by
  sorry

end OMA.S_mo_308001
