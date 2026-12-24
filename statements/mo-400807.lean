import Mathlib

/-!
# Non-Isomorphic Banach k-Algebras K_r and K_s with Identical Underlying k-Algebra

Source: https://mathoverflow.net/q/400807 (comment [2] on the question)
Credit: @yhay81

The question asks why Berkovich uses atlases when defining analytic spaces. In comment [2],
Jakob Werner explains that for non-strictly analytic spaces, the forgetful functor to
locally ringed spaces is not fully faithful: for a trivially valued field `k` and
`0 < r < s < 1`, the Berkovich fields `K_r` and `K_s` (from the example after Def. 2.1.1
of Berkovich's book) agree as abstract `k`-algebras (hence their one-point spectra agree
as locally ringed spaces), but not as Banach `k`-algebras (there is no bounded `k`-algebra
isomorphism between them).

Conventions in Mathlib:
- Let `k` be a field (`[Field k] [CharZero k] [IsAlgClosed k]`, e.g., `k = ℂ`) with the
  trivial absolute value (`0 ↦ 0`, nonzero `c ↦ 1`), and let `r, s : ℝ` satisfy
  `0 < r ∧ r < s ∧ s < 1`.
- For trivially valued `k` and `0 < r < 1`, the completed Laurent algebra
  `K_r = k{r⁻¹ T, r T⁻¹}` consists of formal Laurent series `f : LaurentSeries k`
  (`HahnSeries ℤ k`, since `|a_n| r^n → 0` as `|n| → ∞` forces `a_n = 0` for `n ≪ 0`
  and holds automatically as `n → +∞`), equipped with the non-Archimedean multiplicative
  norm `valNorm r f := if f = 0 then 0 else r ^ f.order`.
- `theorem main` proves that for any `0 < r < s < 1` and any `[Field k] [CharZero k] [IsAlgClosed k]`:
  1. For each `t ∈ {r, s}`, `valNorm t` is a non-Archimedean multiplicative norm on
     `LaurentSeries k` extending the trivial absolute value on `k`, with `valNorm t T = t`
     (where `T = HahnSeries.single 1 1`), and `(LaurentSeries k, valNorm t)` is
     Cauchy-complete (hence a Banach `k`-algebra field).
  2. The underlying `k`-algebras are identical (isomorphic via `AlgEquiv.refl`), and the
     Zariski spectrum `PrimeSpectrum (LaurentSeries k)` is a singleton (hence the spectra
     of `K_r` and `K_s` are isomorphic as locally ringed spaces).
  3. The identity `k`-algebra map `K_r → K_s` is unbounded, and moreover NO `k`-algebra
     isomorphism `φ : LaurentSeries k ≃ₐ[k] LaurentSeries k` is bounded from
     `(LaurentSeries k, valNorm r)` to `(LaurentSeries k, valNorm s)`
     (i.e. `¬ ∃ C : ℝ, ∀ f, valNorm s (φ f) ≤ C * valNorm r f`). In particular, `K_r` and
     `K_s` are not isomorphic as Banach `k`-algebras (neither boundedly, contractively,
     nor isometrically).

We do not formalize Berkovich's notion of atlases or nets, nor the full category of
non-strictly `k`-analytic spaces.
-/

open scoped Classical

namespace OMA.S_mo_400807

/-- The `r`-adic non-Archimedean norm on `LaurentSeries k` (for trivially valued `k` and
`0 < r < 1`): `0 ↦ 0`, nonzero `f ↦ r ^ f.order`. -/
noncomputable def valNorm {k : Type*} [Field k] (r : ℝ) (f : LaurentSeries k) : ℝ :=
  if f = 0 then 0 else r ^ f.order

/-- A sequence in `LaurentSeries k` is Cauchy with respect to `valNorm r`. -/
def IsValCauchy {k : Type*} [Field k] (r : ℝ) (u : ℕ → LaurentSeries k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → valNorm r (u m - u n) < ε

/-- Convergence of a sequence in `LaurentSeries k` with respect to `valNorm r`. -/
def ValTendsto {k : Type*} [Field k] (r : ℝ) (u : ℕ → LaurentSeries k) (L : LaurentSeries k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → valNorm r (u n - L) < ε

/-- Properties making `(LaurentSeries k, valNorm r)` a complete non-Archimedean
Banach `k`-algebra extending the trivial absolute value on `k`. -/
def IsBerkovichLaurentNorm {k : Type*} [Field k] (r : ℝ) : Prop :=
  (∀ f : LaurentSeries k, 0 ≤ valNorm r f) ∧
  (∀ f : LaurentSeries k, valNorm r f = 0 ↔ f = 0) ∧
  (∀ f g : LaurentSeries k, valNorm r (f * g) = valNorm r f * valNorm r g) ∧
  (∀ f g : LaurentSeries k, valNorm r (f + g) ≤ max (valNorm r f) (valNorm r g)) ∧
  (∀ c : k, valNorm r (HahnSeries.C c) = if c = 0 then 0 else 1) ∧
  valNorm r (HahnSeries.single (1 : ℤ) (1 : k)) = r ∧
  (∀ u : ℕ → LaurentSeries k, IsValCauchy r u → ∃ L : LaurentSeries k, ValTendsto r u L)

theorem main : ∀ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {r s : ℝ}, 0 < r → r < s → s < 1 → IsBerkovichLaurentNorm (k := k) r ∧ IsBerkovichLaurentNorm (k := k) s ∧ Subsingleton (PrimeSpectrum (LaurentSeries k)) ∧ Nonempty (PrimeSpectrum (LaurentSeries k)) ∧ (∀ φ : LaurentSeries k ≃ₐ[k] LaurentSeries k, ¬ ∃ C : ℝ, ∀ f : LaurentSeries k, valNorm s (φ f) ≤ C * valNorm r f) := by sorry

end OMA.S_mo_400807
