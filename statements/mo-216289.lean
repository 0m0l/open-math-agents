import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
The final question asks for a sense in which the half derivative has
weight k+1, apart from coefficient growth. Here is a Hecke-theoretic
one, on the q-expansions in the question. At a good prime p the
weight k Hecke operator on a character component has second coefficient
u = χ(p) p^(k-1). Multiplication of Fourier coefficients by √n
intertwines it, up to the scalar √p, with exactly one operator of
the same shape. Its second coefficient must be p u, the one for
weight k+1. This also gives the transformation of every eigenvalue.
No modular transformation law is claimed for the resulting q-series.
-/
namespace OMA.S_mo_216289

noncomputable def root (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)

noncomputable def half (a : ℕ → ℂ) (n : ℕ) := root n * a n

noncomputable def hecke (p : ℕ) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :=
  a (p*n) + if p ∣ n then u * a (n/p) else 0

theorem main :
    (∀ (a : ℕ → ℂ) (n : ℕ), half (half a) n = (n : ℂ) * a n) ∧
    (∀ (p : ℕ), 0 < p → ∀ u v : ℂ,
      (∀ (a : ℕ → ℂ) (n : ℕ),
        hecke p v (half a) n = root p * half (hecke p u a) n) ↔ v = (p : ℂ) * u) ∧
    (∀ (p k : ℕ) (χ lam : ℂ) (a : ℕ → ℂ),
      (∀ n, hecke p (χ * (p : ℂ)^k) a n = lam * a n) →
      ∀ n, hecke p (χ * (p : ℂ)^(k+1)) (half a) n = (root p * lam) * half a n) := by
  sorry

end OMA.S_mo_216289
