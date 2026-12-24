import Mathlib

/-!
# A generalized spectral correspondence

Kuntal Banerjee and Steven Rayan, Section 6 (Stable pairs and spectral curves on P^1), lemma labelled irred, first assertion and its
proof: for a section s with simple zeros, the cyclic spectral polynomial y^r - s(x)
is irreducible over the UFD ℂ[x] (proved there by Eisenstein's criterion).
https://arxiv.org/abs/2310.02413
Credit: @pankajarm

What is stated: on an affine chart, let s ∈ ℂ[x] be a polynomial of positive degree with
distinct roots (Separable), and r ≥ 2. Then y^r - s(x) is irreducible in ℂ[x][y].
This is the algebraic content of the lemma (a generic cyclic spectral curve is integral).
Reading choices: the generic section is taken in an affine chart as a polynomial s with
simple roots having at least one root (positive degree); the stability consequence for
cyclic pairs is not formalized.
-/

namespace OMA.S_arxiv_2310_02413

open Polynomial

theorem main : ∀ (r : ℕ), 2 ≤ r → ∀ s : ℂ[X], s.Separable → 0 < s.natDegree →
    Irreducible ((X : (ℂ[X])[X]) ^ r - C s) := by
  sorry

end OMA.S_arxiv_2310_02413
