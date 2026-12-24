import Mathlib

/-!
# Changes in Ritz values bounded by sines of angles times spectral spread

Source: A. V. Knyazev and M. E. Argentati, Rayleigh–Ritz majorization error bounds with
applications to FEM, SIAM J. Matrix Anal. Appl. 31 (2010) (the conjecture); P. Massey,
D. Stojanoff and S. Zárate, The spectral spread of Hermitian matrices, arXiv:2012.09018
(the bound with `θⱼ` in place of `sin θⱼ`).
Problem: https://lefttosolve.com/cs/p/g-knyazev-argentati-sine
Credit: @nlhoahiep

Let `A` be a `d × d` Hermitian matrix and `X, Y` two `d × k` matrices with orthonormal columns.
Let `θ₁ ≥ … ≥ θ_k` be the principal angles between their ranges and `sⱼ = λⱼ(A) - λ_{d-j+1}(A)`
for `j ≤ d/2` (`0` for larger `j`). Prove (or refute) that for each `m ≤ k` the sum of the `m`
largest `|λᵢ(X*AX) - λᵢ(Y*AY)|` is at most `∑_{j ≤ m} sⱼ sin θⱼ`.

Conventions:
* Matrices are complex; `X*` is the conjugate transpose. `λ₁(B) ≥ λ₂(B) ≥ …` are the eigenvalues
  of a Hermitian `B` in decreasing order, with multiplicity (`eigs B` lists them, 0-based).
* The cosines of the principal angles are the singular values of `X* Y`, so
  `sin² θ = 1 - μ` for the eigenvalues `μ` of `(X* Y)* (X* Y)`; the largest angle corresponds to the
  smallest `μ`. `sines` lists `sin θ₁ ≥ … ≥ sin θ_k`.
* `main` states the inequality for all `d, k, A, X, Y` and `m ≤ k`. Its negation answers the
  question too.
-/

namespace OMA.S_g_knyazev_argentati_sine

open Matrix

/-- The eigenvalues of a Hermitian matrix in decreasing order, with multiplicity. -/
noncomputable def eigs {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hB.eigenvalues).sort (· ≤ ·)).reverse

/-- The sines of the principal angles between the ranges of `X` and `Y`, in decreasing order. -/
noncomputable def sines {d k : ℕ} (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian) : List ℝ :=
  ((Finset.univ.val.map hM.eigenvalues).sort (· ≤ ·)).map fun μ => Real.sqrt (1 - μ)

/-- The sum of the `m` largest entries of a list of reals. -/
noncomputable def topSum (l : List ℝ) (m : ℕ) : ℝ :=
  (((l : Multiset ℝ).sort (· ≤ ·)).reverse.take m).sum

/-- The spectral spread `sⱼ = λⱼ(A) - λ_{d-j+1}(A)` for `1 ≤ j ≤ d/2`, `0` otherwise. -/
noncomputable def spread {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) (j : ℕ) : ℝ :=
  if 1 ≤ j ∧ 2 * j ≤ d then (eigs A hA).getD (j - 1) 0 - (eigs A hA).getD (d - j) 0 else 0

/-- The Knyazev–Argentati sine bound for the changes in Ritz values. (A proof of the negation
answers the question too.) -/
theorem main : ∀ (d k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin k) ℂ)
    (hA : A.IsHermitian) (hX : (Xᴴ * A * X).IsHermitian) (hY : (Yᴴ * A * Y).IsHermitian)
    (hM : ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).IsHermitian), Xᴴ * X = 1 → Yᴴ * Y = 1 → ∀ m ≤ k,
      topSum ((List.finRange k).map fun i =>
          |(eigs _ hX).getD i 0 - (eigs _ hY).getD i 0|) m ≤
        ∑ j ∈ Finset.range m, spread A hA (j + 1) * (sines X Y hM).getD j 0 := by
  sorry

end OMA.S_g_knyazev_argentati_sine
