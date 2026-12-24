import Mathlib

/-!
# Picard F_q-number of a rational elliptic surface: computing it from point counts

Source: https://mathoverflow.net/questions/359226
Question (quoted): "Is there a way to calculate the Picard $\mathbb{F}_q$-number of $\mathcal{E}$ (i.e., rank of
the Picard $\mathbb{F}_q$-group $\mathrm{Pic}(\mathcal{E})$) if I don't know the Mordell-Weil rank of
$\mathcal{E}$? I am mainly interested in the cases when $\mathcal{E}$ is a rational or K3 surface"
Proved here: let `F` be a linear map with `F^N = 1` for some `N ≥ 1` on a finite-dimensional `ℚ`-vector space `V`
(the action of Frobenius on `NS(E ⊗ F̄_q) ⊗ ℚ`), and let `pts n` be integers with
`pts n = 1 + q^(2n) + q^n · tr(F^n)` for `n ≥ 1` (the point counts `#E(F_{q^n})`). Then the dimension of the
space of `F`-invariant vectors equals `(1/N) · Σ_{n=1}^{N} (pts n - 1 - q^(2n)) / q^n`.
Relation to the question: for a rational (elliptic) surface over `F_q`, `H²` is spanned by divisor classes, so the
Lefschetz trace formula gives exactly the hypothesis on `pts`, Frobenius acts on `NS(Ē)` (rank 10) through a finite
Galois quotient, and the Picard `F_q`-number is the rank of the Frobenius-invariant part. The theorem is the
linear-algebra core of the answer "yes, in the rational case: from the finitely many point counts
`#E(F_{q^n})`, `1 ≤ n ≤ N`, without knowing the Mordell–Weil rank".
Not settled here: the geometric inputs (the trace formula for rational surfaces, finiteness of the Frobenius
action on `NS`, `rank Pic(E) = rank NS(Ē)^Frob` over a finite field) are not formalized but enter as the
modelling below; the K3 case (Frobenius of infinite order on `NS`, Tate conjecture) is not treated.
Modelling choices: `NS(Ē) ⊗ ℚ` is an arbitrary finite-dimensional `ℚ`-space `V` (dimension 10 in the rational
elliptic case); Frobenius is a `ℚ`-linear `F` with `F^N = 1`; the Picard `F_q`-number is
`finrank ℚ (ker (F - 1))`; the point counts are a function `pts : ℕ → ℤ` satisfying the trace formula for
`n ≥ 1`; `q > 1` is a natural number (a prime power in the application, not needed for the proof).
The sum over `n = 1..N` is written as `n + 1` for `n ∈ Finset.range N`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_359226

theorem main : ∀ {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (F : V →ₗ[ℚ] V) (N : ℕ), 0 < N → F ^ N = 1 →
    ∀ (q : ℕ), 1 < q → ∀ (pts : ℕ → ℤ),
    (∀ n : ℕ, 1 ≤ n →
      (pts n : ℚ) = 1 + (q : ℚ) ^ (2 * n) + (q : ℚ) ^ n * LinearMap.trace ℚ V (F ^ n)) →
    (Module.finrank ℚ (LinearMap.ker (F - 1)) : ℚ) =
      (1 / (N : ℚ)) * ∑ n ∈ Finset.range N,
        ((pts (n + 1) : ℚ) - 1 - (q : ℚ) ^ (2 * (n + 1))) / (q : ℚ) ^ (n + 1) := by
  sorry

end OMA.S_mo_359226
