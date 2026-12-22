import Mathlib

/-!
# Multiplying by one power of `T` does not make the top-right entry divisible by `N`

Source: https://mathoverflow.net/questions/155958 (generalising Lemma II.5.9 of Mazur's
Eisenstein ideal paper), the answer. The answer asserts: if you take any
`[[a, b], [c p, d]] ∈ Γ₀(p)`, multiplication by a suitable power of `T = [[1, 1], [0, 1]]` will
make the top-right entry divisible by `N`.

Stated here, with `T^m = [[1, m], [0, 1]]`: for all natural `N`, `p` with `gcd(N, p) = 1` and
every integer matrix `M` of determinant `1` whose bottom-left entry is divisible by `p`, there is
an integer `m` such that `N` divides the top-right entry of `T^m M` or of `M T^m`.
(Multiplying on both sides at once is not considered.)

Credit: @yhay81
-/

namespace OMA.S_mo_155958

theorem main :
    ∀ N p : ℕ, N.Coprime p → ∀ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 → (p : ℤ) ∣ M 1 0 →
      ∃ m : ℤ, (N : ℤ) ∣ (!![1, m; 0, 1] * M) 0 1 ∨ (N : ℤ) ∣ (M * !![1, m; 0, 1]) 0 1 := by
  sorry

end OMA.S_mo_155958
