import Mathlib

/-!
# Binary words with a short rotation orbit

Source: https://arxiv.org/abs/1802.08097, the lemma on the rank of `K_0(R_{k,n})` (labelled
`lemma:rkn` in the LaTeX source) and its proof (Alexander Kuznetsov and Maxim Smirnov,
"On residual categories for Grassmannians")

The lemma says that the Grothendieck group of the residual category `R_{k,n}` of the
Grassmannian `G(k,n)` is free of rank
`R_{k,n} = - ∑_{d ∣ gcd(k,n), d > 1} μ(d) C(n/d, k/d)`.
Its proof identifies `R_{k,n}` with the number of Young diagrams in the `k × (n-k)` box whose
orbit under the cyclic `ℤ/nℤ`-action has length `< n`, encodes the diagrams as binary words of
length `n` with exactly `k` zeros (the action becomes cyclic rotation of the word), and
evaluates the count by Möbius inversion. This file states that combinatorial count.

Conventions: a binary word of length `n` with exactly `k` zeros is recorded by the set
`S ⊆ Fin n` of positions of its zeros; rotating the word by `j` places is the translation
`x ↦ x + j` of `Fin n` (addition modulo `n`). The orbit of the word has length `< n` exactly when
some rotation by `j` with `0 < j < n` fixes it. `μ` is `ArithmeticFunction.moebius`, and the
sum runs over the divisors `d > 1` of `gcd(k, n)`.

Not stated here: the category-theoretic part (the residual category and its Grothendieck
group), the identification of Young diagrams with words, and the paper's conjectures.
-/

namespace OMA.S_arxiv_1802_08097

/-- For `n ≥ 1`, the number of `k`-subsets `S` of `Fin n` fixed by some nontrivial rotation
equals `- ∑_{d ∣ gcd(k,n), d > 1} μ(d) C(n/d, k/d)`. -/
theorem main :
    ∀ n k : ℕ, 0 < n →
      (((Finset.univ : Finset (Finset (Fin n))).filter fun S =>
          S.card = k ∧ ∃ j : Fin n, 0 < (j : ℕ) ∧ S.image (fun x => x + j) = S).card : ℤ) =
        - ∑ d ∈ (Nat.gcd k n).divisors with 1 < d,
            ArithmeticFunction.moebius d * ((n / d).choose (k / d) : ℤ) := by
  sorry

end OMA.S_arxiv_1802_08097
