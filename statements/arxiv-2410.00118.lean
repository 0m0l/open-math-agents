import Mathlib

/-!
# A convolution identity with Pochhammer symbols, harmonic numbers and the digamma function

Source: https://arxiv.org/abs/2410.00118, equation (eq:limitconv) in the proof sketch of Lemma
lem:modrel (Andrea Brini and Yannik Schuler, "Refined Gromov-Witten invariants").

The proof of the lemma reduces a relation between generating functions to the convolution
identity, for every integer d ≥ 1,
Σ_{k=0}^{d-1} 1/(d-k) · (1/3)_k (2/3)_k / (k!)^2
  = (3d)! (2 H_d + 1/d + 3 ψ(3d) - 3 ψ(d+1)) / (3^{3d} (d!)^3),
where (x)_k = Γ(x+k)/Γ(x) is the Pochhammer symbol, H_d the d-th harmonic number and ψ = ψ^{(0)}
the digamma function. The paper only sketches a proof (by a hypergeometric regularisation).

Stated here over ℂ: (x)_k is written as the product Π_{i<k} (x + i) (equal to Γ(x+k)/Γ(x) for
x = 1/3, 2/3), H_d is Mathlib's `harmonic d`, and ψ is `Complex.digamma` (the logarithmic
derivative of `Complex.Gamma`).

Credit: @yhay81

Not stated: Lemma lem:modrel itself (the relations A^2 D = X and E = (D - X)/2), the
regularised hypergeometric identity of the sketch, and the abstract's conjectures.
-/

namespace OMA.S_arxiv_2410_00118

theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ Finset.range d, 1 / ((d : ℂ) - k) *
          ((∏ i ∈ Finset.range k, (1 / 3 + (i : ℂ))) * (∏ i ∈ Finset.range k, (2 / 3 + (i : ℂ))) /
            ((k.factorial : ℂ) ^ 2)) =
        ((3 * d).factorial : ℂ) * (2 * (harmonic d : ℂ) + 1 / d + 3 * Complex.digamma (3 * d) -
          3 * Complex.digamma (d + 1)) / (3 ^ (3 * d) * (d.factorial : ℂ) ^ 3) := by
  sorry

end OMA.S_arxiv_2410_00118
