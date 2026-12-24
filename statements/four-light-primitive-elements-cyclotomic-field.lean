import Mathlib

/-!
# Primitive elements with four terms in 𝔽₂[x]/(1 + x + ⋯ + x^(p-1))

Source: https://mathoverflow.net/questions/516565 (the question)

Put `p` lights around a circle, numbered `0, …, p - 1`, where `p > 5` is prime. Let `C_p` consist
of the patterns with an even number of lights on. To add two patterns, add their entries modulo 2.
To multiply them, start with all lights off and toggle position `a + b (mod p)` for each pair of
lit positions `a` and `b`, one from each pattern. For some primes `p`, `C_p` is a field: this
happens exactly when the powers of 2 run through all nonzero residues modulo `p`. The zero of
`C_p` is all lights off; its multiplicative identity has every light except `0` on.

Question: whenever `C_p` is a field, must there be a four-light pattern `A` whose powers
`A, A², A³, …` include every arrangement with a positive even number of lights on? That is, does
`C_p` have a four-light generator?

The Left to Solve page states the same question as follows. Let `p > 5` be a prime for which 2 is
a primitive root modulo `p`; equivalently `Φ_p(x) = 1 + x + ⋯ + x^(p-1)` is irreducible over `𝔽₂`
and `K_p = 𝔽₂[x]/(Φ_p) ≅ 𝔽_(2^(p-1))`. Is there always a set `S ⊂ {0, 1, …, p - 1}` with
`|S| = 4` such that `∑_{a ∈ S} x^a` generates the multiplicative group `K_pˣ`?

Conventions:
- Polarity: `main` is the affirmative answer, the proposition the question asks about. A
  disproof gives a prime `p > 5` with 2 a primitive root modulo `p` for which no four-term sum
  generates `K_pˣ`.
- `p : ℕ` with `p.Prime` and `5 < p`, as in the source.
- The condition that `C_p` is a field is stated in the source's own equivalent form, the powers of
  2 run through all nonzero residues modulo `p` (2 is a primitive root modulo `p`), as
  `orderOf (2 : ZMod p) = p - 1`.
- The ring `C_p` is modelled by `K_p = AdjoinRoot (Polynomial.cyclotomic p (ZMod 2))` as on the
  Left to Solve page, with `x = AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))`; for prime `p`,
  `Polynomial.cyclotomic_prime` gives `Φ_p = ∑ i ∈ Finset.range p, X ^ i`. The pattern with lit set
  `A` corresponds to `∑_{a ∈ A} x^a`: `C_p` is the augmentation ideal of `𝔽₂[ℤ/p] = 𝔽₂[x]/(x^p - 1)`,
  and reduction modulo `Φ_p` maps it isomorphically, as a ring, onto `K_p`, sending the identity of
  `C_p` (every light but `0` on) to `1` and the patterns with a positive even number of lights on
  onto the nonzero elements of `K_p`.
- A four-light pattern is `S : Finset ℕ` with `S ⊆ Finset.range p` (so `S ⊆ {0, …, p - 1}`) and
  `S.card = 4`; its element of `K_p` is `∑ a ∈ S, x ^ a`.
- Generation is stated as in the source: every nonzero `y : K_p` equals `A ^ n` for some `n ≥ 1`
  (one of `A, A², A³, …`), where `A = ∑ a ∈ S, x ^ a`.

Not stated here: the side remarks of the source that two lights never suffice and that the asker
checked every such prime `5 < p ≤ 269` (for example `A = {0, 1, 2, 4}` when `p = 11`).

Credit: @cenyejinxi
-/

namespace OMA.S_four_light_primitive_elements_cyclotomic_field

theorem main :
    ∀ p : ℕ, p.Prime → 5 < p → orderOf (2 : ZMod p) = p - 1 →
      ∃ S : Finset ℕ, S ⊆ Finset.range p ∧ S.card = 4 ∧
        ∀ y : AdjoinRoot (Polynomial.cyclotomic p (ZMod 2)), y ≠ 0 →
          ∃ n : ℕ, 0 < n ∧
            (∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ a) ^ n = y := by
  sorry

end OMA.S_four_light_primitive_elements_cyclotomic_field
