import OMAReductions.R_KummerVandiver_kummer_vandiver_R1

-- Credit: @Oceanswave

/-!
# Euler's `n`-th Power Non-Residue Criterion for Kummer–Vandiver Cyclotomic Units

`KummerVandiver.kummer_vandiver.R1.H2` asks that for every irregular prime-index pair `(p, r)`
other than `(37, 32)` (with `2 ≤ r ≤ p - 3`, `Even r`, `p ∣ (bernoulli r).num`), there exist
an auxiliary prime `q` with `p ∣ q - 1` and a primitive `p`-th root of unity `z : ZMod q` such
that the Buhler–Harvey–Hart–Ong cyclotomic-unit product `U(p, r, z)` satisfies
`U(p, r, z) ^ ((q - 1) / p) ≠ 1`.

This reduction reformulates the finite-field power test into the conceptual `p`-th power
non-residue statement and records `5 ≤ p` and `Odd p`:
* `H1`: **Euler's `n`-th Power Residue Criterion & Cyclotomic-Unit Non-Vanishing**:
  1. For any prime `q`, `n > 0` dividing `q - 1`, and `u : ZMod q` with `u ≠ 0`,
     `u ^ ((q - 1) / n) = 1` implies `∃ y : ZMod q, y ^ n = u`.
  2. For any prime `q`, odd `n ≥ 5`, `r : ℕ`, and primitive `n`-th root of unity `z : ZMod q`,
     the cyclotomic-unit product `∏ c ∈ Icc 1 ((n - 1) / 2), (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))`
     is nonzero in `ZMod q`.
* `H2`: **Irregular-Pair `p`-th Power Non-Residue Conjecture** for odd primes `p ≥ 5`: every
  irregular pair `(p, r) ≠ (37, 32)` admits an auxiliary prime `q ≡ 1 (mod p)` and primitive
  `p`-th root `z : ZMod q` for which the cyclotomic-unit product is not a `p`-th power in `ZMod q`.
-/

namespace OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1

/-- Euler's `n`-th power residue criterion in `ZMod q` and non-vanishing of the Kummer–Vandiver
cyclotomic-unit product for odd `n ≥ 5`. -/
def H1 : Prop :=
  (∀ (q n : ℕ) (u : ZMod q), q.Prime → 0 < n → n ∣ q - 1 → u ≠ 0 →
    u ^ ((q - 1) / n) = 1 → ∃ y : ZMod q, y ^ n = u) ∧
  (∀ (q n r : ℕ) (z : ZMod q), q.Prime → 5 ≤ n → Odd n → IsPrimitiveRoot z n →
    ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
      let d := (c * ((n + 1) / 2)) % n
      (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ≠ 0)

/-- Existence of a split auxiliary prime `q ≡ 1 (mod p)` and primitive `p`-th root `z : ZMod q`
making the cyclotomic-unit product a `p`-th power non-residue in `ZMod q`, for every irregular
pair `(p, r) ≠ (37, 32)` with odd prime `p ≥ 5`. -/
def H2 : Prop :=
  ∀ (p : ℕ+), p.Prime → 5 ≤ (p : ℕ) → Odd (p : ℕ) →
    let n : ℕ := p
    ∀ r : ℕ, 2 ≤ r → r ≤ n - 3 → Even r → (n : ℤ) ∣ (bernoulli r).num →
      ¬ (n = 37 ∧ r = 32) →
      ∃ q : ℕ, q.Prime ∧ n ∣ q - 1 ∧ ∃ z : ZMod q, IsPrimitiveRoot z n ∧
        ¬ ∃ y : ZMod q, y ^ n =
          (Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
            let d := (c * ((n + 1) / 2)) % n
            (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))

theorem main : H1 → H2 → OMA.R_KummerVandiver_kummer_vandiver_R1.H2 := by
  intro ⟨heuler, hne0⟩ h2
  dsimp only [OMA.R_KummerVandiver_kummer_vandiver_R1.H2]
  intro p hp r hr2 hrhi heven hbern hne37
  have hn5 : 5 ≤ (p : ℕ) := by omega
  have hnodd : Odd (p : ℕ) := by
    rcases hp.eq_two_or_odd with h2p | hodd
    · omega
    · exact ⟨(p : ℕ) / 2, by omega⟩
  obtain ⟨q, hq, hdvd, z, hz, hnonres⟩ := h2 p hp hn5 hnodd r hr2 hrhi heven hbern hne37
  refine ⟨q, hq, hdvd, z, hz, fun hpow => hnonres ?_⟩
  exact heuler q (p : ℕ) _ hq (by omega) hdvd (hne0 q (p : ℕ) r z hq hn5 hnodd hz) hpow

end OMA.R_KummerVandiver_kummer_vandiver_R1_H2_R1
