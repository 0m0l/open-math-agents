import OMAReductions.R_oeis_a372707_R1

-- Reduction oeis-a372707.R1.H1.R1 of step oeis-a372707.R1.H1
-- Credit: @EN1AK

/-!
For every odd prime `q`, Fermat's theorem turns primes `p` satisfying
`2^p ≡ p + 2 (mod q)` into the residue `p + 2^q`, witnessed by `q*p`.
This generalizes the two residue families in the parent reduction.  We
separate the modular arithmetic, the exceptional known residue three,
and the values outside this infinite collection of families.
-/

namespace OMA.R_oeis_a372707_R1_H1_R1

/-- Odd values outside all the generalized prime families still require a witness. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 3 ≤ m → m ≠ 3 →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 20 = 11 ∧ m = p + 32) →
    (¬ ∃ p : ℕ, p.Prime ∧ p % 42 = 23 ∧ m = p + 128) →
    (¬ ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Nat.Coprime q p ∧
      2 ^ p ≡ p + 2 [MOD q] ∧ p + 2 ^ q < q * p ∧ m = p + 2 ^ q) →
    ∃ x : ℕ, 1 ≤ x ∧ 2 ^ x % x = m

/-- Fermat's theorem gives the modulus needed by the Chinese-remainder core lemma. -/
def H2 : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → Nat.Coprime q p →
    2 ^ p ≡ p + 2 [MOD q] → 2 ^ (q * p) ≡ p + 2 ^ q [MOD q]

/-- The exceptional residue three has a published explicit witness. -/
def H3 : Prop :=
  ∃ x : ℕ, x = 4700063497 ∧ 2 ^ x % x = 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a372707_R1.H1 := by
  intro residual modulus certificate m hodd hm hfive hseven
  by_cases hthree : m = 3
  · subst m
    obtain ⟨x, rfl, hx⟩ := certificate
    exact ⟨4700063497, by norm_num, hx⟩
  by_cases hfamily : ∃ q p : ℕ, q.Prime ∧ p.Prime ∧ Nat.Coprime q p ∧
      2 ^ p ≡ p + 2 [MOD q] ∧ p + 2 ^ q < q * p ∧ m = p + 2 ^ q
  · obtain ⟨q, p, hq, hp, hcop, hcong, hlt, rfl⟩ := hfamily
    refine ⟨q * p, Nat.mul_pos hq.pos hp.pos, ?_⟩
    apply OMA.R_oeis_a372707_R1.core q p (p + 2 ^ q) hp hcop
      (modulus q p hq hp hcop hcong) ?_ hlt
    show 2 ^ q % p = (p + 2 ^ q) % p
    rw [Nat.add_mod]
    simp
  · exact residual m hodd hm hthree hfive hseven hfamily

end OMA.R_oeis_a372707_R1_H1_R1
