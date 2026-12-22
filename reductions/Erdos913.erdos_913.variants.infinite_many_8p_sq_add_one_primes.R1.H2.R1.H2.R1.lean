import OMAReductions.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1
import Mathlib

/-!
For `8*p^2 - 1 = a*b` with prime factors above the dyadic cutoff,
`(4*p)^2` witnesses that `2` is a square modulo each factor. They are
therefore `1` or `7` modulo `8`. Both are nonzero modulo `3`, and their
product is `7` modulo `24`. After ordering the factors, only the pairs
`(1,7)` and `(17,23)` modulo `24` remain. Separate upper estimates for
these two types suffice for the original count.
-/

namespace OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1

private theorem prime_remainder_three {p : ℕ} (hp : p.Prime) (hp₃ : 3 < p) :
    p%3 = 1 ∨ p%3 = 2 := by
  have hnot : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  omega

private theorem factor_remainder_eight {p q r : ℕ} (hp : 0 < p) (hq : q.Prime)
    (hq₂ : 2 < q) (heq : 8*p^2-1 = q*r) : q%8 = 1 ∨ q%8 = 7 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < 8*p^2 := by positivity
  have hr : 8*p^2 = q*r+1 := by omega
  have hz := congrArg (fun z : ℕ => (z : ZMod q)) hr
  push_cast at hz
  rw [ZMod.natCast_self, zero_mul, zero_add] at hz
  apply (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mp
  refine ⟨4*(p : ZMod q), ?_⟩
  linear_combination -2 * hz

private theorem balanced_residues {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hp₃ : 3 < p) (ha₃ : 3 < a) (hb₃ : 3 < b) (heq : 8*p^2-1 = a*b) :
    (a%24 = 1 ∧ b%24 = 7) ∨ (a%24 = 17 ∧ b%24 = 23) ∨
      (b%24 = 1 ∧ a%24 = 7) ∨ (b%24 = 17 ∧ a%24 = 23) := by
  have hp0 : 0 < p := hp.pos
  have ha8 := factor_remainder_eight hp0 ha (by omega) heq
  have heq' : 8*p^2-1 = b*a := by simpa only [Nat.mul_comm b a] using heq
  have hb8 := factor_remainder_eight hp0 hb (by omega) heq'
  have ha3 := prime_remainder_three ha ha₃
  have hb3 := prime_remainder_three hb hb₃
  have ha24 : a%24 = 1 ∨ a%24 = 7 ∨ a%24 = 17 ∨ a%24 = 23 := by
    rcases ha8 with h | h <;> rcases ha3 with h' | h' <;> omega
  have hb24 : b%24 = 1 ∨ b%24 = 7 ∨ b%24 = 17 ∨ b%24 = 23 := by
    rcases hb8 with h | h <;> rcases hb3 with h' | h' <;> omega
  have hp3 : p^2%3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases prime_remainder_three hp hp₃ with h | h <;> rw [h] <;> decide
  have hpSplit : p^2 = 3*(p^2/3)+1 := by
    have h := Nat.mod_add_div (p^2) 3
    omega
  have hval : 8*p^2-1 = 24*(p^2/3)+7 := by omega
  have hn24 : (8*p^2-1)%24 = 7 := by rw [hval]; omega
  have hab := congrArg (fun z : ℕ => z%24) heq
  rw [hn24, Nat.mul_mod] at hab
  rcases ha24 with h1 | h1 | h1 | h1 <;> rcases hb24 with h2 | h2 | h2 | h2 <;>
    rw [h1, h2] at hab <;> norm_num at hab <;> omega

/-- Upper estimate for the `1,7` residue pair. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 4*(k+1)^5 *
    (((Finset.Ico (2^k) (2^(k+1))).filter Nat.Prime).filter fun p : ℕ =>
      ∃ a ∈ Finset.range (8*p^2), ∃ b ∈ Finset.range (8*p^2),
        a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b ∧
          a%24 = 1 ∧ b%24 = 7).card^2 < 4^k

/-- Upper estimate for the `17,23` residue pair. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 4*(k+1)^5 *
    (((Finset.Ico (2^k) (2^(k+1))).filter Nat.Prime).filter fun p : ℕ =>
      ∃ a ∈ Finset.range (8*p^2), ∃ b ∈ Finset.range (8*p^2),
        a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b ∧
          a%24 = 17 ∧ b%24 = 23).card^2 < 4^k

theorem main : H1 → H2 →
    OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  obtain ⟨K1, h1⟩ := h1
  obtain ⟨K2, h2⟩ := h2
  refine ⟨max 2 (max K1 K2), ?_⟩
  intro k hk
  let P := (Finset.Ico (2^k) (2^(k+1))).filter Nat.Prime
  let B := P.filter fun p : ℕ =>
    ∃ a ∈ Finset.range (8*p^2), ∃ b ∈ Finset.range (8*p^2),
      a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b
  let C1 := P.filter fun p : ℕ =>
    ∃ a ∈ Finset.range (8*p^2), ∃ b ∈ Finset.range (8*p^2),
      a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b ∧ a%24 = 1 ∧ b%24 = 7
  let C2 := P.filter fun p : ℕ =>
    ∃ a ∈ Finset.range (8*p^2), ∃ b ∈ Finset.range (8*p^2),
      a.Prime ∧ b.Prime ∧ 2^k < a ∧ 2^k < b ∧ 8*p^2-1 = a*b ∧ a%24 = 17 ∧ b%24 = 23
  change (k+1)^5 * B.card^2 < 4^k
  have hk2 : 2 ≤ k := by omega
  have hX : 4 ≤ (2 : ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk2
  have hsubset : B ⊆ C1 ∪ C2 := by
    intro p hp
    obtain ⟨hpP, a, haR, b, hbR, ha, hb, haX, hbX, heq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hpP
    have hpX := (Finset.mem_Ico.mp hpI).1
    rcases balanced_residues hpprime ha hb (by omega) (by omega) (by omega) heq with h | h | h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpP,
        a, haR, b, hbR, ha, hb, haX, hbX, heq, h.1, h.2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpP,
        a, haR, b, hbR, ha, hb, haX, hbX, heq, h.1, h.2⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpP,
        b, hbR, a, haR, hb, ha, hbX, haX, by rwa [Nat.mul_comm b a], h.1, h.2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpP,
        b, hbR, a, haR, hb, ha, hbX, haX, by rwa [Nat.mul_comm b a], h.1, h.2⟩))
  have hcount := (Finset.card_le_card hsubset).trans (Finset.card_union_le C1 C2)
  have hc1 : 4*(k+1)^5 * C1.card^2 < 4^k := h1 k (by omega)
  have hc2 : 4*(k+1)^5 * C2.card^2 < 4^k := h2 k (by omega)
  by_cases h : C1.card ≤ C2.card
  · have hb : B.card ≤ 2*C2.card := by omega
    calc
      _ ≤ (k+1)^5 * (2*C2.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 4*(k+1)^5 * C2.card^2 := by ring
      _ < _ := hc2
  · have hb : B.card ≤ 2*C1.card := by omega
    calc
      _ ≤ (k+1)^5 * (2*C1.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
      _ = 4*(k+1)^5 * C1.card^2 := by ring
      _ < _ := hc1

end OMA.R_Erdos913_erdos_913_variants_infinite_many_8p_sq_add_one_primes_R1_H2_R1_H2_R1
