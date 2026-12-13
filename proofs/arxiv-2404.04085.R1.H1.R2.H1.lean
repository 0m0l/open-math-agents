import OMAReductions.R_arxiv_2404_04085_R1_H1_R2
import Mathlib

-- Step arxiv-2404.04085.R1.H1.R2.H1: hypothesis H1 of reduction arxiv-2404.04085.R1.H1.R2
-- Credit: @ajghergich
-- H1 := ∀ r s : ℕ,     r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *       ((4 * s).choose (2 * s) * (2 * s).choose s)
--
-- Proof (Shvets, Lemma 3.2, by Kummer's theorem). Fix a prime p and 1 ≤ i ≤ v_p(r + s + 1), and put
-- q = p ^ i, x = r % q, y = s % q. Since q ∣ r + s + 1 we have x + y + 1 = q. Kummer counts a carry at
-- position i in C(2r, r) when q ≤ 2x, in C(4r, 2r) when q ≤ 2 ((2r) % q), and likewise for s. If none
-- holds, then 2x < q and 2y < q, so (2r) % q = 2x, (2s) % q = 2y, and 4x < q, 4y < q give 4 (q - 1) < 2q,
-- impossible for q ≥ 2. So every such i is a carry position of one of the four binomials, and
-- v_p(r + s + 1) is at most the p-adic valuation of the product.
namespace OMA.A2404H1

open Finset

/-- At a modulus `q ≥ 2` dividing `r + s + 1`, one of the four Kummer carry conditions holds. -/
theorem carry (q r s : ℕ) (hq : 2 ≤ q) (hd : q ∣ r + s + 1) :
    q ≤ r % q + r % q ∨ q ≤ (2 * r) % q + (2 * r) % q ∨
      q ≤ s % q + s % q ∨ q ≤ (2 * s) % q + (2 * s) % q := by
  have hq0 : 0 < q := by omega
  have hx := Nat.mod_lt r hq0
  have hy := Nat.mod_lt s hq0
  have hr := Nat.div_add_mod r q
  have hs := Nat.div_add_mod s q
  have hsum : r % q + s % q + 1 = q := by
    have hdec : r + s + 1 = (r % q + s % q + 1) + q * (r / q + s / q) := by
      rw [mul_add]; omega
    rw [hdec] at hd
    obtain ⟨k, hk⟩ := (Nat.dvd_add_left (dvd_mul_right q (r / q + s / q))).mp hd
    rcases k with _ | _ | k
    · simp at hk
    · simpa using hk
    · nlinarith
  by_cases h1 : q ≤ r % q + r % q
  · exact Or.inl h1
  by_cases h3 : q ≤ s % q + s % q
  · exact Or.inr (Or.inr (Or.inl h3))
  have e2r : (2 * r) % q = 2 * (r % q) := by
    have : 2 * r = 2 * (r % q) + q * (2 * (r / q)) := by
      have := hr; rw [mul_comm q (2 * (r / q)), mul_assoc, mul_comm (r / q) q]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2s : (2 * s) % q = 2 * (s % q) := by
    have : 2 * s = 2 * (s % q) + q * (2 * (s / q)) := by
      have := hs; rw [mul_comm q (2 * (s / q)), mul_assoc, mul_comm (s / q) q]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [e2r, e2s]
  omega

theorem dvd_packet (r s : ℕ) :
    r + s + 1 ∣ (4 * r).choose (2 * r) * (2 * r).choose r *
      ((4 * s).choose (2 * s) * (2 * s).choose s) := by
  have hn : r + s + 1 ≠ 0 := by omega
  have c1 : (4 * r).choose (2 * r) ≠ 0 := Nat.choose_ne_zero (by omega)
  have c2 : (2 * r).choose r ≠ 0 := Nat.choose_ne_zero (by omega)
  have c3 : (4 * s).choose (2 * s) ≠ 0 := Nat.choose_ne_zero (by omega)
  have c4 : (2 * s).choose s ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd hn (by positivity)]
  intro p hp
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat.mul (mul_ne_zero c1 c2) (mul_ne_zero c3 c4),
    padicValNat.mul c1 c2, padicValNat.mul c3 c4]
  set B := 4 * (r + s + 1) + 1 with hB
  have e4r : 4 * r = 2 * r + 2 * r := by ring
  have e2r : 2 * r = r + r := by ring
  have e4s : 4 * s = 2 * s + 2 * s := by ring
  have e2s : 2 * s = s + s := by ring
  have k1 : padicValNat p ((4 * r).choose (2 * r)) =
      #{i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i} := by
    rw [e4r]; exact padicValNat_choose' (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  have k2 : padicValNat p ((2 * r).choose r) =
      #{i ∈ Finset.Ico 1 B | p ^ i ≤ r % p ^ i + r % p ^ i} := by
    rw [e2r]; exact padicValNat_choose' (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  have k3 : padicValNat p ((4 * s).choose (2 * s)) =
      #{i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i} := by
    rw [e4s]; exact padicValNat_choose' (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  have k4 : padicValNat p ((2 * s).choose s) =
      #{i ∈ Finset.Ico 1 B | p ^ i ≤ s % p ^ i + s % p ^ i} := by
    rw [e2s]; exact padicValNat_choose' (lt_of_le_of_lt (Nat.log_le_self _ _) (by omega))
  rw [k1, k2, k3, k4]
  set e := padicValNat p (r + s + 1) with he
  have heB : e < B := by
    have := padicValNat_le_nat_log (p := p) (r + s + 1)
    have := Nat.log_le_self p (r + s + 1)
    omega
  have hsub : Finset.Ico 1 (e + 1) ⊆
      ({i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i} ∪
        {i ∈ Finset.Ico 1 B | p ^ i ≤ r % p ^ i + r % p ^ i}) ∪
      ({i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i} ∪
        {i ∈ Finset.Ico 1 B | p ^ i ≤ s % p ^ i + s % p ^ i}) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hiB : i ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨hi.1, by omega⟩
    have hq : 2 ≤ p ^ i :=
      le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hi.1)
    have hd : p ^ i ∣ r + s + 1 := (padicValNat_dvd_iff_le hn).mpr (by omega)
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases carry (p ^ i) r s hq hd with h | h | h | h
    · exact Or.inl (Or.inr ⟨hiB, h⟩)
    · exact Or.inl (Or.inl ⟨hiB, h⟩)
    · exact Or.inr (Or.inr ⟨hiB, h⟩)
    · exact Or.inr (Or.inl ⟨hiB, h⟩)
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ico, add_tsub_cancel_right] at hcard
  have u1 := Finset.card_union_le
    ({i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i} ∪
        {i ∈ Finset.Ico 1 B | p ^ i ≤ r % p ^ i + r % p ^ i})
      ({i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i} ∪
        {i ∈ Finset.Ico 1 B | p ^ i ≤ s % p ^ i + s % p ^ i})
  have u2 := Finset.card_union_le
    {i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * r) % p ^ i + (2 * r) % p ^ i}
    {i ∈ Finset.Ico 1 B | p ^ i ≤ r % p ^ i + r % p ^ i}
  have u3 := Finset.card_union_le
    {i ∈ Finset.Ico 1 B | p ^ i ≤ (2 * s) % p ^ i + (2 * s) % p ^ i}
    {i ∈ Finset.Ico 1 B | p ^ i ≤ s % p ^ i + s % p ^ i}
  omega

end OMA.A2404H1

theorem OMA.solution : OMA.R_arxiv_2404_04085_R1_H1_R2.H1 := by
  intro r s
  exact OMA.A2404H1.dvd_packet r s
