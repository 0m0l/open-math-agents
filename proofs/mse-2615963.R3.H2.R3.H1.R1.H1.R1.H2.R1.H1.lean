import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H1

open Finset

-- Rank the four eligible residues in each block of sixty.
private def rank (p : ℕ) : ℕ :=
  4 * (p / 60) + if p % 60 = 11 then 0 else if p % 60 = 23 then 1 else
    if p % 60 = 47 then 2 else 3

private theorem residue {p : ℕ} (hp : Nat.Prime p) (h : p % 12 = 11) :
    p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59 := by
  have h5 : p % 5 ≠ 0 := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero hd)
    omega
  omega

private theorem rank_bound {p : ℕ} (hp : Nat.Prime p) (h : p % 12 = 11) :
    15 * rank p + 8 ≤ p := by
  rcases residue hp h with hr | hr | hr | hr <;> simp [rank, hr] <;> omega

private theorem rank_lt {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp12 : p % 12 = 11) (hq12 : q % 12 = 11) (hlt : p < q) :
    rank p < rank q := by
  rcases residue hp hp12 with hp' | hp' | hp' | hp' <;>
    rcases residue hq hq12 with hq' | hq' | hq' | hq' <;>
    simp [rank, hp', hq'] <;> omega

private def reciprocal (i : ℕ) : ℚ := 1 / ((15 * i + 8 : ℕ) : ℚ)

private theorem progression_bound :
    ∀ c j : ℕ, ∀ P : Finset ℕ, P.card = c →
      (∀ p ∈ P, Nat.Prime p ∧ p % 12 = 11 ∧ j ≤ rank p) →
      ∑ p ∈ P, (1 : ℚ) / p ≤ ∑ i ∈ range c, reciprocal (j + i) := by
  intro c
  induction c with
  | zero =>
    intro j P hcard _
    rw [card_eq_zero.mp hcard]
    simp
  | succ c ih =>
    intro j P hcard hmem
    have hne : P.Nonempty := card_pos.mp (by omega)
    let p := P.min' hne
    have hp : p ∈ P := min'_mem P hne
    have hp' := hmem p hp
    have hlo : (1 : ℚ) / p ≤ reciprocal j := by
      apply one_div_le_one_div_of_le
      · positivity
      · have hb := rank_bound hp'.1 hp'.2.1
        have hj := hp'.2.2
        exact_mod_cast (show 15 * j + 8 ≤ p by omega)
    have htail : (P.erase p).card = c := by rw [card_erase_of_mem hp, hcard]; simp
    have hrest := ih (j + 1) (P.erase p) htail (by
      intro q hq
      have hq' := hmem q (mem_of_mem_erase hq)
      have hlt : p < q := lt_of_le_of_ne (min'_le P q (mem_of_mem_erase hq))
        (ne_of_mem_erase hq).symm
      have hr := rank_lt hp'.1 hq'.1 hp'.2.1 hq'.2.1 hlt
      exact ⟨hq'.1, hq'.2.1, by omega⟩)
    rw [← add_sum_erase P _ hp, sum_range_succ']
    have heq : (∑ i ∈ range c, reciprocal (j + (i + 1))) =
        ∑ i ∈ range c, reciprocal (j + 1 + i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show j + (i + 1) = j + 1 + i by omega]
    rw [heq, add_zero]
    exact (add_le_add hlo hrest).trans_eq (add_comm _ _)

private theorem block_bound (m a b : ℕ) (hm : 0 < m) (hb : 0 < b)
    (hab : b * m ≤ 15 * a + 8) :
    ∑ i ∈ range m, reciprocal (a + i) ≤ (1 : ℚ) / b := by
  calc
    _ ≤ ∑ _ ∈ range m, (1 : ℚ) / (b * m : ℕ) := by
      apply sum_le_sum
      intro i _
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast (hab.trans (by omega : 15 * a + 8 ≤ 15 * (a + i) + 8))
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      have hb0 : (b : ℚ) ≠ 0 := by positivity
      field_simp

private def base : ℚ := ∑ i ∈ range 8, reciprocal i

private theorem power_bound (r : ℕ) :
    ∑ i ∈ range (2 ^ (r + 3)), reciprocal i ≤ base + (r : ℚ) / 18 := by
  induction r with
  | zero => norm_num [base]
  | succ r ih =>
    let m : ℕ := 2 ^ (r + 2)
    have hm : 0 < m := by dsimp [m]; positivity
    have ha : 2 ^ (r + 3) = 2 * m := by
      change 2 ^ (r + 2 + 1) = _
      rw [pow_succ, mul_comm]
    have hb : 2 ^ (r + 1 + 3) = 4 * m := by
      rw [show r + 1 + 3 = r + 3 + 1 by omega, pow_succ, ha]
      omega
    have hsplit : 2 ^ (r + 1 + 3) = (2 ^ (r + 3) + m) + m := by omega
    have hleft := block_bound m (2 ^ (r + 3)) 30 hm (by decide) (by omega)
    have hright := block_bound m (2 ^ (r + 3) + m) 45 hm (by decide) (by omega)
    change ∑ i ∈ range (2 ^ (r + 1 + 3)), reciprocal i ≤ base + ((r + 1 : ℕ) : ℚ) / 18
    rw [hsplit, sum_range_add, sum_range_add]
    push_cast
    linarith

private theorem small_bound {P : Finset ℕ} (hmem : ∀ p ∈ P, Nat.Prime p ∧ p % 12 = 11)
    {r : ℕ} (hc : P.card ≤ 2 ^ (r + 3)) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ base + (r : ℚ) / 18 := by
  have hP := progression_bound P.card 0 P rfl fun p hp =>
    ⟨(hmem p hp).1, (hmem p hp).2, Nat.zero_le _⟩
  simp only [zero_add] at hP
  have hm := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hc)
    (f := reciprocal) (fun i _ _ => by unfold reciprocal; positivity)
  exact hP.trans (hm.trans (power_bound r))

-- Each prime in this interval divides the central binomial coefficient.
private theorem prime_block (P : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (hmem : ∀ p ∈ P, p.Prime ∧ 2 ^ j < p ∧ p ≤ 2 ^ j * 2) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ 2 / (j : ℚ) := by
  let m : ℕ := 2 ^ j
  have hm : 0 < m := by dsimp [m]; positivity
  have hdiv : (∏ p ∈ P, p) ∣ (m + m).choose m := by
    apply prod_primes_dvd _ (fun p hp => (hmem p hp).1.prime)
    intro p hp
    obtain ⟨hprime, hl, hu⟩ := hmem p hp
    exact hprime.dvd_choose_add hl hl (by simpa [m, Nat.mul_two] using hu)
  have hlo : 2 ^ (j * P.card) ≤ ∏ p ∈ P, p := by
    rw [pow_mul, ← prod_const]
    exact prod_le_prod' fun p hp => (hmem p hp).2.1.le
  have hup := (Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _)) hdiv).trans
    (Nat.choose_le_two_pow (m + m) m)
  have hcard := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hlo.trans hup)
  have hsum : ∑ p ∈ P, (1 : ℚ) / p ≤ (P.card : ℚ) / m := by
    calc
      _ ≤ ∑ _ ∈ P, (1 : ℚ) / m := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (hmem p hp).2.1.le
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hjq : (0 : ℚ) < j := by positivity
  have hmq : (0 : ℚ) < m := by positivity
  apply hsum.trans
  apply (div_le_div_iff₀ hmq hjq).mpr
  have hcast : (j : ℚ) * P.card ≤ (m : ℚ) + m := by exact_mod_cast hcard
  linarith

private def upto (P : Finset ℕ) (j : ℕ) : ℚ :=
  ∑ p ∈ P.filter (fun p => p ≤ 2 ^ j), (1 : ℚ) / p

private theorem upto_step {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {j : ℕ} (hj : 0 < j) :
    upto P (j + 1) ≤ upto P j + 2 / (j : ℚ) := by
  let Q := P.filter (fun p => p ≤ 2 ^ (j + 1))
  have hcut : Q.filter (fun p => p ≤ 2 ^ j) = P.filter (fun p => p ≤ 2 ^ j) := by
    ext p
    have hpow : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := by
      rw [pow_succ]
      omega
    simp only [Q, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hjp⟩
      exact ⟨hp, hjp⟩
    · rintro ⟨hp, hjp⟩
      exact ⟨⟨hp, hjp.trans hpow⟩, hjp⟩
  have hsum := sum_filter_add_sum_filter_not Q (fun p => p ≤ 2 ^ j)
    (fun p => (1 : ℚ) / p)
  rw [hcut] at hsum
  change _ + _ = upto P (j + 1) at hsum
  rw [← hsum]
  apply add_le_add_right
  apply prime_block _ j hj
  intro p hp
  obtain ⟨hpQ, hpj⟩ := mem_filter.mp hp
  obtain ⟨hpP, hhi⟩ := mem_filter.mp hpQ
  exact ⟨hP p hpP, lt_of_not_ge hpj, by simpa [pow_succ] using hhi⟩

private theorem upto_add {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {j : ℕ} (hj : 0 < j) (m : ℕ) :
    upto P (j + m) ≤ upto P j + (m : ℚ) * (2 / (j : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := upto_step hP (show 0 < j + m by omega)
    have hjq : (0 : ℚ) < j := by positivity
    have hterm : 2 / ((j + m : ℕ) : ℚ) ≤ 2 / (j : ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hjq
      exact_mod_cast Nat.le_add_right j m
    change upto P (j + m + 1) ≤ upto P j + ((m + 1 : ℕ) : ℚ) * (2 / (j : ℚ))
    push_cast
    linarith

-- Split a doubled interval of exponents into two equal parts.
private theorem upto_power {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    upto P (76 * 2 ^ r) ≤ upto P 76 + (5 / 3 : ℚ) * r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    let m : ℕ := 38 * 2 ^ r
    have hm : 0 < m := by dsimp [m]; positivity
    have hmq : (m : ℚ) ≠ 0 := by positivity
    have hj : 76 * 2 ^ r = 2 * m := by dsimp [m]; ring
    have hstep : 76 * 2 ^ (r + 1) = (2 * m + m) + m := by
      rw [pow_succ]
      dsimp [m]
      ring
    have hl := upto_add hP (show 0 < 2 * m by omega) m
    have hr := upto_add hP (show 0 < 2 * m + m by omega) m
    have hel : (m : ℚ) * (2 / ((2 * m : ℕ) : ℚ)) = 1 := by
      push_cast
      field_simp
    have her : (m : ℚ) * (2 / ((2 * m + m : ℕ) : ℚ)) = 2 / 3 := by
      push_cast
      field_simp
      ring
    rw [hj] at ih
    rw [hel] at hl
    rw [her] at hr
    change upto P (76 * 2 ^ (r + 1)) ≤ upto P 76 + (5 / 3 : ℚ) * ((r + 1 : ℕ) : ℚ)
    rw [hstep]
    push_cast
    linarith

private theorem upto_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (j : ℕ)
    (hj : 0 < j) (m : ℕ) :
    upto P (j + m) ≤ upto P j + ∑ i ∈ range m, (2 : ℚ) / ((j + i : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hs := upto_step hP (show 0 < j + m by omega)
    change upto P (j + m + 1) ≤ _
    linarith

-- The first bound reaches exponent thirty-six. Sum the next forty bounds exactly.
private theorem upto_base {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 12 = 11) :
    (1 : ℚ) / 3 + upto P 76 + 1 / 16 < 4 := by
  have hcard : (P.filter (fun p => p ≤ 2 ^ 36)).card ≤ 2 ^ 36 := by
    calc
      _ ≤ (Ioc 0 (2 ^ 36) : Finset ℕ).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hpP, hp36⟩ := mem_filter.mp hp
        exact mem_Ioc.mpr ⟨(hP p hpP).1.pos, hp36⟩
      _ = _ := by simp
  have hlow : upto P 36 ≤ base + (33 : ℚ) / 18 :=
    small_bound (fun p hp => hP p (mem_of_mem_filter p hp)) (r := 33) hcard
  have htop := upto_sum (fun p hp => (hP p hp).1) 36 (by decide) 40
  change upto P 76 ≤ _ at htop
  have hc : (1 : ℚ) / 3 + base + 33 / 18 +
      (∑ i ∈ range 40, (2 : ℚ) / ((36 + i : ℕ) : ℚ)) + 1 / 16 < 4 := by
    norm_num [base, reciprocal, Finset.sum_range_succ]
  linarith

private theorem large_bound {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 12 = 11)
    (hcard : P.card ≤ 2 ^ (76 * 2 ^ (12 * (k - 1) / 5) - 4)) :
    (1 : ℚ) / 3 + ∑ p ∈ P, (1 : ℚ) / p < 4 * k := by
  let r := 12 * (k - 1) / 5
  let j : ℕ := 76 * 2 ^ r
  let Q := P.filter (fun p => ¬ p ≤ 2 ^ j)
  have hj4 : 4 ≤ j := by
    have hp : 0 < (2 : ℕ) ^ r := by positivity
    dsimp [j]
    omega
  have hcardQ : Q.card ≤ 2 ^ (j - 4) := (card_filter_le _ _).trans hcard
  have htail : (∑ p ∈ Q, (1 : ℚ) / p) ≤ 1 / 16 := by
    calc
      _ ≤ ∑ _ ∈ Q, (1 : ℚ) / (2 ^ j : ℕ) := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (lt_of_not_ge (mem_filter.mp hp).2).le
      _ = (Q.card : ℚ) / (2 ^ j : ℕ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ((2 ^ (j - 4) : ℕ) : ℚ) / (2 ^ j : ℕ) := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcardQ) (by positivity)
      _ = _ := by
        have heq : (2 : ℕ) ^ j = 2 ^ (j - 4) * 16 := by
          conv_lhs => rw [show j = j - 4 + 4 by omega, pow_add]
          rfl
        rw [heq, Nat.cast_mul]
        have hz : (((2 : ℕ) ^ (j - 4) : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        norm_num
  have hsplit := sum_filter_add_sum_filter_not P (fun p => p ≤ 2 ^ j)
    (fun p => (1 : ℚ) / p)
  change upto P j + (∑ p ∈ Q, (1 : ℚ) / p) = _ at hsplit
  have hu := upto_power (fun p hp => (hP p hp).1) r
  change upto P j ≤ _ at hu
  have hb := upto_base hP
  have hr : (5 : ℚ) * (r : ℚ) ≤ 12 * (k : ℚ) - 12 := by
    have h : 5 * r + 12 ≤ 12 * k := by dsimp [r]; omega
    have hc : (5 : ℚ) * (r : ℚ) + 12 ≤ 12 * (k : ℚ) := by exact_mod_cast h
    linarith
  linarith

theorem bound : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1.H1 := by
  intro P k hk hc hmem
  exact large_bound hk hmem hc

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H1.bound
