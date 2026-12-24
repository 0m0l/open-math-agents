import OMAStatements.S_oeis_a008839

-- Reduction oeis-a008839.R3
-- Credit: @detochenko

/-
A008839 by growing suffixes.
Source: https://oeis.org/A008839

The finite check below proves the entire range 59 ≤ k < 2^14.
Group the remaining exponents as k = 2^m + r with r < 2^m and put
d = m+2. The suffix s of d digits must be a multiple of 5^d and
congruent to 5^r modulo 2^d. A zero there settles the exponent.
For a surviving s these conditions determine at most one r, since
5 has order 2^m modulo 2^d. Only the high part
floor(5^(k-d) / 2^d) remains to be tested.

H1 is a finite search through the end of the m = 36 block.
H2 is the unbounded part. In both, one can enumerate s from the
units digit up, increasing the required power of 5 at every step,
then lift the exponent one bit at a time. The suffix length grows
with the block, so there is no fixed list of residue classes.

The auxiliary results FiveDigits.candidate_count and FiveDigits.unique_index
in LTS Wiki 2ce8124fd9a8efa2cb36 bound the number of candidate s by
2 * (2^d)^(47/50) and give uniqueness of r. Neither estimate is assumed
by the reduction. The implication needs only the forward period.
-/

namespace OMA.R_oeis_a008839_R3

/-- The twenty-three blocks from 2^14 through 2^37 - 1. -/
def H1 : Prop := ∀ m : ℕ, 14 ≤ m → m < 37 →
  ∀ s : ℕ, s < 10^(m+2) → 5^(m+2) ∣ s → (∀ i < m+2, s / 10^i % 10 ≠ 0) →
  ∀ r : ℕ, r < 2^m → s ≡ 5^r [MOD 2^(m+2)] →
  0 ∈ Nat.digits 10 (5^(2^m+r-(m+2)) / 2^(m+2))

/-- All subsequent dyadic blocks. -/
def H2 : Prop := ∀ m : ℕ, 37 ≤ m →
  ∀ s : ℕ, s < 10^(m+2) → 5^(m+2) ∣ s → (∀ i < m+2, s / 10^i % 10 ≠ 0) →
  ∀ r : ℕ, r < 2^m → s ≡ 5^r [MOD 2^(m+2)] →
  0 ∈ Nat.digits 10 (5^(2^m+r-(m+2)) / 2^(m+2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a008839.R2.lean#L38-L52 (via LTS Wiki)
lemma five_pow_two_pow (j : ℕ) : ∃ q : ℕ, (5 : ℕ) ^ (2 ^ j) = 1 + 2 ^ (j + 2) * q := by
  induction j with
  | zero => exact ⟨1, by norm_num⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + 2 ^ (j + 1) * q ^ 2, ?_⟩
    have hsq : (5 : ℕ) ^ (2 ^ (j + 1)) = ((5 : ℕ) ^ (2 ^ j)) ^ 2 := by
      rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 by rw [pow_succ], pow_mul]
    rw [hsq, hq]
    have hb : (2 : ℕ) ^ (j + 2) = 2 * 2 ^ (j + 1) := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]; ring
    have hc : (2 : ℕ) ^ (j + 3) = 2 * 2 ^ (j + 2) := by
      rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
      ring
    rw [hb, hc]; ring_nf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a008839.R2.lean#L117-L135 (via LTS Wiki)
lemma zero_digit (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a300000.lean#L142-L152 (via LTS Wiki)
private theorem mem_digits_of_div_pow {x k d : ℕ}
    (hd : d ∈ Nat.digits 10 (x / 10^k)) : d ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hd
    have h := ih hd
    by_cases hx : x = 0
    · simp [hx] at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    exact List.mem_cons_of_mem _ h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/OeisA103662.conjecture.variants.a_40.R1.H1.R1.lean#L77-L84 (via LTS Wiki)
lemma digit_of_mod_pow {n d i : ℕ} (hi : i < d) :
    ((n % 10 ^ d) / 10 ^ i) % 10 = (n / 10 ^ i) % 10 := by
  have hdiv : 10 ^ (i + 1) ∣ (10 : ℕ) ^ d := pow_dvd_pow 10 (by omega)
  have h := Nat.mod_mod_of_dvd n hdiv
  rw [pow_succ] at h
  have he := congrArg (fun x : ℕ => x / 10 ^ i) h
  simpa only [Nat.mod_mul_right_div_self] using he


set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem initial : ∀ k : ℕ, 58 < k → k < 16384 →
    ∃ i : ℕ, 10 ^ (i+1) ≤ 5^k ∧ 5^k / 10^i % 10 = 0 := by
  have check : ((List.range 128).all fun a => (List.range 128).all fun b =>
      let k := 128*a+b
      decide (k ≤ 58) || (List.range 100).any fun i =>
        decide (5^k / 10^i % 10 = 0) && decide (10^(i+1) ≤ 5^k)) = true := by
    decide +kernel
  intro k hk hu
  have ha := List.all_eq_true.mp check (k/128) (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha (k%128) (List.mem_range.mpr (by omega))
  simp only [Nat.div_add_mod, Bool.or_eq_true, decide_eq_true_eq, hk.not_ge, false_or,
    List.any_eq_true, Bool.and_eq_true] at hb
  obtain ⟨i,_,h,h'⟩ := hb
  exact ⟨i,h',h⟩

private lemma enough_places (m : ℕ) (hm : 14 ≤ m) : 2*(m+2) ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private lemma high_digits (d k : ℕ) (h : d ≤ k) :
    5^k / 10^d = 5^(k-d) / 2^d := by
  have he : 5^k = 5^d * 5^(k-d) := by rw [← pow_add,Nat.add_sub_cancel' h]
  rw [he, show (10 : ℕ) = 5*2 by decide, mul_pow, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (by exact Nat.pow_pos (by decide))]

private theorem block (h1 : H1) (h2 : H2) {m r : ℕ} (hm : 14 ≤ m) (hr : r < 2^m) :
    0 ∈ Nat.digits 10 (5^(2^m+r)) := by
  let k := 2^m+r
  let d := m+2
  let s := 5^k % 10^d
  have hl : 2*d ≤ k := (enough_places m hm).trans (Nat.le_add_right _ _)
  have hd : d ≤ k := by omega
  have hs : s < 10^d := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have h5 : 5^d ∣ s :=
    ((Nat.mod_modEq _ _).dvd_iff (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) d)).mpr
      (pow_dvd_pow 5 hd)
  have hmod : s ≡ 5^r [MOD 2^d] := by
    obtain ⟨q,hq⟩ := five_pow_two_pow m
    have hp : (5 : ℕ)^(2^m) ≡ 1 [MOD 2^d] := by
      rw [hq]
      exact Nat.add_mul_mod_self_left _ _ _
    have ht : 5^k ≡ 5^r [MOD 2^d] := by
      unfold k
      rw [pow_add (5 : ℕ) (2^m) r]
      simpa only [one_mul] using hp.mul_right (5^r)
    exact ((Nat.mod_modEq _ _).of_dvd
      (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) d)).trans ht
  by_cases hc : ∀ i < d, s / 10^i % 10 ≠ 0
  · have hh : 0 ∈ Nat.digits 10 (5^(k-d) / 2^d) := by
      rcases lt_or_ge m 37 with h | h
      · exact h1 m hm h s hs h5 hc r hr hmod
      · exact h2 m h s hs h5 hc r hr hmod
    rw [← high_digits d k hd] at hh
    exact mem_digits_of_div_pow hh
  · push Not at hc
    obtain ⟨i,hi,he⟩ := hc
    unfold s at he
    rw [digit_of_mod_pow hi] at he
    apply zero_digit i (5^k) _ he
    calc
      _ ≤ 10^d := Nat.pow_le_pow_right (by decide) hi
      _ ≤ (5^2)^d := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*d) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008839.main := by
  intro h1 h2 k hk
  by_cases hu : k < 16384
  · obtain ⟨i,hsize,he⟩ := initial k hk hu
    exact zero_digit i _ hsize he
  let m := Nat.log 2 k
  have hb : 2^m ≤ k := Nat.pow_log_le_self _ (by omega)
  have hh : k < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) k
  have hm : 14 ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k ≠ 0)).mpr
    (show (2 : ℕ)^14 ≤ k from Nat.le_of_not_gt hu)
  rw [pow_succ] at hh
  have h := block h1 h2 hm (show k-2^m < 2^m by omega)
  rwa [Nat.add_sub_cancel' hb] at h

end OMA.R_oeis_a008839_R3
