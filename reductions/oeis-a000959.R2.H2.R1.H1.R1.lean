import OMAReductions.R_oeis_a000959_R2_H2_R1

-- Reduction of oeis-a000959.R2.H2.R1.H1
-- Credit: @Wineondili

namespace OMA.R_oeis_a000959_R2_H2_R1_H1_R1

open Finset OMA.S_oeis_a000959

/-- Finite local certificates. At some depth the incoming diagonal reaches 0 or 2. -/
def H1 : Prop := ∀ i < 65536, ∃ m ≤ min i 128,
  gilbreath (b 2) (1 + m) (i + 1 - m) ≤ 2

/-- Initial bound on ordinary gaps, covering the entire first large square shell. -/
def H2 : Prop := ∀ i < 262144, lucky (i + 2) - lucky (i + 1) ≤ 258

/-- A first crossing of a doubled excess-gap threshold has a crossing of the preceding
threshold at or before one quarter of its index. Thresholds never reached need no witnesses. -/
def H3 : Prop := ∀ (m i : ℕ), 8 ≤ m →
  2 + 2 ^ (m + 1) < lucky (i + 2) - lucky (i + 1) →
  (∀ j < i, lucky (j + 2) - lucky (j + 1) ≤ 2 + 2 ^ (m + 1)) →
  ∃ j : ℕ, 4 * j ≤ i ∧ 2 + 2 ^ m < lucky (j + 2) - lucky (j + 1)

/-- The absolute-difference recursion bounds an incoming gap by any prefix of the
preceding right edge plus the value left on the new diagonal. -/
lemma edge_prefix (i m : ℕ) (hm : m ≤ i) :
    gilbreath (b 2) 1 (i+1) ≤
      (∑ j ∈ range m, gilbreath (b 2) (1+j) (i-j)) +
      gilbreath (b 2) (1+m) (i+1-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (by omega)
    have step : gilbreath (b 2) (1+m) (i+1-m) - gilbreath (b 2) (1+m) (i-m) ≤
        gilbreath (b 2) (1+(m+1)) (i+1-(m+1)) := by
      rw [show i+1-(m+1) = i-m by omega, show i+1-m = (i-m)+1 by omega]
      exact le_abs_self _
    rw [sum_range_succ]
    omega

lemma small_diagonal (cert : H1) (i : ℕ) (hi : i < 65536) :
    gilbreath (b 2) 1 (i+1) ≤ 2 + ∑ j ∈ range (min i 128), gilbreath (b 2) (1+j) (i-j) := by
  obtain ⟨m, hm, hd⟩ := cert i hi
  have hp := edge_prefix i m (hm.trans (min_le_left _ _))
  have hs : (∑ j ∈ range m, gilbreath (b 2) (1+j) (i-j)) ≤
      ∑ j ∈ range (min i 128), gilbreath (b 2) (1+j) (i-j) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun j _ _ => OMA.R_oeis_a000959_R2.row_nonnegative _ _ (by omega))
  omega

lemma stage_strict (k : ℕ) : StrictMono (s k) := by
  induction k with
  | zero => intro a b h; change 2*a+1 < 2*b+1; omega
  | succ k ih =>
    intro a b h
    exact ih (Nat.add_lt_add_of_lt_of_le h (Nat.div_le_div_right h.le))

lemma lucky_increases (n : ℕ) : lucky n < lucky (n+1) := by
  have first := stage_strict n (Nat.lt_succ_self n)
  have next := (stage_strict n).monotone (Nat.le_add_right (n+1) ((n+1)/(s n (n+1)-1)))
  exact first.trans_le next

lemma ordinary_gap (i : ℕ) (hi : 2 ≤ i) : gilbreath (b 2) 1 (i+1) =
    ((lucky (i+2) - lucky (i+1) : ℕ) : ℤ) := by
  have h : lucky (i+1) < lucky (i+2) := lucky_increases (i+1)
  change |b 2 (i+2) - b 2 (i+1)| = _
  simp only [b, if_neg (show i+2 ≠ 0 by omega), if_neg (show i+2 ≠ 2 by omega),
    if_neg (show i+1 ≠ 0 by omega), if_neg (show i+1 ≠ 2 by omega)]
  rw [abs_of_nonneg (by omega)]
  omega

/-- A first-crossing comparison and the finite base propagate absolute lower bounds
on all threshold-crossing indices. No unboundedness assumption on the gaps is needed. -/
lemma crossing_index (base : H2) (records : H3) (m : ℕ) (hm : 8 ≤ m) :
    ∀ i, 2 + 2 ^ m < lucky (i+2) - lucky (i+1) → 4 ^ (m+1) ≤ i := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro i h
    by_contra! hi
    norm_num at h hi
    exact (Nat.not_lt_of_ge (base i hi)) h
  | succ m hm ih =>
    intro i hi
    let P := fun j : ℕ => 2 + 2^(m+1) < lucky (j+2) - lucky (j+1)
    have existsP : ∃ j, P j := ⟨i,hi⟩
    classical
    let a := Nat.find existsP
    have ha : P a := Nat.find_spec existsP
    have hmin : ∀ j < a, lucky (j+2) - lucky (j+1) ≤ 2 + 2^(m+1) := by
      intro j hj
      exact Nat.le_of_not_gt (Nat.find_min existsP hj)
    obtain ⟨j, hj, large⟩ := records m a hm ha hmin
    have low := ih j large
    have last : a ≤ i := Nat.find_min' existsP hi
    rw [pow_succ]
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000959_R2_H2_R1.H1 := by
  intro cert base records i
  by_cases hi : i < 65536
  · exact Or.inl (small_diagonal cert i hi)
  · right
    let m := Nat.log 4 i
    have pos : i ≠ 0 := by omega
    have h8 : 8 ≤ m := Nat.le_log_of_pow_le (by decide) (by change 65536 ≤ i; omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have lo : 4^m ≤ i := Nat.pow_log_le_self 4 pos
    have upper : i < 4^(m+1) := Nat.lt_pow_succ_log_self (by decide) i
    have within : lucky (i+2) - lucky (i+1) ≤ 2 + 2^m := by
      by_contra! h
      exact upper.not_ge (crossing_index base records m h8 i h)
    refine ⟨k, ?_, ?_⟩
    · change (2 ^ k.succ) ^ 2 ≤ i
      rw [← hk, ← pow_mul, Nat.mul_comm m 2, pow_mul]
      exact lo
    · rw [ordinary_gap i (by omega)]
      rw [hk, pow_succ] at within
      exact_mod_cast (by omega : lucky (i+2) - lucky (i+1) ≤ 2 + 2 * 2^k)

end OMA.R_oeis_a000959_R2_H2_R1_H1_R1
