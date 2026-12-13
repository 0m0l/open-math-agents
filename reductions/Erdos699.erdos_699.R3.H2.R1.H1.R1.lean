import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

/-!
# Dusart's prime interval from a theta estimate and two finite checks

The analytic argument follows P. Dusart, arXiv:1002.0442, Proposition 6.8.
For the finite part we use three elementary gap bounds, then a grid of
798950 intervals. We need just one prime in each grid interval, even at
the top of the range where the intervals are millions of integers wide.
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1

open Real Finset

/-- The Chebyshev error estimate used in the proof of Proposition 6.8,
restricted to the range beginning at 2^41. -/
def H1 : Prop := ∀ t : ℝ, 2 ^ 41 ≤ t →
    |Chebyshev.theta t - t| ≤ 0.0195 * t / (log t) ^ 2

/-- At each scale, certify a prime in the block following block m. -/
def H2 : Prop := ∀ k m : ℕ, k ≤ 18 → 42050 ≤ m → m < 84100 →
    ∃ p : ℕ, p.Prime ∧ (m + 1) * (160 * 2^k) < p ∧ p ≤ (m + 2) * (160 * 2^k)

/-- Three constant gap bounds below the first grid block. -/
def H3 : Prop := ∀ n : ℕ, 396738 ≤ n → n < 6728000 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + (if n < 492000 then 95
      else if n < 1340000 then 114 else 250)

/-- A strict increase in theta witnesses a prime, including the right endpoint. -/
theorem jump (x y : ℝ) (h : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  by_contra! hn
  have hxy : x ≤ y := le_of_not_gt fun he => h.not_ge (Chebyshev.theta_mono he.le)
  apply h.ne
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hp, hx⟩, hpr⟩
    exact ⟨⟨hp, hx.trans (Nat.floor_mono hxy)⟩, hpr⟩
  · rintro ⟨⟨hp, hy⟩, hpr⟩
    refine ⟨⟨hp, ?_⟩, hpr⟩
    apply (Nat.le_floor_iff' hp.ne').mpr
    exact le_of_not_gt fun hxp =>
      (hn p hpr hxp).not_ge ((Nat.le_floor_iff' hp.ne').mp hy)

/-- The two error terms leave a positive increase in theta. -/
private theorem tail (ha : H1) (x : ℝ) (hx : 2 ^ 41 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * log x ^ 2)) := by
  have xp : 0 < x := by linarith
  have hl : 1 ≤ log x := by
    have h := log_le_log (by norm_num) hx
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_gt_d9]
  have lp : 0 < log x := by linarith
  let y := x * (1 + 1 / (25 * log x ^ 2))
  have xy : x ≤ y := le_mul_of_one_le_right xp.le (by simp; positivity)
  have yp := xp.trans_le xy
  have ly := log_le_log xp xy
  have e := (abs_le.mp (ha y (hx.trans xy))).1
  have d := (abs_le.mp (ha x hx)).2
  have b : 0.0195 * y / log y ^ 2 ≤ 0.0195 * y / log x ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ lp.le ly 2)
  have c : x + 0.0195 * x / log x ^ 2 < y - 0.0195 * y / log x ^ 2 := by
    dsimp [y]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2)) xp.le]
  apply jump x y
  linarith

/-- Locate a block size d with 42050 d ≤ n < 84100 d. The upper
endpoint for one scale is the lower endpoint for the next. -/
private theorem locate (n : ℕ) (hn : 6728000 ≤ n) (j : ℕ)
    (hj : n < 84100 * (160 * 2^j)) :
    ∃ k : ℕ, k ≤ j ∧ 42050 * (160 * 2^k) ≤ n ∧ n < 84100 * (160 * 2^k) := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simpa using hn, hj⟩
  | succ j ih =>
    by_cases h : n < 84100 * (160 * 2^j)
    · obtain ⟨k, hk, h₁, h₂⟩ := ih h
      exact ⟨k, Nat.le_succ_of_le hk, h₁, h₂⟩
    · refine ⟨j+1, le_rfl, ?_, hj⟩
      rw [pow_succ]
      omega

/-- A prime in the next block is at distance at most 2d. The
choice 42050 = 2 * 25 * 29^2 absorbs this factor of two. -/
private theorem grid (hb : H2) (n : ℕ) (hn : 6728000 ≤ n) (ht : n < 2^41) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) * 25 * 29^2 ≤ n := by
  obtain ⟨k, hk, hlo, hhi⟩ := locate n hn 18 (by norm_num at ht ⊢; omega)
  let d := 160 * 2^k
  have hd : 0 < d := by unfold d; positivity
  let m := n / d
  have ml : 42050 ≤ m := (Nat.le_div_iff_mul_le hd).mpr hlo
  have mh : m < 84100 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  obtain ⟨p, hp, hl, hu⟩ := hb k m hk ml mh
  have left : m * d ≤ n := (Nat.le_div_iff_mul_le hd).mp (le_refl m)
  have right : n < (m + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self m)
  refine ⟨p, hp, right.trans hl, ?_⟩
  change p ≤ (m + 2) * d at hu
  change 42050 * d ≤ n at hlo
  rw [add_mul] at hu
  omega

/-- A lower bound for the window length at a single endpoint works
throughout the interval to its right. Bound the logarithm at a by
comparing a^m with 2^k. -/
private theorem length_bound (a g x : ℝ) (m k : ℕ) (ha : 10 ≤ a) (hg : 0 ≤ g)
    (hm : 0 < m) (hpow : a^m ≤ 2^k) (hnum : g * 25 * (k * 0.6932 / m)^2 ≤ a)
    (hx : a ≤ x) : g ≤ x / (25 * log x ^ 2) := by
  have ap : 0 < a := by linarith
  have xp : 0 < x := ap.trans_le hx
  have lp : 0 < log x := log_pos (by linarith)
  have al : 0 < log a := log_pos (by linarith)
  have ae : exp 2 ≤ a := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  have hlog : log a ≤ k * 0.6932 / m := by
    have h := log_le_log (by positivity) hpow
    rw [log_pow, log_pow] at h
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
  have base : g * 25 * log a ^ 2 ≤ a :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ al.le hlog 2) (by positivity)) hnum
  have mono : log x / √x ≤ log a / √a :=
    log_div_sqrt_antitoneOn ae (ae.trans hx) hx
  have sq := pow_le_pow_left₀ (by positivity) mono 2
  rw [div_pow, div_pow, sq_sqrt xp.le, sq_sqrt ap.le] at sq
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  apply (div_le_one xp).mp
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ g * 25)).trans
    (by rw [← mul_div_assoc]; exact (div_le_one ap).mpr base)

private theorem small (hc : H3) (n : ℕ) (hn : 396738 ≤ n) (ht : n < 6728000)
    (x : ℝ) (nx : (n : ℝ) ≤ x) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) - n ≤ x / (25 * log x ^ 2) := by
  obtain ⟨p, hp, hpn, hg⟩ := hc n hn ht
  refine ⟨p, hp, hpn, ?_⟩
  split_ifs at hg with h₁ h₂
  · have h : (p : ℝ) ≤ n + 95 := by exact_mod_cast hg
    apply le_trans (show (p : ℝ) - n ≤ 95 by linarith)
    apply length_bound 396738 95 x 5 93 <;> norm_num
    exact le_trans (by exact_mod_cast hn : (396738 : ℝ) ≤ n) nx
  · have h : (p : ℝ) ≤ n + 114 := by exact_mod_cast hg
    apply le_trans (show (p : ℝ) - n ≤ 114 by linarith)
    apply length_bound 492000 114 x 11 208 <;> norm_num
    exact le_trans (by exact_mod_cast le_of_not_gt h₁ : (492000 : ℝ) ≤ n) nx
  · have h : (p : ℝ) ≤ n + 250 := by exact_mod_cast hg
    apply le_trans (show (p : ℝ) - n ≤ 250 by linarith)
    apply length_bound 1340000 250 x 1 21 <;> norm_num
    exact le_trans (by exact_mod_cast le_of_not_gt h₂ : (1340000 : ℝ) ≤ n) nx

theorem main : H1 → H2 → H3 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H1 := by
  intro ha hb hc x hx
  by_cases ht : 2 ^ 41 ≤ x
  · exact tail ha x ht
  have xp : 0 < x := by linarith
  have lp : 0 < log x := log_pos (by linarith)
  let n := ⌊x⌋₊
  have nx : (n : ℝ) ≤ x := Nat.floor_le xp.le
  suffices h : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) - n ≤ x / (25 * log x ^ 2) by
    obtain ⟨p, hp, hn, he⟩ := h
    refine ⟨p, hp, (Nat.floor_lt xp.le).mp hn, ?_⟩
    rw [mul_add, mul_one, ← mul_div_assoc, mul_one]
    linarith
  by_cases hm : n < 6728000
  · exact small hc n (Nat.le_floor (by push_cast; exact hx)) hm x nx
  have hn : n < 2 ^ 41 := (Nat.floor_lt xp.le).mpr (by
    push_cast
    norm_num at ht ⊢
    exact ht)
  obtain ⟨p, hp, hnp, hg⟩ := grid hb n (le_of_not_gt hm) hn
  have hl : log x ≤ 29 := by
    have h := log_le_log xp (le_of_not_ge ht)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have gg : ((p : ℝ) - n) * 25 * 29^2 ≤ n := by
    rw [← Nat.cast_sub hnp.le]
    exact_mod_cast hg
  have pn : (n : ℝ) < p := by exact_mod_cast hnp
  refine ⟨p, hp, hnp, ?_⟩
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le hl 2)
    (by linarith : 0 ≤ ((p : ℝ) - n) * 25)).trans (gg.trans nx)

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H1_R1
