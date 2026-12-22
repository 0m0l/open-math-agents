-- Credit: @longvvy

import OMAReductions.R_arxiv_2006_11634_R1_H1_R1

/-!
Proof of `OMA.R_arxiv_2006_11634_R1_H1_R1.H1`: every real seed `x ∈ [5, 52)` (in fact,
every `x ∈ [0, 52)`) eventually enters `(-∞, 4]` under the fractional Collatz map `step`.
Using `central_basins` from `OMA.R_arxiv_2006_11634_R1` to cover `[0, 5)`, we extend the
verified region across all unit intervals `[m, m + 1)` (`m = 5, ..., 51`) via a verified
dyadic interval-propagation procedure over pure `Nat` arithmetic.
-/

namespace Arxiv200611634BoundedReturn

open OMA.S_arxiv_2006_11634
open OMA.R_arxiv_2006_11634_R1

private def P (x : ℝ) : Prop :=
  ∃ t : ℕ, step^[t] x ≤ 4

private lemma P_back {x : ℝ} (h : P (step x)) : P x := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

private lemma P_base {x : ℝ} (hx5 : x < 5) : P x := by
  by_cases h4 : x ≤ 4
  · exact ⟨0, h4⟩
  · obtain ⟨N, hN⟩ := central_basins.2 x ⟨by linarith, hx5⟩
    have hfl : ⌊step^[N] x⌋ = 1 := by simpa [floorCycle] using hN 0
    have hlt := (Int.floor_eq_iff.mp hfl).2
    norm_num at hlt
    exact ⟨N, by linarith⟩

private def allSet (mask lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => mask.testBit lo && allSet mask (lo + 1) n

private lemma allSet_sound {mask lo n : ℕ} (h : allSet mask lo n = true)
    {k : ℕ} (h1 : lo ≤ k) (h2 : k < lo + n) : mask.testBit k = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [allSet, Bool.and_eq_true] at h
    by_cases hk : k = lo
    · simpa [hk] using h.1
    · exact ih h.2 (by omega) (by omega)

private def normStep (a b d : ℕ) : ℕ × ℕ × ℕ :=
  if a % 2 == 0 && b % 2 == 0 && d % 4 == 0 then
    (a / 2, b / 2, d / 2)
  else
    (a, b, d)

private lemma normStep_spec (a b d : ℕ) (hd : 0 < d) (heven : 2 ∣ d) :
    let p := normStep a b d
    0 < p.2.2 ∧ 2 ∣ p.2.2 ∧
      (p.1 : ℝ) / p.2.2 = (a : ℝ) / d ∧
      (p.2.1 : ℝ) / p.2.2 = (b : ℝ) / d := by
  unfold normStep
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨ha2, hb2⟩, hd4⟩
    have hd2_pos : 0 < d / 2 := by omega
    have hd2_even : 2 ∣ d / 2 := by omega
    have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (show d = 2 * (d / 2) by omega)
    have ha_eq : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) := by exact_mod_cast (show a = 2 * (a / 2) by omega)
    have hb_eq : (b : ℝ) = 2 * ((b / 2 : ℕ) : ℝ) := by exact_mod_cast (show b = 2 * (b / 2) by omega)
    have hd2_ne : ((d / 2 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨hd2_pos, hd2_even, ?_, ?_⟩
    · rw [ha_eq, hd_eq]; field_simp [hd2_ne]
    · rw [hb_eq, hd_eq]; field_simp [hd2_ne]
  · exact ⟨hd, heven, rfl, rfl⟩

private def checkInterval : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, mask, a, b, d =>
    if b ≤ a then true
    else if b ≤ 52 * d && allSet mask (a / d) ((b + d - 1) / d - a / d) then true
    else
      let h := (2 * a) / d
      let mid := (h + 1) * (d / 2)
      if b ≤ mid then
        let p := if h % 2 == 0 then normStep a b (2 * d)
                 else normStep (3 * a + d) (3 * b + d) (2 * d)
        checkInterval fuel mask p.1 p.2.1 p.2.2
      else
        let p1 := if h % 2 == 0 then normStep a mid (2 * d)
                  else normStep (3 * a + d) (3 * mid + d) (2 * d)
        let p2 := normStep mid b d
        checkInterval fuel mask p1.1 p1.2.1 p1.2.2 &&
          checkInterval fuel mask p2.1 p2.2.1 p2.2.2

private lemma single_cell_step {a u d : ℕ} (hd : 0 < d) (heven : 2 ∣ d)
    (hu : u ≤ ((2 * a) / d + 1) * (d / 2))
    {x : ℝ} (hxa : (a : ℝ) / d ≤ x) (hxu : x < (u : ℝ) / d) :
    let h := (2 * a) / d
    if h % 2 == 0 then
      (a : ℝ) / ((2 * d : ℕ) : ℝ) ≤ step x ∧ step x < (u : ℝ) / ((2 * d : ℕ) : ℝ)
    else
      ((3 * a + d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) ≤ step x ∧
        step x < ((3 * u + d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) := by
  intro h
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hh_lo : (h : ℝ) / 2 ≤ (a : ℝ) / d := by
    have hnat : h * d ≤ 2 * a := Nat.div_mul_le_self (2 * a) d
    have hR : (h : ℝ) * (d : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by norm_num) hdR]
    linarith
  have hmid_eq : 2 * ((h + 1) * (d / 2)) = (h + 1) * d := by
    obtain ⟨m, rfl⟩ := heven
    have : 2 * m / 2 = m := by omega
    rw [this]
    ring
  have hu_hi : (u : ℝ) / d ≤ ((h : ℝ) + 1) / 2 := by
    have hu' : u ≤ (h + 1) * (d / 2) := hu
    have hnat : 2 * u ≤ (h + 1) * d := by omega
    have hR : 2 * (u : ℝ) ≤ ((h : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat
    rw [div_le_div_iff₀ hdR (by norm_num)]
    linarith
  have hx_lo : (h : ℝ) / 2 ≤ x := hh_lo.trans hxa
  have hx_hi : x < ((h : ℝ) + 1) / 2 := lt_of_lt_of_le hxu hu_hi
  let z : ℤ := ((h / 2 : ℕ) : ℤ)
  have hzR : (z : ℝ) = ((h / 2 : ℕ) : ℝ) := Int.cast_natCast (h / 2)
  split_ifs with hpar
  · simp only [beq_iff_eq] at hpar
    have h2 : (h : ℝ) = 2 * ((h / 2 : ℕ) : ℝ) := by exact_mod_cast (show h = 2 * (h / 2) by omega)
    have hst : step x = x / 2 :=
      lower_branch z (by rw [hzR]; linarith) (by rw [hzR]; linarith)
    rw [hst]
    have h1 : (a : ℝ) / ((2 * d : ℕ) : ℝ) = ((a : ℝ) / d) / 2 := by push_cast; ring
    have h2' : (u : ℝ) / ((2 * d : ℕ) : ℝ) = ((u : ℝ) / d) / 2 := by push_cast; ring
    rw [h1, h2']
    exact ⟨by linarith, by linarith⟩
  · simp only [beq_iff_eq] at hpar
    have h2 : (h : ℝ) = 2 * ((h / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show h = 2 * (h / 2) + 1 by omega)
    have hst : step x = (3 * x + 1) / 2 :=
      upper_branch z (by rw [hzR]; linarith) (by rw [hzR]; linarith)
    rw [hst]
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have h1 : ((3 * a + d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) = (3 * ((a : ℝ) / d) + 1) / 2 := by
      push_cast; field_simp [hd_ne]
    have h2' : ((3 * u + d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) = (3 * ((u : ℝ) / d) + 1) / 2 := by
      push_cast; field_simp [hd_ne]
    rw [h1, h2']
    exact ⟨by linarith, by linarith⟩

private lemma checkInterval_sound (fuel mask : ℕ)
    (hmask : ∀ k < 52, mask.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x) :
    ∀ a b d : ℕ, 0 < d → 2 ∣ d → checkInterval fuel mask a b d = true →
      ∀ x : ℝ, (a : ℝ) / d ≤ x → x < (b : ℝ) / d → P x := by
  induction fuel with
  | zero =>
    intro a b d _ _ hok
    simp [checkInterval] at hok
  | succ fuel ih =>
    intro a b d hd heven hok x hxa hxb
    unfold checkInterval at hok
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    by_cases hba : b ≤ a
    · have habR : (b : ℝ) / d ≤ (a : ℝ) / d :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hba) (le_of_lt hdR)
      linarith
    rw [if_neg hba] at hok
    by_cases hcov : (b ≤ 52 * d && allSet mask (a / d) ((b + d - 1) / d - a / d)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
      rcases hcov with ⟨hb52, hall⟩
      have hx0 : 0 ≤ x := le_trans (by positivity) hxa
      let k := ⌊x⌋₊
      have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hxk : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
      have hlo_le : a / d ≤ k := by
        apply Nat.le_floor
        have hnat : (a / d) * d ≤ a := Nat.div_mul_le_self a d
        have hR : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
        have hdiv : ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d := (le_div_iff₀ hdR).mpr hR
        exact hdiv.trans hxa
      have hk_lt : k < (b + d - 1) / d := by
        by_contra hk_ge
        push Not at hk_ge
        have hmod : (b + d - 1) % d < d := Nat.mod_lt _ hd
        have hdiv_eq : d * ((b + d - 1) / d) + (b + d - 1) % d = b + d - 1 :=
          Nat.div_add_mod (b + d - 1) d
        have hb_le : b ≤ k * d := by
          have h1 : b ≤ d * ((b + d - 1) / d) := by omega
          have h2 : d * ((b + d - 1) / d) ≤ d * k := Nat.mul_le_mul_left d hk_ge
          linarith
        have hR : (b : ℝ) ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast hb_le
        have hdiv : (b : ℝ) / d ≤ (k : ℝ) := (div_le_iff₀ hdR).mpr hR
        linarith
      have hhi52 : (b + d - 1) / d ≤ 52 := by
        have hlt : b + d - 1 < 53 * d := by omega
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
      have hbit : mask.testBit k = true := allSet_sound hall hlo_le (by omega)
      exact hmask k (by omega) hbit x hkx hxk
    rw [if_neg hcov] at hok
    dsimp only at hok
    by_cases hmid : b ≤ ((2 * a) / d + 1) * (d / 2)
    · rw [if_pos hmid] at hok
      have hst := single_cell_step hd heven hmid hxa hxb
      dsimp only at hst hok
      have h2d_pos : 0 < 2 * d := by omega
      have h2d_even : 2 ∣ 2 * d := ⟨d, rfl⟩
      by_cases hpar : ((2 * a) / d % 2 == 0) = true
      · rw [if_pos hpar] at hst hok
        obtain ⟨hp_pos, hp_even, hp_lo, hp_hi⟩ := normStep_spec a b (2 * d) h2d_pos h2d_even
        exact P_back (ih _ _ _ hp_pos hp_even hok (step x) (hp_lo.symm ▸ hst.1) (hp_hi.symm ▸ hst.2))
      · rw [if_neg hpar] at hst hok
        obtain ⟨hp_pos, hp_even, hp_lo, hp_hi⟩ :=
          normStep_spec (3 * a + d) (3 * b + d) (2 * d) h2d_pos h2d_even
        exact P_back (ih _ _ _ hp_pos hp_even hok (step x) (hp_lo.symm ▸ hst.1) (hp_hi.symm ▸ hst.2))
    · rw [if_neg hmid] at hok
      simp only [Bool.and_eq_true] at hok
      let mid := ((2 * a) / d + 1) * (d / 2)
      by_cases hxmid : x < (mid : ℝ) / d
      · have hst := single_cell_step hd heven (le_refl mid) hxa hxmid
        dsimp only at hst
        have h2d_pos : 0 < 2 * d := by omega
        have h2d_even : 2 ∣ 2 * d := ⟨d, rfl⟩
        have hok1 := hok.1
        by_cases hpar : ((2 * a) / d % 2 == 0) = true
        · rw [if_pos hpar] at hst hok1
          obtain ⟨hp_pos, hp_even, hp_lo, hp_hi⟩ := normStep_spec a mid (2 * d) h2d_pos h2d_even
          exact P_back (ih _ _ _ hp_pos hp_even hok1 (step x) (hp_lo.symm ▸ hst.1) (hp_hi.symm ▸ hst.2))
        · rw [if_neg hpar] at hst hok1
          obtain ⟨hp_pos, hp_even, hp_lo, hp_hi⟩ :=
            normStep_spec (3 * a + d) (3 * mid + d) (2 * d) h2d_pos h2d_even
          exact P_back (ih _ _ _ hp_pos hp_even hok1 (step x) (hp_lo.symm ▸ hst.1) (hp_hi.symm ▸ hst.2))
      · obtain ⟨hp_pos, hp_even, hp_lo, hp_hi⟩ := normStep_spec mid b d hd heven
        exact ih _ _ _ hp_pos hp_even hok.2 x (hp_lo.symm ▸ le_of_not_gt hxmid) (hp_hi.symm ▸ hxb)

private def finalMask : ℕ → List ℕ → ℕ
  | mask, [] => mask
  | mask, m :: rest => finalMask (mask ||| (1 <<< m)) rest

private def checkOrder (fuel : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | mask, m :: rest =>
    checkInterval fuel mask (2 * m) (2 * m + 2) 2 &&
      checkOrder fuel (mask ||| (1 <<< m)) rest

private lemma add_mask_bit {mask m : ℕ}
    (hmask : ∀ k < 52, mask.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x)
    (hm : ∀ x : ℝ, (m : ℝ) ≤ x → x < (m : ℝ) + 1 → P x) :
    ∀ k < 52, (mask ||| (1 <<< m)).testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
  intro k hk hbit x h1 h2
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hbit | hbit
  · exact hmask k hk hbit x h1 h2
  · rw [Nat.testBit_shiftLeft] at hbit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hkm : k = m := by
      have h0 : k - m = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit.2
      omega
    subst hkm
    exact hm x h1 h2

private lemma join_dyadic {L : ℝ} {b1 d1 a2 b2 d2 : ℕ}
    (h1 : ∀ x : ℝ, L ≤ x → x < (b1 : ℝ) / d1 → P x)
    (h2 : ∀ x : ℝ, (a2 : ℝ) / d2 ≤ x → x < (b2 : ℝ) / d2 → P x)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (heq : b1 * d2 = a2 * d1) :
    ∀ x : ℝ, L ≤ x → x < (b2 : ℝ) / d2 → P x := by
  intro x hlo hhi
  have hmid : (b1 : ℝ) / d1 = (a2 : ℝ) / d2 := by
    have h1' : (d1 : ℝ) ≠ 0 := by positivity
    have h2' : (d2 : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff h1' h2']
    exact_mod_cast heq
  by_cases h : x < (b1 : ℝ) / d1
  · exact h1 x hlo h
  · exact h2 x (hmid ▸ le_of_not_gt h) hhi

private lemma checkOrder_sound (fuel : ℕ) (ms : List ℕ) :
    ∀ mask : ℕ,
      (∀ k < 52, mask.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x) →
      checkOrder fuel mask ms = true →
      ∀ k < 52, (finalMask mask ms).testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
  induction ms with
  | nil =>
    intro mask hmask _
    exact hmask
  | cons m rest ih =>
    intro mask hmask hok
    simp only [checkOrder, Bool.and_eq_true] at hok
    have hm : ∀ x : ℝ, (m : ℝ) ≤ x → x < (m : ℝ) + 1 → P x := by
      intro x h1 h2
      refine checkInterval_sound fuel mask hmask (2 * m) (2 * m + 2) 2 (by omega) ⟨1, rfl⟩ hok.1 x ?_ ?_
      · push_cast; linarith
      · push_cast; linarith
    exact ih (mask ||| (1 <<< m)) (add_mask_bit hmask hm) hok.2

private def order1 : List ℕ :=
  [15, 7, 31, 27, 23, 20, 47, 36, 45, 39, 34, 22, 19, 14, 13, 12, 11, 9, 8, 5,
   40, 35, 29, 28, 26, 25, 18, 17, 16, 10, 6, 51, 50, 44, 38, 33, 49, 48, 43, 42,
   37, 32, 24, 21]

private def mask0 : ℕ := 31
private def mask1Val : ℕ := 4431030786195455
private def mask2Val : ℕ := 4501399530373119
private def mask3Val : ℕ := 4503598553628671
private def mask4Val : ℕ := 4503599627370495

private lemma hmask1_eq : finalMask mask0 order1 = mask1Val := by decide +kernel
private lemma hmask2_eq : mask1Val ||| (1 <<< 46) = mask2Val := by decide +kernel
private lemma hmask3_eq : mask2Val ||| (1 <<< 41) = mask3Val := by decide +kernel
private lemma hmask4_eq : finalMask mask3Val [30] = mask4Val := by decide +kernel

private lemma hcert1 : checkOrder 150 mask0 order1 = true := by decide +kernel

private lemma h46_0 : checkInterval 550 mask1Val 101155069755392 103150423184099 2199023255552 = true := by decide +kernel
private lemma h46_1 : checkInterval 580 mask1Val 206300846368198 206300846368207 4398046511104 = true := by decide +kernel
private lemma h46_2 : checkInterval 710 mask1Val 206300846368207 206300898131968 4398046511104 = true := by decide +kernel
private lemma h46_3 : checkInterval 350 mask1Val 402931441664 402937879387 8589934592 = true := by decide +kernel
private lemma h46_4 : checkInterval 590 mask1Val 1650433553969152 1650433553972907 35184372088832 = true := by decide +kernel
private lemma h46_5 : checkInterval 590 mask1Val 1650433553972907 1650433553972984 35184372088832 = true := by decide +kernel
private lemma h46_6 : checkInterval 710 mask1Val 206304194246623 206304249380864 4398046511104 = true := by decide +kernel
private lemma h46_7 : checkInterval 350 mask1Val 24593383 24641536 524288 = true := by decide +kernel

private lemma h41_0 : checkInterval 310 mask2Val 671744 682287 16384 = true := by decide +kernel
private lemma h41_1 : checkInterval 430 mask2Val 1397323776 1397325773 33554432 = true := by decide +kernel
private lemma h41_2 : checkInterval 430 mask2Val 1397325773 1397325792 33554432 = true := by decide +kernel
private lemma h41_3 : checkInterval 390 mask2Val 43666431 44040192 1048576 = true := by decide +kernel

private lemma hcert4 : checkOrder 50 mask3Val [30] = true := by decide +kernel
private lemma hmask4_all : allSet mask4Val 0 52 = true := by decide +kernel

private theorem solve_H1 : OMA.R_arxiv_2006_11634_R1_H1_R1.H1 := by
  have hmask0 : ∀ k < 52, mask0.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
    intro k _ hbit x _ h2
    have hk5 : k < 5 := by
      rw [mask0, Nat.testBit, Nat.shiftRight_eq_div_pow] at hbit
      have hdiv : 31 / 2 ^ k % 2 = 1 := by simpa using hbit
      by_contra hge
      have hpow : 32 ≤ 2 ^ k := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hzero : 31 / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hx5 : x < 5 := by
      have : (k : ℝ) + 1 ≤ 5 := by exact_mod_cast hk5
      linarith
    exact P_base hx5
  have hmask1 : ∀ k < 52, mask1Val.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
    rw [← hmask1_eq]
    exact checkOrder_sound 150 order1 mask0 hmask0 hcert1
  have hm46 : ∀ x : ℝ, (46 : ℝ) ≤ x → x < (46 : ℝ) + 1 → P x := by
    have c0 := checkInterval_sound 550 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_0
    have c1 := checkInterval_sound 580 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_1
    have c2 := checkInterval_sound 710 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_2
    have c3 := checkInterval_sound 350 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_3
    have c4 := checkInterval_sound 590 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_4
    have c5 := checkInterval_sound 590 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_5
    have c6 := checkInterval_sound 710 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_6
    have c7 := checkInterval_sound 350 mask1Val hmask1 _ _ _ (by decide) (by decide) h46_7
    have j1 := join_dyadic c0 c1 (by decide) (by decide) (by decide)
    have j2 := join_dyadic j1 c2 (by decide) (by decide) (by decide)
    have j3 := join_dyadic j2 c3 (by decide) (by decide) (by decide)
    have j4 := join_dyadic j3 c4 (by decide) (by decide) (by decide)
    have j5 := join_dyadic j4 c5 (by decide) (by decide) (by decide)
    have j6 := join_dyadic j5 c6 (by decide) (by decide) (by decide)
    have j7 := join_dyadic j6 c7 (by decide) (by decide) (by decide)
    intro x hlo hhi
    exact j7 x (by norm_num; linarith) (by norm_num; linarith)
  have hmask2 : ∀ k < 52, mask2Val.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
    rw [← hmask2_eq]
    exact add_mask_bit hmask1 hm46
  have hm41 : ∀ x : ℝ, (41 : ℝ) ≤ x → x < (41 : ℝ) + 1 → P x := by
    have c0 := checkInterval_sound 310 mask2Val hmask2 _ _ _ (by decide) (by decide) h41_0
    have c1 := checkInterval_sound 430 mask2Val hmask2 _ _ _ (by decide) (by decide) h41_1
    have c2 := checkInterval_sound 430 mask2Val hmask2 _ _ _ (by decide) (by decide) h41_2
    have c3 := checkInterval_sound 390 mask2Val hmask2 _ _ _ (by decide) (by decide) h41_3
    have j1 := join_dyadic c0 c1 (by decide) (by decide) (by decide)
    have j2 := join_dyadic j1 c2 (by decide) (by decide) (by decide)
    have j3 := join_dyadic j2 c3 (by decide) (by decide) (by decide)
    intro x hlo hhi
    exact j3 x (by norm_num; linarith) (by norm_num; linarith)
  have hmask3 : ∀ k < 52, mask3Val.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
    rw [← hmask3_eq]
    exact add_mask_bit hmask2 hm41
  have hmask4 : ∀ k < 52, mask4Val.testBit k = true → ∀ x : ℝ, (k : ℝ) ≤ x → x < k + 1 → P x := by
    rw [← hmask4_eq]
    exact checkOrder_sound 50 [30] mask3Val hmask3 hcert4
  intro x hx5 hx52 _ _
  have hx0 : 0 ≤ x := by linarith
  let k := ⌊x⌋₊
  have hk52 : k < 52 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx52)
  have hbit : mask4Val.testBit k = true := allSet_sound hmask4_all (Nat.zero_le k) (by omega)
  exact hmask4 k hk52 hbit x (Nat.floor_le hx0) (Nat.lt_floor_add_one x)

end Arxiv200611634BoundedReturn

theorem OMA.solution : OMA.R_arxiv_2006_11634_R1_H1_R1.H1 :=
  Arxiv200611634BoundedReturn.solve_H1
