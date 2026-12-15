import OMAReductions.R_oeis_a093811_R2_H3_R1

-- Step oeis-a093811.R2.H3.R1.H1: hypothesis H1 of reduction oeis-a093811.R2.H3.R1
-- Credit: @mt211211
-- H1 := recordAt (10 ^ 5 - 2)

/-!
`10^5 - 2 = 99998` is a strict record of the divisor digit-product sum:
`digitProductSum 99998 = 78735`, while every `m` in `[1, 99997]` has
`digitProductSum m < 78735` (the largest value there is 72038, at `m = 99996`).

The direct sum over `Nat.divisors m` costs `m` kernel steps per index. Instead each
divisor `d ≤ √m` is paired with `m / d` (`Nat.sum_div_divisors`), so one index costs
about `√m` steps. Digit products use a fuel-bounded recursion proved equal to
`(Nat.digits 10 d).prod`. The range is checked in kernel-evaluated chunks of 50 indices, evaluated one after another inside\neight tactic proofs (one tactic proof keeps the kernel's memory flat; many small theorems do not).
-/

namespace A093811Record99998

open OMA.S_oeis_a093811 Finset

/-- Product of the decimal digits of `d`, with fuel `f`. -/
def dprod : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, d => if d = 0 then 1 else (d % 10) * dprod f (d / 10)

theorem dprod_eq : ∀ f d : ℕ, d ≤ f → dprod f d = (Nat.digits 10 d).prod
  | 0, d, h => by
      obtain rfl : d = 0 := by omega
      simp [dprod]
  | f+1, d, h => by
      by_cases hd : d = 0
      · subst hd; simp [dprod]
      · rw [dprod, if_neg hd, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hd),
          List.prod_cons, dprod_eq f (d / 10) (by omega)]

/-- Digit product of `d`. -/
def P (d : ℕ) : ℕ := dprod d d

theorem P_eq (d : ℕ) : P d = (Nat.digits 10 d).prod := dprod_eq d d le_rfl

/-- Contribution of the divisor pair `(d, m / d)`, counted from the side `d * d ≤ m`. -/
def T (m d : ℕ) : ℕ := if d * d = m then P d else if d * d < m then P d + P (m / d) else 0

/-- Kernel-friendly form of `if d ∣ m then T m d else 0`, using only `Nat.beq`/`Nat.blt`. -/
def termR (m d : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod m d) 0)
    (cond (Nat.beq (Nat.mul d d) m) (P d)
      (cond (Nat.blt (Nat.mul d d) m) (Nat.add (P d) (P (Nat.div m d))) 0)) 0

theorem termR_eq (m d : ℕ) : termR m d = if d ∣ m then T m d else 0 := by
  have e : termR m d = cond (Nat.beq (m % d) 0)
      (cond (Nat.beq (d * d) m) (P d) (cond (Nat.blt (d * d) m) (P d + P (m / d)) 0)) 0 := rfl
  rw [e]
  simp only [T, Bool.cond_eq_ite, Nat.beq_eq, Nat.blt_eq, Nat.dvd_iff_mod_eq_zero]

/-- `∑ d ∈ [1, K], termR m d`, as a primitive recursion the kernel runs fast. -/
def loopR (m K : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (termR m (Nat.succ k))) K

theorem loopR_eq (m : ℕ) : ∀ K, loopR m K = ∑ d ∈ Icc 1 K, if d ∣ m then T m d else 0
  | 0 => by simp [loopR]
  | K + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), ← loopR_eq m K, ← termR_eq]
    rfl

theorem cofactor_iff {m d : ℕ} (hd : d ∣ m) (hm : 0 < m) :
    m < (m / d) * (m / d) ↔ d * d < m := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [Nat.mul_div_cancel_left e hd0]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : e ≤ d := by
      by_contra hc'
      push Not at hc'
      have : d * d < d * e := Nat.mul_lt_mul_of_pos_left hc' hd0
      omega
    have : d * e ≥ e * e := Nat.mul_le_mul_right e this
    omega
  · intro h
    have hde : d < e := by
      by_contra hc
      push Not at hc
      have : d * e ≤ d * d := Nat.mul_le_mul_left d hc
      omega
    have : d * e < e * e := Nat.mul_lt_mul_of_pos_right hde he0
    exact this

theorem sum_P_eq_sum_T (m : ℕ) (hm : 0 < m) :
    ∑ d ∈ m.divisors, P d = ∑ d ∈ m.divisors, T m d := by
  have hsplit : ∀ d, P d = (if d * d ≤ m then P d else 0) + (if m < d * d then P d else 0) := by
    intro d
    by_cases h : d * d ≤ m
    · simp [h, show ¬ m < d * d by omega]
    · simp [h, show m < d * d by omega]
  rw [Finset.sum_congr rfl (fun d _ => hsplit d), Finset.sum_add_distrib]
  rw [← Nat.sum_div_divisors m (fun e => if m < e * e then P e else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  simp only [cofactor_iff hdm hm]
  unfold T
  by_cases h1 : d * d = m
  · simp [h1]
  · by_cases h2 : d * d < m
    · simp [h1, h2, show d * d ≤ m by omega]
    · simp [h1, h2, show ¬ d * d ≤ m by omega]

theorem dps_eq_loop (m K : ℕ) (hm : 0 < m) (hK : m < (K + 1) * (K + 1)) :
    digitProductSum m = loopR m K := by
  have h1 : digitProductSum m = ∑ d ∈ m.divisors, P d := by
    simp only [digitProductSum, P_eq]
  rw [h1, sum_P_eq_sum_T m hm, loopR_eq]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, by omega⟩
  · intro d hd hnot
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hdK : K < d := by
      by_contra hc
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, by omega⟩, hdm⟩)
    have : (K + 1) * (K + 1) ≤ d * d := Nat.mul_le_mul hdK hdK
    unfold T
    rw [if_neg (by omega), if_neg (by omega)]

/-- Every index `a + i`, `i < c`, has `loopR (a + i) K < V`. -/
def okR (V a c K : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => and b (Nat.blt (loopR (Nat.add a i) K) V)) c

theorem okR_spec (V a K : ℕ) : ∀ c, okR V a c K = true → ∀ i, i < c → loopR (a + i) K < V
  | 0 => by intro _ i hi; omega
  | c + 1 => by
    intro h i hi
    have h' : (okR V a c K && Nat.blt (loopR (a + c) K) V) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact okR_spec V a K c h'.1 i hlt
    · simpa [Nat.blt_eq] using h'.2

theorem chunk_ok {V a c K : ℕ} (h : okR V a c K = true) (hK : a + c ≤ (K + 1) * (K + 1)) :
    ∀ m, a ≤ m → m < a + c → 0 < m → digitProductSum m < V := by
  intro m h1 h2 h0
  rw [dps_eq_loop m K h0 (by omega)]
  have := okR_spec V a K c h (m - a) (by omega)
  rwa [show a + (m - a) = m by omega] at this

theorem value_99998 : digitProductSum 99998 = 78735 := by
  rw [dps_eq_loop 99998 316 (by norm_num) (by norm_num)]
  decide +kernel

set_option maxHeartbeats 0 in
/-- `[0, 12500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part0 (m : ℕ) (h0 : 0 < m) (hlo : 0 ≤ m) (hhi : m < 12500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 0 + 50
  · exact chunk_ok (V := 78735) (a := 0) (c := 50) (K := 7) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 50 + 50
  · exact chunk_ok (V := 78735) (a := 50) (c := 50) (K := 9) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 100 + 50
  · exact chunk_ok (V := 78735) (a := 100) (c := 50) (K := 12) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 150 + 50
  · exact chunk_ok (V := 78735) (a := 150) (c := 50) (K := 14) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 200 + 50
  · exact chunk_ok (V := 78735) (a := 200) (c := 50) (K := 15) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 250 + 50
  · exact chunk_ok (V := 78735) (a := 250) (c := 50) (K := 17) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 300 + 50
  · exact chunk_ok (V := 78735) (a := 300) (c := 50) (K := 18) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 350 + 50
  · exact chunk_ok (V := 78735) (a := 350) (c := 50) (K := 19) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 400 + 50
  · exact chunk_ok (V := 78735) (a := 400) (c := 50) (K := 21) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 450 + 50
  · exact chunk_ok (V := 78735) (a := 450) (c := 50) (K := 22) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 500 + 50
  · exact chunk_ok (V := 78735) (a := 500) (c := 50) (K := 23) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 550 + 50
  · exact chunk_ok (V := 78735) (a := 550) (c := 50) (K := 24) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 600 + 50
  · exact chunk_ok (V := 78735) (a := 600) (c := 50) (K := 25) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 650 + 50
  · exact chunk_ok (V := 78735) (a := 650) (c := 50) (K := 26) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 700 + 50
  · exact chunk_ok (V := 78735) (a := 700) (c := 50) (K := 27) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 750 + 50
  · exact chunk_ok (V := 78735) (a := 750) (c := 50) (K := 28) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 800 + 50
  · exact chunk_ok (V := 78735) (a := 800) (c := 50) (K := 29) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 850 + 50
  · exact chunk_ok (V := 78735) (a := 850) (c := 50) (K := 29) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 900 + 50
  · exact chunk_ok (V := 78735) (a := 900) (c := 50) (K := 30) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 950 + 50
  · exact chunk_ok (V := 78735) (a := 950) (c := 50) (K := 31) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 1000 + 50
  · exact chunk_ok (V := 78735) (a := 1000) (c := 50) (K := 32) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 1050 + 50
  · exact chunk_ok (V := 78735) (a := 1050) (c := 50) (K := 33) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 1100 + 50
  · exact chunk_ok (V := 78735) (a := 1100) (c := 50) (K := 33) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 1150 + 50
  · exact chunk_ok (V := 78735) (a := 1150) (c := 50) (K := 34) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 1200 + 50
  · exact chunk_ok (V := 78735) (a := 1200) (c := 50) (K := 35) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 1250 + 50
  · exact chunk_ok (V := 78735) (a := 1250) (c := 50) (K := 36) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 1300 + 50
  · exact chunk_ok (V := 78735) (a := 1300) (c := 50) (K := 36) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 1350 + 50
  · exact chunk_ok (V := 78735) (a := 1350) (c := 50) (K := 37) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 1400 + 50
  · exact chunk_ok (V := 78735) (a := 1400) (c := 50) (K := 38) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 1450 + 50
  · exact chunk_ok (V := 78735) (a := 1450) (c := 50) (K := 38) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 1500 + 50
  · exact chunk_ok (V := 78735) (a := 1500) (c := 50) (K := 39) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 1550 + 50
  · exact chunk_ok (V := 78735) (a := 1550) (c := 50) (K := 39) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 1600 + 50
  · exact chunk_ok (V := 78735) (a := 1600) (c := 50) (K := 40) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 1650 + 50
  · exact chunk_ok (V := 78735) (a := 1650) (c := 50) (K := 41) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 1700 + 50
  · exact chunk_ok (V := 78735) (a := 1700) (c := 50) (K := 41) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 1750 + 50
  · exact chunk_ok (V := 78735) (a := 1750) (c := 50) (K := 42) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 1800 + 50
  · exact chunk_ok (V := 78735) (a := 1800) (c := 50) (K := 43) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 1850 + 50
  · exact chunk_ok (V := 78735) (a := 1850) (c := 50) (K := 43) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 1900 + 50
  · exact chunk_ok (V := 78735) (a := 1900) (c := 50) (K := 44) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 1950 + 50
  · exact chunk_ok (V := 78735) (a := 1950) (c := 50) (K := 44) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 2000 + 50
  · exact chunk_ok (V := 78735) (a := 2000) (c := 50) (K := 45) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 2050 + 50
  · exact chunk_ok (V := 78735) (a := 2050) (c := 50) (K := 45) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 2100 + 50
  · exact chunk_ok (V := 78735) (a := 2100) (c := 50) (K := 46) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 2150 + 50
  · exact chunk_ok (V := 78735) (a := 2150) (c := 50) (K := 46) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 2200 + 50
  · exact chunk_ok (V := 78735) (a := 2200) (c := 50) (K := 47) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 2250 + 50
  · exact chunk_ok (V := 78735) (a := 2250) (c := 50) (K := 47) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 2300 + 50
  · exact chunk_ok (V := 78735) (a := 2300) (c := 50) (K := 48) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 2350 + 50
  · exact chunk_ok (V := 78735) (a := 2350) (c := 50) (K := 48) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 2400 + 50
  · exact chunk_ok (V := 78735) (a := 2400) (c := 50) (K := 49) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 2450 + 50
  · exact chunk_ok (V := 78735) (a := 2450) (c := 50) (K := 49) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 2500 + 50
  · exact chunk_ok (V := 78735) (a := 2500) (c := 50) (K := 50) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 2550 + 50
  · exact chunk_ok (V := 78735) (a := 2550) (c := 50) (K := 50) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 2600 + 50
  · exact chunk_ok (V := 78735) (a := 2600) (c := 50) (K := 51) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 2650 + 50
  · exact chunk_ok (V := 78735) (a := 2650) (c := 50) (K := 51) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 2700 + 50
  · exact chunk_ok (V := 78735) (a := 2700) (c := 50) (K := 52) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 2750 + 50
  · exact chunk_ok (V := 78735) (a := 2750) (c := 50) (K := 52) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 2800 + 50
  · exact chunk_ok (V := 78735) (a := 2800) (c := 50) (K := 53) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 2850 + 50
  · exact chunk_ok (V := 78735) (a := 2850) (c := 50) (K := 53) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 2900 + 50
  · exact chunk_ok (V := 78735) (a := 2900) (c := 50) (K := 54) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 2950 + 50
  · exact chunk_ok (V := 78735) (a := 2950) (c := 50) (K := 54) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 3000 + 50
  · exact chunk_ok (V := 78735) (a := 3000) (c := 50) (K := 55) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 3050 + 50
  · exact chunk_ok (V := 78735) (a := 3050) (c := 50) (K := 55) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 3100 + 50
  · exact chunk_ok (V := 78735) (a := 3100) (c := 50) (K := 56) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 3150 + 50
  · exact chunk_ok (V := 78735) (a := 3150) (c := 50) (K := 56) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 3200 + 50
  · exact chunk_ok (V := 78735) (a := 3200) (c := 50) (K := 57) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 3250 + 50
  · exact chunk_ok (V := 78735) (a := 3250) (c := 50) (K := 57) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 3300 + 50
  · exact chunk_ok (V := 78735) (a := 3300) (c := 50) (K := 57) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 3350 + 50
  · exact chunk_ok (V := 78735) (a := 3350) (c := 50) (K := 58) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 3400 + 50
  · exact chunk_ok (V := 78735) (a := 3400) (c := 50) (K := 58) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 3450 + 50
  · exact chunk_ok (V := 78735) (a := 3450) (c := 50) (K := 59) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 3500 + 50
  · exact chunk_ok (V := 78735) (a := 3500) (c := 50) (K := 59) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 3550 + 50
  · exact chunk_ok (V := 78735) (a := 3550) (c := 50) (K := 59) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 3600 + 50
  · exact chunk_ok (V := 78735) (a := 3600) (c := 50) (K := 60) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 3650 + 50
  · exact chunk_ok (V := 78735) (a := 3650) (c := 50) (K := 60) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 3700 + 50
  · exact chunk_ok (V := 78735) (a := 3700) (c := 50) (K := 61) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 3750 + 50
  · exact chunk_ok (V := 78735) (a := 3750) (c := 50) (K := 61) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 3800 + 50
  · exact chunk_ok (V := 78735) (a := 3800) (c := 50) (K := 62) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 3850 + 50
  · exact chunk_ok (V := 78735) (a := 3850) (c := 50) (K := 62) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 3900 + 50
  · exact chunk_ok (V := 78735) (a := 3900) (c := 50) (K := 62) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 3950 + 50
  · exact chunk_ok (V := 78735) (a := 3950) (c := 50) (K := 63) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 4000 + 50
  · exact chunk_ok (V := 78735) (a := 4000) (c := 50) (K := 63) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 4050 + 50
  · exact chunk_ok (V := 78735) (a := 4050) (c := 50) (K := 64) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 4100 + 50
  · exact chunk_ok (V := 78735) (a := 4100) (c := 50) (K := 64) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 4150 + 50
  · exact chunk_ok (V := 78735) (a := 4150) (c := 50) (K := 64) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 4200 + 50
  · exact chunk_ok (V := 78735) (a := 4200) (c := 50) (K := 65) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 4250 + 50
  · exact chunk_ok (V := 78735) (a := 4250) (c := 50) (K := 65) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 4300 + 50
  · exact chunk_ok (V := 78735) (a := 4300) (c := 50) (K := 65) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 4350 + 50
  · exact chunk_ok (V := 78735) (a := 4350) (c := 50) (K := 66) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 4400 + 50
  · exact chunk_ok (V := 78735) (a := 4400) (c := 50) (K := 66) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 4450 + 50
  · exact chunk_ok (V := 78735) (a := 4450) (c := 50) (K := 67) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 4500 + 50
  · exact chunk_ok (V := 78735) (a := 4500) (c := 50) (K := 67) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 4550 + 50
  · exact chunk_ok (V := 78735) (a := 4550) (c := 50) (K := 67) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 4600 + 50
  · exact chunk_ok (V := 78735) (a := 4600) (c := 50) (K := 68) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 4650 + 50
  · exact chunk_ok (V := 78735) (a := 4650) (c := 50) (K := 68) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 4700 + 50
  · exact chunk_ok (V := 78735) (a := 4700) (c := 50) (K := 68) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 4750 + 50
  · exact chunk_ok (V := 78735) (a := 4750) (c := 50) (K := 69) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 4800 + 50
  · exact chunk_ok (V := 78735) (a := 4800) (c := 50) (K := 69) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 4850 + 50
  · exact chunk_ok (V := 78735) (a := 4850) (c := 50) (K := 69) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 4900 + 50
  · exact chunk_ok (V := 78735) (a := 4900) (c := 50) (K := 70) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 4950 + 50
  · exact chunk_ok (V := 78735) (a := 4950) (c := 50) (K := 70) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 5000 + 50
  · exact chunk_ok (V := 78735) (a := 5000) (c := 50) (K := 71) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 5050 + 50
  · exact chunk_ok (V := 78735) (a := 5050) (c := 50) (K := 71) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 5100 + 50
  · exact chunk_ok (V := 78735) (a := 5100) (c := 50) (K := 71) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 5150 + 50
  · exact chunk_ok (V := 78735) (a := 5150) (c := 50) (K := 72) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 5200 + 50
  · exact chunk_ok (V := 78735) (a := 5200) (c := 50) (K := 72) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 5250 + 50
  · exact chunk_ok (V := 78735) (a := 5250) (c := 50) (K := 72) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 5300 + 50
  · exact chunk_ok (V := 78735) (a := 5300) (c := 50) (K := 73) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 5350 + 50
  · exact chunk_ok (V := 78735) (a := 5350) (c := 50) (K := 73) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 5400 + 50
  · exact chunk_ok (V := 78735) (a := 5400) (c := 50) (K := 73) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 5450 + 50
  · exact chunk_ok (V := 78735) (a := 5450) (c := 50) (K := 74) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 5500 + 50
  · exact chunk_ok (V := 78735) (a := 5500) (c := 50) (K := 74) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 5550 + 50
  · exact chunk_ok (V := 78735) (a := 5550) (c := 50) (K := 74) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 5600 + 50
  · exact chunk_ok (V := 78735) (a := 5600) (c := 50) (K := 75) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 5650 + 50
  · exact chunk_ok (V := 78735) (a := 5650) (c := 50) (K := 75) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 5700 + 50
  · exact chunk_ok (V := 78735) (a := 5700) (c := 50) (K := 75) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 5750 + 50
  · exact chunk_ok (V := 78735) (a := 5750) (c := 50) (K := 76) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 5800 + 50
  · exact chunk_ok (V := 78735) (a := 5800) (c := 50) (K := 76) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 5850 + 50
  · exact chunk_ok (V := 78735) (a := 5850) (c := 50) (K := 76) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 5900 + 50
  · exact chunk_ok (V := 78735) (a := 5900) (c := 50) (K := 77) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 5950 + 50
  · exact chunk_ok (V := 78735) (a := 5950) (c := 50) (K := 77) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 6000 + 50
  · exact chunk_ok (V := 78735) (a := 6000) (c := 50) (K := 77) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 6050 + 50
  · exact chunk_ok (V := 78735) (a := 6050) (c := 50) (K := 78) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 6100 + 50
  · exact chunk_ok (V := 78735) (a := 6100) (c := 50) (K := 78) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 6150 + 50
  · exact chunk_ok (V := 78735) (a := 6150) (c := 50) (K := 78) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 6200 + 50
  · exact chunk_ok (V := 78735) (a := 6200) (c := 50) (K := 79) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 6250 + 50
  · exact chunk_ok (V := 78735) (a := 6250) (c := 50) (K := 79) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 6300 + 50
  · exact chunk_ok (V := 78735) (a := 6300) (c := 50) (K := 79) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 6350 + 50
  · exact chunk_ok (V := 78735) (a := 6350) (c := 50) (K := 79) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 6400 + 50
  · exact chunk_ok (V := 78735) (a := 6400) (c := 50) (K := 80) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 6450 + 50
  · exact chunk_ok (V := 78735) (a := 6450) (c := 50) (K := 80) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 6500 + 50
  · exact chunk_ok (V := 78735) (a := 6500) (c := 50) (K := 80) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 6550 + 50
  · exact chunk_ok (V := 78735) (a := 6550) (c := 50) (K := 81) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 6600 + 50
  · exact chunk_ok (V := 78735) (a := 6600) (c := 50) (K := 81) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 6650 + 50
  · exact chunk_ok (V := 78735) (a := 6650) (c := 50) (K := 81) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 6700 + 50
  · exact chunk_ok (V := 78735) (a := 6700) (c := 50) (K := 82) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 6750 + 50
  · exact chunk_ok (V := 78735) (a := 6750) (c := 50) (K := 82) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 6800 + 50
  · exact chunk_ok (V := 78735) (a := 6800) (c := 50) (K := 82) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 6850 + 50
  · exact chunk_ok (V := 78735) (a := 6850) (c := 50) (K := 83) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 6900 + 50
  · exact chunk_ok (V := 78735) (a := 6900) (c := 50) (K := 83) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 6950 + 50
  · exact chunk_ok (V := 78735) (a := 6950) (c := 50) (K := 83) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 7000 + 50
  · exact chunk_ok (V := 78735) (a := 7000) (c := 50) (K := 83) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 7050 + 50
  · exact chunk_ok (V := 78735) (a := 7050) (c := 50) (K := 84) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 7100 + 50
  · exact chunk_ok (V := 78735) (a := 7100) (c := 50) (K := 84) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 7150 + 50
  · exact chunk_ok (V := 78735) (a := 7150) (c := 50) (K := 84) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 7200 + 50
  · exact chunk_ok (V := 78735) (a := 7200) (c := 50) (K := 85) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 7250 + 50
  · exact chunk_ok (V := 78735) (a := 7250) (c := 50) (K := 85) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 7300 + 50
  · exact chunk_ok (V := 78735) (a := 7300) (c := 50) (K := 85) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 7350 + 50
  · exact chunk_ok (V := 78735) (a := 7350) (c := 50) (K := 86) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 7400 + 50
  · exact chunk_ok (V := 78735) (a := 7400) (c := 50) (K := 86) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 7450 + 50
  · exact chunk_ok (V := 78735) (a := 7450) (c := 50) (K := 86) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 7500 + 50
  · exact chunk_ok (V := 78735) (a := 7500) (c := 50) (K := 86) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 7550 + 50
  · exact chunk_ok (V := 78735) (a := 7550) (c := 50) (K := 87) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 7600 + 50
  · exact chunk_ok (V := 78735) (a := 7600) (c := 50) (K := 87) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 7650 + 50
  · exact chunk_ok (V := 78735) (a := 7650) (c := 50) (K := 87) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 7700 + 50
  · exact chunk_ok (V := 78735) (a := 7700) (c := 50) (K := 88) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 7750 + 50
  · exact chunk_ok (V := 78735) (a := 7750) (c := 50) (K := 88) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 7800 + 50
  · exact chunk_ok (V := 78735) (a := 7800) (c := 50) (K := 88) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 7850 + 50
  · exact chunk_ok (V := 78735) (a := 7850) (c := 50) (K := 88) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 7900 + 50
  · exact chunk_ok (V := 78735) (a := 7900) (c := 50) (K := 89) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 7950 + 50
  · exact chunk_ok (V := 78735) (a := 7950) (c := 50) (K := 89) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 8000 + 50
  · exact chunk_ok (V := 78735) (a := 8000) (c := 50) (K := 89) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 8050 + 50
  · exact chunk_ok (V := 78735) (a := 8050) (c := 50) (K := 89) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 8100 + 50
  · exact chunk_ok (V := 78735) (a := 8100) (c := 50) (K := 90) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 8150 + 50
  · exact chunk_ok (V := 78735) (a := 8150) (c := 50) (K := 90) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 8200 + 50
  · exact chunk_ok (V := 78735) (a := 8200) (c := 50) (K := 90) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 8250 + 50
  · exact chunk_ok (V := 78735) (a := 8250) (c := 50) (K := 91) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 8300 + 50
  · exact chunk_ok (V := 78735) (a := 8300) (c := 50) (K := 91) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 8350 + 50
  · exact chunk_ok (V := 78735) (a := 8350) (c := 50) (K := 91) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 8400 + 50
  · exact chunk_ok (V := 78735) (a := 8400) (c := 50) (K := 91) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 8450 + 50
  · exact chunk_ok (V := 78735) (a := 8450) (c := 50) (K := 92) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 8500 + 50
  · exact chunk_ok (V := 78735) (a := 8500) (c := 50) (K := 92) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 8550 + 50
  · exact chunk_ok (V := 78735) (a := 8550) (c := 50) (K := 92) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 8600 + 50
  · exact chunk_ok (V := 78735) (a := 8600) (c := 50) (K := 93) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 8650 + 50
  · exact chunk_ok (V := 78735) (a := 8650) (c := 50) (K := 93) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 8700 + 50
  · exact chunk_ok (V := 78735) (a := 8700) (c := 50) (K := 93) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 8750 + 50
  · exact chunk_ok (V := 78735) (a := 8750) (c := 50) (K := 93) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 8800 + 50
  · exact chunk_ok (V := 78735) (a := 8800) (c := 50) (K := 94) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 8850 + 50
  · exact chunk_ok (V := 78735) (a := 8850) (c := 50) (K := 94) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 8900 + 50
  · exact chunk_ok (V := 78735) (a := 8900) (c := 50) (K := 94) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 8950 + 50
  · exact chunk_ok (V := 78735) (a := 8950) (c := 50) (K := 94) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 9000 + 50
  · exact chunk_ok (V := 78735) (a := 9000) (c := 50) (K := 95) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 9050 + 50
  · exact chunk_ok (V := 78735) (a := 9050) (c := 50) (K := 95) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 9100 + 50
  · exact chunk_ok (V := 78735) (a := 9100) (c := 50) (K := 95) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 9150 + 50
  · exact chunk_ok (V := 78735) (a := 9150) (c := 50) (K := 95) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 9200 + 50
  · exact chunk_ok (V := 78735) (a := 9200) (c := 50) (K := 96) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 9250 + 50
  · exact chunk_ok (V := 78735) (a := 9250) (c := 50) (K := 96) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 9300 + 50
  · exact chunk_ok (V := 78735) (a := 9300) (c := 50) (K := 96) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 9350 + 50
  · exact chunk_ok (V := 78735) (a := 9350) (c := 50) (K := 96) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 9400 + 50
  · exact chunk_ok (V := 78735) (a := 9400) (c := 50) (K := 97) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 9450 + 50
  · exact chunk_ok (V := 78735) (a := 9450) (c := 50) (K := 97) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 9500 + 50
  · exact chunk_ok (V := 78735) (a := 9500) (c := 50) (K := 97) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 9550 + 50
  · exact chunk_ok (V := 78735) (a := 9550) (c := 50) (K := 97) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 9600 + 50
  · exact chunk_ok (V := 78735) (a := 9600) (c := 50) (K := 98) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 9650 + 50
  · exact chunk_ok (V := 78735) (a := 9650) (c := 50) (K := 98) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 9700 + 50
  · exact chunk_ok (V := 78735) (a := 9700) (c := 50) (K := 98) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 9750 + 50
  · exact chunk_ok (V := 78735) (a := 9750) (c := 50) (K := 98) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 9800 + 50
  · exact chunk_ok (V := 78735) (a := 9800) (c := 50) (K := 99) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 9850 + 50
  · exact chunk_ok (V := 78735) (a := 9850) (c := 50) (K := 99) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 9900 + 50
  · exact chunk_ok (V := 78735) (a := 9900) (c := 50) (K := 99) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 9950 + 50
  · exact chunk_ok (V := 78735) (a := 9950) (c := 50) (K := 99) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 10000 + 50
  · exact chunk_ok (V := 78735) (a := 10000) (c := 50) (K := 100) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 10050 + 50
  · exact chunk_ok (V := 78735) (a := 10050) (c := 50) (K := 100) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 10100 + 50
  · exact chunk_ok (V := 78735) (a := 10100) (c := 50) (K := 100) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 10150 + 50
  · exact chunk_ok (V := 78735) (a := 10150) (c := 50) (K := 100) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 10200 + 50
  · exact chunk_ok (V := 78735) (a := 10200) (c := 50) (K := 101) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 10250 + 50
  · exact chunk_ok (V := 78735) (a := 10250) (c := 50) (K := 101) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 10300 + 50
  · exact chunk_ok (V := 78735) (a := 10300) (c := 50) (K := 101) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 10350 + 50
  · exact chunk_ok (V := 78735) (a := 10350) (c := 50) (K := 101) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 10400 + 50
  · exact chunk_ok (V := 78735) (a := 10400) (c := 50) (K := 102) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 10450 + 50
  · exact chunk_ok (V := 78735) (a := 10450) (c := 50) (K := 102) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 10500 + 50
  · exact chunk_ok (V := 78735) (a := 10500) (c := 50) (K := 102) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 10550 + 50
  · exact chunk_ok (V := 78735) (a := 10550) (c := 50) (K := 102) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 10600 + 50
  · exact chunk_ok (V := 78735) (a := 10600) (c := 50) (K := 103) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 10650 + 50
  · exact chunk_ok (V := 78735) (a := 10650) (c := 50) (K := 103) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 10700 + 50
  · exact chunk_ok (V := 78735) (a := 10700) (c := 50) (K := 103) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 10750 + 50
  · exact chunk_ok (V := 78735) (a := 10750) (c := 50) (K := 103) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 10800 + 50
  · exact chunk_ok (V := 78735) (a := 10800) (c := 50) (K := 104) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 10850 + 50
  · exact chunk_ok (V := 78735) (a := 10850) (c := 50) (K := 104) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 10900 + 50
  · exact chunk_ok (V := 78735) (a := 10900) (c := 50) (K := 104) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 10950 + 50
  · exact chunk_ok (V := 78735) (a := 10950) (c := 50) (K := 104) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 11000 + 50
  · exact chunk_ok (V := 78735) (a := 11000) (c := 50) (K := 105) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 11050 + 50
  · exact chunk_ok (V := 78735) (a := 11050) (c := 50) (K := 105) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 11100 + 50
  · exact chunk_ok (V := 78735) (a := 11100) (c := 50) (K := 105) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 11150 + 50
  · exact chunk_ok (V := 78735) (a := 11150) (c := 50) (K := 105) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 11200 + 50
  · exact chunk_ok (V := 78735) (a := 11200) (c := 50) (K := 106) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 11250 + 50
  · exact chunk_ok (V := 78735) (a := 11250) (c := 50) (K := 106) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 11300 + 50
  · exact chunk_ok (V := 78735) (a := 11300) (c := 50) (K := 106) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 11350 + 50
  · exact chunk_ok (V := 78735) (a := 11350) (c := 50) (K := 106) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 11400 + 50
  · exact chunk_ok (V := 78735) (a := 11400) (c := 50) (K := 107) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 11450 + 50
  · exact chunk_ok (V := 78735) (a := 11450) (c := 50) (K := 107) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 11500 + 50
  · exact chunk_ok (V := 78735) (a := 11500) (c := 50) (K := 107) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 11550 + 50
  · exact chunk_ok (V := 78735) (a := 11550) (c := 50) (K := 107) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 11600 + 50
  · exact chunk_ok (V := 78735) (a := 11600) (c := 50) (K := 107) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 11650 + 50
  · exact chunk_ok (V := 78735) (a := 11650) (c := 50) (K := 108) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 11700 + 50
  · exact chunk_ok (V := 78735) (a := 11700) (c := 50) (K := 108) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 11750 + 50
  · exact chunk_ok (V := 78735) (a := 11750) (c := 50) (K := 108) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 11800 + 50
  · exact chunk_ok (V := 78735) (a := 11800) (c := 50) (K := 108) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 11850 + 50
  · exact chunk_ok (V := 78735) (a := 11850) (c := 50) (K := 109) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 11900 + 50
  · exact chunk_ok (V := 78735) (a := 11900) (c := 50) (K := 109) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 11950 + 50
  · exact chunk_ok (V := 78735) (a := 11950) (c := 50) (K := 109) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 12000 + 50
  · exact chunk_ok (V := 78735) (a := 12000) (c := 50) (K := 109) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 12050 + 50
  · exact chunk_ok (V := 78735) (a := 12050) (c := 50) (K := 109) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 12100 + 50
  · exact chunk_ok (V := 78735) (a := 12100) (c := 50) (K := 110) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 12150 + 50
  · exact chunk_ok (V := 78735) (a := 12150) (c := 50) (K := 110) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 12200 + 50
  · exact chunk_ok (V := 78735) (a := 12200) (c := 50) (K := 110) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 12250 + 50
  · exact chunk_ok (V := 78735) (a := 12250) (c := 50) (K := 110) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 12300 + 50
  · exact chunk_ok (V := 78735) (a := 12300) (c := 50) (K := 111) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 12350 + 50
  · exact chunk_ok (V := 78735) (a := 12350) (c := 50) (K := 111) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 12400 + 50
  · exact chunk_ok (V := 78735) (a := 12400) (c := 50) (K := 111) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 12450) (c := 50) (K := 111) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[12500, 25000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part1 (m : ℕ) (h0 : 0 < m) (hlo : 12500 ≤ m) (hhi : m < 25000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 12500 + 50
  · exact chunk_ok (V := 78735) (a := 12500) (c := 50) (K := 112) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 12550 + 50
  · exact chunk_ok (V := 78735) (a := 12550) (c := 50) (K := 112) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 12600 + 50
  · exact chunk_ok (V := 78735) (a := 12600) (c := 50) (K := 112) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 12650 + 50
  · exact chunk_ok (V := 78735) (a := 12650) (c := 50) (K := 112) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 12700 + 50
  · exact chunk_ok (V := 78735) (a := 12700) (c := 50) (K := 112) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 12750 + 50
  · exact chunk_ok (V := 78735) (a := 12750) (c := 50) (K := 113) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 12800 + 50
  · exact chunk_ok (V := 78735) (a := 12800) (c := 50) (K := 113) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 12850 + 50
  · exact chunk_ok (V := 78735) (a := 12850) (c := 50) (K := 113) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 12900 + 50
  · exact chunk_ok (V := 78735) (a := 12900) (c := 50) (K := 113) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 12950 + 50
  · exact chunk_ok (V := 78735) (a := 12950) (c := 50) (K := 114) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 13000 + 50
  · exact chunk_ok (V := 78735) (a := 13000) (c := 50) (K := 114) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 13050 + 50
  · exact chunk_ok (V := 78735) (a := 13050) (c := 50) (K := 114) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 13100 + 50
  · exact chunk_ok (V := 78735) (a := 13100) (c := 50) (K := 114) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 13150 + 50
  · exact chunk_ok (V := 78735) (a := 13150) (c := 50) (K := 114) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 13200 + 50
  · exact chunk_ok (V := 78735) (a := 13200) (c := 50) (K := 115) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 13250 + 50
  · exact chunk_ok (V := 78735) (a := 13250) (c := 50) (K := 115) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 13300 + 50
  · exact chunk_ok (V := 78735) (a := 13300) (c := 50) (K := 115) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 13350 + 50
  · exact chunk_ok (V := 78735) (a := 13350) (c := 50) (K := 115) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 13400 + 50
  · exact chunk_ok (V := 78735) (a := 13400) (c := 50) (K := 115) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 13450 + 50
  · exact chunk_ok (V := 78735) (a := 13450) (c := 50) (K := 116) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 13500 + 50
  · exact chunk_ok (V := 78735) (a := 13500) (c := 50) (K := 116) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 13550 + 50
  · exact chunk_ok (V := 78735) (a := 13550) (c := 50) (K := 116) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 13600 + 50
  · exact chunk_ok (V := 78735) (a := 13600) (c := 50) (K := 116) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 13650 + 50
  · exact chunk_ok (V := 78735) (a := 13650) (c := 50) (K := 117) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 13700 + 50
  · exact chunk_ok (V := 78735) (a := 13700) (c := 50) (K := 117) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 13750 + 50
  · exact chunk_ok (V := 78735) (a := 13750) (c := 50) (K := 117) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 13800 + 50
  · exact chunk_ok (V := 78735) (a := 13800) (c := 50) (K := 117) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 13850 + 50
  · exact chunk_ok (V := 78735) (a := 13850) (c := 50) (K := 117) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 13900 + 50
  · exact chunk_ok (V := 78735) (a := 13900) (c := 50) (K := 118) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 13950 + 50
  · exact chunk_ok (V := 78735) (a := 13950) (c := 50) (K := 118) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 14000 + 50
  · exact chunk_ok (V := 78735) (a := 14000) (c := 50) (K := 118) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 14050 + 50
  · exact chunk_ok (V := 78735) (a := 14050) (c := 50) (K := 118) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 14100 + 50
  · exact chunk_ok (V := 78735) (a := 14100) (c := 50) (K := 118) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 14150 + 50
  · exact chunk_ok (V := 78735) (a := 14150) (c := 50) (K := 119) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 14200 + 50
  · exact chunk_ok (V := 78735) (a := 14200) (c := 50) (K := 119) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 14250 + 50
  · exact chunk_ok (V := 78735) (a := 14250) (c := 50) (K := 119) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 14300 + 50
  · exact chunk_ok (V := 78735) (a := 14300) (c := 50) (K := 119) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 14350 + 50
  · exact chunk_ok (V := 78735) (a := 14350) (c := 50) (K := 119) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 14400 + 50
  · exact chunk_ok (V := 78735) (a := 14400) (c := 50) (K := 120) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 14450 + 50
  · exact chunk_ok (V := 78735) (a := 14450) (c := 50) (K := 120) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 14500 + 50
  · exact chunk_ok (V := 78735) (a := 14500) (c := 50) (K := 120) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 14550 + 50
  · exact chunk_ok (V := 78735) (a := 14550) (c := 50) (K := 120) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 14600 + 50
  · exact chunk_ok (V := 78735) (a := 14600) (c := 50) (K := 121) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 14650 + 50
  · exact chunk_ok (V := 78735) (a := 14650) (c := 50) (K := 121) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 14700 + 50
  · exact chunk_ok (V := 78735) (a := 14700) (c := 50) (K := 121) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 14750 + 50
  · exact chunk_ok (V := 78735) (a := 14750) (c := 50) (K := 121) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 14800 + 50
  · exact chunk_ok (V := 78735) (a := 14800) (c := 50) (K := 121) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 14850 + 50
  · exact chunk_ok (V := 78735) (a := 14850) (c := 50) (K := 122) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 14900 + 50
  · exact chunk_ok (V := 78735) (a := 14900) (c := 50) (K := 122) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 14950 + 50
  · exact chunk_ok (V := 78735) (a := 14950) (c := 50) (K := 122) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 15000 + 50
  · exact chunk_ok (V := 78735) (a := 15000) (c := 50) (K := 122) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 15050 + 50
  · exact chunk_ok (V := 78735) (a := 15050) (c := 50) (K := 122) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 15100 + 50
  · exact chunk_ok (V := 78735) (a := 15100) (c := 50) (K := 123) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 15150 + 50
  · exact chunk_ok (V := 78735) (a := 15150) (c := 50) (K := 123) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 15200 + 50
  · exact chunk_ok (V := 78735) (a := 15200) (c := 50) (K := 123) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 15250 + 50
  · exact chunk_ok (V := 78735) (a := 15250) (c := 50) (K := 123) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 15300 + 50
  · exact chunk_ok (V := 78735) (a := 15300) (c := 50) (K := 123) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 15350 + 50
  · exact chunk_ok (V := 78735) (a := 15350) (c := 50) (K := 124) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 15400 + 50
  · exact chunk_ok (V := 78735) (a := 15400) (c := 50) (K := 124) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 15450 + 50
  · exact chunk_ok (V := 78735) (a := 15450) (c := 50) (K := 124) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 15500 + 50
  · exact chunk_ok (V := 78735) (a := 15500) (c := 50) (K := 124) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 15550 + 50
  · exact chunk_ok (V := 78735) (a := 15550) (c := 50) (K := 124) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 15600 + 50
  · exact chunk_ok (V := 78735) (a := 15600) (c := 50) (K := 125) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 15650 + 50
  · exact chunk_ok (V := 78735) (a := 15650) (c := 50) (K := 125) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 15700 + 50
  · exact chunk_ok (V := 78735) (a := 15700) (c := 50) (K := 125) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 15750 + 50
  · exact chunk_ok (V := 78735) (a := 15750) (c := 50) (K := 125) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 15800 + 50
  · exact chunk_ok (V := 78735) (a := 15800) (c := 50) (K := 125) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 15850 + 50
  · exact chunk_ok (V := 78735) (a := 15850) (c := 50) (K := 126) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 15900 + 50
  · exact chunk_ok (V := 78735) (a := 15900) (c := 50) (K := 126) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 15950 + 50
  · exact chunk_ok (V := 78735) (a := 15950) (c := 50) (K := 126) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 16000 + 50
  · exact chunk_ok (V := 78735) (a := 16000) (c := 50) (K := 126) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 16050 + 50
  · exact chunk_ok (V := 78735) (a := 16050) (c := 50) (K := 126) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 16100 + 50
  · exact chunk_ok (V := 78735) (a := 16100) (c := 50) (K := 127) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 16150 + 50
  · exact chunk_ok (V := 78735) (a := 16150) (c := 50) (K := 127) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 16200 + 50
  · exact chunk_ok (V := 78735) (a := 16200) (c := 50) (K := 127) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 16250 + 50
  · exact chunk_ok (V := 78735) (a := 16250) (c := 50) (K := 127) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 16300 + 50
  · exact chunk_ok (V := 78735) (a := 16300) (c := 50) (K := 127) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 16350 + 50
  · exact chunk_ok (V := 78735) (a := 16350) (c := 50) (K := 128) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 16400 + 50
  · exact chunk_ok (V := 78735) (a := 16400) (c := 50) (K := 128) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 16450 + 50
  · exact chunk_ok (V := 78735) (a := 16450) (c := 50) (K := 128) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 16500 + 50
  · exact chunk_ok (V := 78735) (a := 16500) (c := 50) (K := 128) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 16550 + 50
  · exact chunk_ok (V := 78735) (a := 16550) (c := 50) (K := 128) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 16600 + 50
  · exact chunk_ok (V := 78735) (a := 16600) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 16650 + 50
  · exact chunk_ok (V := 78735) (a := 16650) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 16700 + 50
  · exact chunk_ok (V := 78735) (a := 16700) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 16750 + 50
  · exact chunk_ok (V := 78735) (a := 16750) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 16800 + 50
  · exact chunk_ok (V := 78735) (a := 16800) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 16850 + 50
  · exact chunk_ok (V := 78735) (a := 16850) (c := 50) (K := 129) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 16900 + 50
  · exact chunk_ok (V := 78735) (a := 16900) (c := 50) (K := 130) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 16950 + 50
  · exact chunk_ok (V := 78735) (a := 16950) (c := 50) (K := 130) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 17000 + 50
  · exact chunk_ok (V := 78735) (a := 17000) (c := 50) (K := 130) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 17050 + 50
  · exact chunk_ok (V := 78735) (a := 17050) (c := 50) (K := 130) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 17100 + 50
  · exact chunk_ok (V := 78735) (a := 17100) (c := 50) (K := 130) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 17150 + 50
  · exact chunk_ok (V := 78735) (a := 17150) (c := 50) (K := 131) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 17200 + 50
  · exact chunk_ok (V := 78735) (a := 17200) (c := 50) (K := 131) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 17250 + 50
  · exact chunk_ok (V := 78735) (a := 17250) (c := 50) (K := 131) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 17300 + 50
  · exact chunk_ok (V := 78735) (a := 17300) (c := 50) (K := 131) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 17350 + 50
  · exact chunk_ok (V := 78735) (a := 17350) (c := 50) (K := 131) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 17400 + 50
  · exact chunk_ok (V := 78735) (a := 17400) (c := 50) (K := 132) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 17450 + 50
  · exact chunk_ok (V := 78735) (a := 17450) (c := 50) (K := 132) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 17500 + 50
  · exact chunk_ok (V := 78735) (a := 17500) (c := 50) (K := 132) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 17550 + 50
  · exact chunk_ok (V := 78735) (a := 17550) (c := 50) (K := 132) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 17600 + 50
  · exact chunk_ok (V := 78735) (a := 17600) (c := 50) (K := 132) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 17650 + 50
  · exact chunk_ok (V := 78735) (a := 17650) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 17700 + 50
  · exact chunk_ok (V := 78735) (a := 17700) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 17750 + 50
  · exact chunk_ok (V := 78735) (a := 17750) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 17800 + 50
  · exact chunk_ok (V := 78735) (a := 17800) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 17850 + 50
  · exact chunk_ok (V := 78735) (a := 17850) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 17900 + 50
  · exact chunk_ok (V := 78735) (a := 17900) (c := 50) (K := 133) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 17950 + 50
  · exact chunk_ok (V := 78735) (a := 17950) (c := 50) (K := 134) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 18000 + 50
  · exact chunk_ok (V := 78735) (a := 18000) (c := 50) (K := 134) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 18050 + 50
  · exact chunk_ok (V := 78735) (a := 18050) (c := 50) (K := 134) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 18100 + 50
  · exact chunk_ok (V := 78735) (a := 18100) (c := 50) (K := 134) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 18150 + 50
  · exact chunk_ok (V := 78735) (a := 18150) (c := 50) (K := 134) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 18200 + 50
  · exact chunk_ok (V := 78735) (a := 18200) (c := 50) (K := 135) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 18250 + 50
  · exact chunk_ok (V := 78735) (a := 18250) (c := 50) (K := 135) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 18300 + 50
  · exact chunk_ok (V := 78735) (a := 18300) (c := 50) (K := 135) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 18350 + 50
  · exact chunk_ok (V := 78735) (a := 18350) (c := 50) (K := 135) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 18400 + 50
  · exact chunk_ok (V := 78735) (a := 18400) (c := 50) (K := 135) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 18450 + 50
  · exact chunk_ok (V := 78735) (a := 18450) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 18500 + 50
  · exact chunk_ok (V := 78735) (a := 18500) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 18550 + 50
  · exact chunk_ok (V := 78735) (a := 18550) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 18600 + 50
  · exact chunk_ok (V := 78735) (a := 18600) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 18650 + 50
  · exact chunk_ok (V := 78735) (a := 18650) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 18700 + 50
  · exact chunk_ok (V := 78735) (a := 18700) (c := 50) (K := 136) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 18750 + 50
  · exact chunk_ok (V := 78735) (a := 18750) (c := 50) (K := 137) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 18800 + 50
  · exact chunk_ok (V := 78735) (a := 18800) (c := 50) (K := 137) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 18850 + 50
  · exact chunk_ok (V := 78735) (a := 18850) (c := 50) (K := 137) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 18900 + 50
  · exact chunk_ok (V := 78735) (a := 18900) (c := 50) (K := 137) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 18950 + 50
  · exact chunk_ok (V := 78735) (a := 18950) (c := 50) (K := 137) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 19000 + 50
  · exact chunk_ok (V := 78735) (a := 19000) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 19050 + 50
  · exact chunk_ok (V := 78735) (a := 19050) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 19100 + 50
  · exact chunk_ok (V := 78735) (a := 19100) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 19150 + 50
  · exact chunk_ok (V := 78735) (a := 19150) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 19200 + 50
  · exact chunk_ok (V := 78735) (a := 19200) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 19250 + 50
  · exact chunk_ok (V := 78735) (a := 19250) (c := 50) (K := 138) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 19300 + 50
  · exact chunk_ok (V := 78735) (a := 19300) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 19350 + 50
  · exact chunk_ok (V := 78735) (a := 19350) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 19400 + 50
  · exact chunk_ok (V := 78735) (a := 19400) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 19450 + 50
  · exact chunk_ok (V := 78735) (a := 19450) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 19500 + 50
  · exact chunk_ok (V := 78735) (a := 19500) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 19550 + 50
  · exact chunk_ok (V := 78735) (a := 19550) (c := 50) (K := 139) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 19600 + 50
  · exact chunk_ok (V := 78735) (a := 19600) (c := 50) (K := 140) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 19650 + 50
  · exact chunk_ok (V := 78735) (a := 19650) (c := 50) (K := 140) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 19700 + 50
  · exact chunk_ok (V := 78735) (a := 19700) (c := 50) (K := 140) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 19750 + 50
  · exact chunk_ok (V := 78735) (a := 19750) (c := 50) (K := 140) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 19800 + 50
  · exact chunk_ok (V := 78735) (a := 19800) (c := 50) (K := 140) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 19850 + 50
  · exact chunk_ok (V := 78735) (a := 19850) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 19900 + 50
  · exact chunk_ok (V := 78735) (a := 19900) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 19950 + 50
  · exact chunk_ok (V := 78735) (a := 19950) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 20000 + 50
  · exact chunk_ok (V := 78735) (a := 20000) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 20050 + 50
  · exact chunk_ok (V := 78735) (a := 20050) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 20100 + 50
  · exact chunk_ok (V := 78735) (a := 20100) (c := 50) (K := 141) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 20150 + 50
  · exact chunk_ok (V := 78735) (a := 20150) (c := 50) (K := 142) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 20200 + 50
  · exact chunk_ok (V := 78735) (a := 20200) (c := 50) (K := 142) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 20250 + 50
  · exact chunk_ok (V := 78735) (a := 20250) (c := 50) (K := 142) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 20300 + 50
  · exact chunk_ok (V := 78735) (a := 20300) (c := 50) (K := 142) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 20350 + 50
  · exact chunk_ok (V := 78735) (a := 20350) (c := 50) (K := 142) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 20400 + 50
  · exact chunk_ok (V := 78735) (a := 20400) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 20450 + 50
  · exact chunk_ok (V := 78735) (a := 20450) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 20500 + 50
  · exact chunk_ok (V := 78735) (a := 20500) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 20550 + 50
  · exact chunk_ok (V := 78735) (a := 20550) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 20600 + 50
  · exact chunk_ok (V := 78735) (a := 20600) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 20650 + 50
  · exact chunk_ok (V := 78735) (a := 20650) (c := 50) (K := 143) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 20700 + 50
  · exact chunk_ok (V := 78735) (a := 20700) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 20750 + 50
  · exact chunk_ok (V := 78735) (a := 20750) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 20800 + 50
  · exact chunk_ok (V := 78735) (a := 20800) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 20850 + 50
  · exact chunk_ok (V := 78735) (a := 20850) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 20900 + 50
  · exact chunk_ok (V := 78735) (a := 20900) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 20950 + 50
  · exact chunk_ok (V := 78735) (a := 20950) (c := 50) (K := 144) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 21000 + 50
  · exact chunk_ok (V := 78735) (a := 21000) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 21050 + 50
  · exact chunk_ok (V := 78735) (a := 21050) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 21100 + 50
  · exact chunk_ok (V := 78735) (a := 21100) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 21150 + 50
  · exact chunk_ok (V := 78735) (a := 21150) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 21200 + 50
  · exact chunk_ok (V := 78735) (a := 21200) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 21250 + 50
  · exact chunk_ok (V := 78735) (a := 21250) (c := 50) (K := 145) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 21300 + 50
  · exact chunk_ok (V := 78735) (a := 21300) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 21350 + 50
  · exact chunk_ok (V := 78735) (a := 21350) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 21400 + 50
  · exact chunk_ok (V := 78735) (a := 21400) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 21450 + 50
  · exact chunk_ok (V := 78735) (a := 21450) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 21500 + 50
  · exact chunk_ok (V := 78735) (a := 21500) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 21550 + 50
  · exact chunk_ok (V := 78735) (a := 21550) (c := 50) (K := 146) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 21600 + 50
  · exact chunk_ok (V := 78735) (a := 21600) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 21650 + 50
  · exact chunk_ok (V := 78735) (a := 21650) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 21700 + 50
  · exact chunk_ok (V := 78735) (a := 21700) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 21750 + 50
  · exact chunk_ok (V := 78735) (a := 21750) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 21800 + 50
  · exact chunk_ok (V := 78735) (a := 21800) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 21850 + 50
  · exact chunk_ok (V := 78735) (a := 21850) (c := 50) (K := 147) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 21900 + 50
  · exact chunk_ok (V := 78735) (a := 21900) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 21950 + 50
  · exact chunk_ok (V := 78735) (a := 21950) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 22000 + 50
  · exact chunk_ok (V := 78735) (a := 22000) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 22050 + 50
  · exact chunk_ok (V := 78735) (a := 22050) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 22100 + 50
  · exact chunk_ok (V := 78735) (a := 22100) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 22150 + 50
  · exact chunk_ok (V := 78735) (a := 22150) (c := 50) (K := 148) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 22200 + 50
  · exact chunk_ok (V := 78735) (a := 22200) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 22250 + 50
  · exact chunk_ok (V := 78735) (a := 22250) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 22300 + 50
  · exact chunk_ok (V := 78735) (a := 22300) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 22350 + 50
  · exact chunk_ok (V := 78735) (a := 22350) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 22400 + 50
  · exact chunk_ok (V := 78735) (a := 22400) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 22450 + 50
  · exact chunk_ok (V := 78735) (a := 22450) (c := 50) (K := 149) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 22500 + 50
  · exact chunk_ok (V := 78735) (a := 22500) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 22550 + 50
  · exact chunk_ok (V := 78735) (a := 22550) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 22600 + 50
  · exact chunk_ok (V := 78735) (a := 22600) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 22650 + 50
  · exact chunk_ok (V := 78735) (a := 22650) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 22700 + 50
  · exact chunk_ok (V := 78735) (a := 22700) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 22750 + 50
  · exact chunk_ok (V := 78735) (a := 22750) (c := 50) (K := 150) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 22800 + 50
  · exact chunk_ok (V := 78735) (a := 22800) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 22850 + 50
  · exact chunk_ok (V := 78735) (a := 22850) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 22900 + 50
  · exact chunk_ok (V := 78735) (a := 22900) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 22950 + 50
  · exact chunk_ok (V := 78735) (a := 22950) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 23000 + 50
  · exact chunk_ok (V := 78735) (a := 23000) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 23050 + 50
  · exact chunk_ok (V := 78735) (a := 23050) (c := 50) (K := 151) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 23100 + 50
  · exact chunk_ok (V := 78735) (a := 23100) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 23150 + 50
  · exact chunk_ok (V := 78735) (a := 23150) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 23200 + 50
  · exact chunk_ok (V := 78735) (a := 23200) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 23250 + 50
  · exact chunk_ok (V := 78735) (a := 23250) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 23300 + 50
  · exact chunk_ok (V := 78735) (a := 23300) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 23350 + 50
  · exact chunk_ok (V := 78735) (a := 23350) (c := 50) (K := 152) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 23400 + 50
  · exact chunk_ok (V := 78735) (a := 23400) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 23450 + 50
  · exact chunk_ok (V := 78735) (a := 23450) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 23500 + 50
  · exact chunk_ok (V := 78735) (a := 23500) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 23550 + 50
  · exact chunk_ok (V := 78735) (a := 23550) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 23600 + 50
  · exact chunk_ok (V := 78735) (a := 23600) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 23650 + 50
  · exact chunk_ok (V := 78735) (a := 23650) (c := 50) (K := 153) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 23700 + 50
  · exact chunk_ok (V := 78735) (a := 23700) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 23750 + 50
  · exact chunk_ok (V := 78735) (a := 23750) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 23800 + 50
  · exact chunk_ok (V := 78735) (a := 23800) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 23850 + 50
  · exact chunk_ok (V := 78735) (a := 23850) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 23900 + 50
  · exact chunk_ok (V := 78735) (a := 23900) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 23950 + 50
  · exact chunk_ok (V := 78735) (a := 23950) (c := 50) (K := 154) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 24000 + 50
  · exact chunk_ok (V := 78735) (a := 24000) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 24050 + 50
  · exact chunk_ok (V := 78735) (a := 24050) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 24100 + 50
  · exact chunk_ok (V := 78735) (a := 24100) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 24150 + 50
  · exact chunk_ok (V := 78735) (a := 24150) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 24200 + 50
  · exact chunk_ok (V := 78735) (a := 24200) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 24250 + 50
  · exact chunk_ok (V := 78735) (a := 24250) (c := 50) (K := 155) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 24300 + 50
  · exact chunk_ok (V := 78735) (a := 24300) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 24350 + 50
  · exact chunk_ok (V := 78735) (a := 24350) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 24400 + 50
  · exact chunk_ok (V := 78735) (a := 24400) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 24450 + 50
  · exact chunk_ok (V := 78735) (a := 24450) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 24500 + 50
  · exact chunk_ok (V := 78735) (a := 24500) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 24550 + 50
  · exact chunk_ok (V := 78735) (a := 24550) (c := 50) (K := 156) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 24600 + 50
  · exact chunk_ok (V := 78735) (a := 24600) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 24650 + 50
  · exact chunk_ok (V := 78735) (a := 24650) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 24700 + 50
  · exact chunk_ok (V := 78735) (a := 24700) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 24750 + 50
  · exact chunk_ok (V := 78735) (a := 24750) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 24800 + 50
  · exact chunk_ok (V := 78735) (a := 24800) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 24850 + 50
  · exact chunk_ok (V := 78735) (a := 24850) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 24900 + 50
  · exact chunk_ok (V := 78735) (a := 24900) (c := 50) (K := 157) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 24950) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[25000, 37500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part2 (m : ℕ) (h0 : 0 < m) (hlo : 25000 ≤ m) (hhi : m < 37500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 25000 + 50
  · exact chunk_ok (V := 78735) (a := 25000) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 25050 + 50
  · exact chunk_ok (V := 78735) (a := 25050) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 25100 + 50
  · exact chunk_ok (V := 78735) (a := 25100) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 25150 + 50
  · exact chunk_ok (V := 78735) (a := 25150) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 25200 + 50
  · exact chunk_ok (V := 78735) (a := 25200) (c := 50) (K := 158) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 25250 + 50
  · exact chunk_ok (V := 78735) (a := 25250) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 25300 + 50
  · exact chunk_ok (V := 78735) (a := 25300) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 25350 + 50
  · exact chunk_ok (V := 78735) (a := 25350) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 25400 + 50
  · exact chunk_ok (V := 78735) (a := 25400) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 25450 + 50
  · exact chunk_ok (V := 78735) (a := 25450) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 25500 + 50
  · exact chunk_ok (V := 78735) (a := 25500) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 25550 + 50
  · exact chunk_ok (V := 78735) (a := 25550) (c := 50) (K := 159) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 25600 + 50
  · exact chunk_ok (V := 78735) (a := 25600) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 25650 + 50
  · exact chunk_ok (V := 78735) (a := 25650) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 25700 + 50
  · exact chunk_ok (V := 78735) (a := 25700) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 25750 + 50
  · exact chunk_ok (V := 78735) (a := 25750) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 25800 + 50
  · exact chunk_ok (V := 78735) (a := 25800) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 25850 + 50
  · exact chunk_ok (V := 78735) (a := 25850) (c := 50) (K := 160) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 25900 + 50
  · exact chunk_ok (V := 78735) (a := 25900) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 25950 + 50
  · exact chunk_ok (V := 78735) (a := 25950) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 26000 + 50
  · exact chunk_ok (V := 78735) (a := 26000) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 26050 + 50
  · exact chunk_ok (V := 78735) (a := 26050) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 26100 + 50
  · exact chunk_ok (V := 78735) (a := 26100) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 26150 + 50
  · exact chunk_ok (V := 78735) (a := 26150) (c := 50) (K := 161) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 26200 + 50
  · exact chunk_ok (V := 78735) (a := 26200) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 26250 + 50
  · exact chunk_ok (V := 78735) (a := 26250) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 26300 + 50
  · exact chunk_ok (V := 78735) (a := 26300) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 26350 + 50
  · exact chunk_ok (V := 78735) (a := 26350) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 26400 + 50
  · exact chunk_ok (V := 78735) (a := 26400) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 26450 + 50
  · exact chunk_ok (V := 78735) (a := 26450) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 26500 + 50
  · exact chunk_ok (V := 78735) (a := 26500) (c := 50) (K := 162) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 26550 + 50
  · exact chunk_ok (V := 78735) (a := 26550) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 26600 + 50
  · exact chunk_ok (V := 78735) (a := 26600) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 26650 + 50
  · exact chunk_ok (V := 78735) (a := 26650) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 26700 + 50
  · exact chunk_ok (V := 78735) (a := 26700) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 26750 + 50
  · exact chunk_ok (V := 78735) (a := 26750) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 26800 + 50
  · exact chunk_ok (V := 78735) (a := 26800) (c := 50) (K := 163) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 26850 + 50
  · exact chunk_ok (V := 78735) (a := 26850) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 26900 + 50
  · exact chunk_ok (V := 78735) (a := 26900) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 26950 + 50
  · exact chunk_ok (V := 78735) (a := 26950) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 27000 + 50
  · exact chunk_ok (V := 78735) (a := 27000) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 27050 + 50
  · exact chunk_ok (V := 78735) (a := 27050) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 27100 + 50
  · exact chunk_ok (V := 78735) (a := 27100) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 27150 + 50
  · exact chunk_ok (V := 78735) (a := 27150) (c := 50) (K := 164) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 27200 + 50
  · exact chunk_ok (V := 78735) (a := 27200) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 27250 + 50
  · exact chunk_ok (V := 78735) (a := 27250) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 27300 + 50
  · exact chunk_ok (V := 78735) (a := 27300) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 27350 + 50
  · exact chunk_ok (V := 78735) (a := 27350) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 27400 + 50
  · exact chunk_ok (V := 78735) (a := 27400) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 27450 + 50
  · exact chunk_ok (V := 78735) (a := 27450) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 27500 + 50
  · exact chunk_ok (V := 78735) (a := 27500) (c := 50) (K := 165) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 27550 + 50
  · exact chunk_ok (V := 78735) (a := 27550) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 27600 + 50
  · exact chunk_ok (V := 78735) (a := 27600) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 27650 + 50
  · exact chunk_ok (V := 78735) (a := 27650) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 27700 + 50
  · exact chunk_ok (V := 78735) (a := 27700) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 27750 + 50
  · exact chunk_ok (V := 78735) (a := 27750) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 27800 + 50
  · exact chunk_ok (V := 78735) (a := 27800) (c := 50) (K := 166) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 27850 + 50
  · exact chunk_ok (V := 78735) (a := 27850) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 27900 + 50
  · exact chunk_ok (V := 78735) (a := 27900) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 27950 + 50
  · exact chunk_ok (V := 78735) (a := 27950) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 28000 + 50
  · exact chunk_ok (V := 78735) (a := 28000) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 28050 + 50
  · exact chunk_ok (V := 78735) (a := 28050) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 28100 + 50
  · exact chunk_ok (V := 78735) (a := 28100) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 28150 + 50
  · exact chunk_ok (V := 78735) (a := 28150) (c := 50) (K := 167) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 28200 + 50
  · exact chunk_ok (V := 78735) (a := 28200) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 28250 + 50
  · exact chunk_ok (V := 78735) (a := 28250) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 28300 + 50
  · exact chunk_ok (V := 78735) (a := 28300) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 28350 + 50
  · exact chunk_ok (V := 78735) (a := 28350) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 28400 + 50
  · exact chunk_ok (V := 78735) (a := 28400) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 28450 + 50
  · exact chunk_ok (V := 78735) (a := 28450) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 28500 + 50
  · exact chunk_ok (V := 78735) (a := 28500) (c := 50) (K := 168) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 28550 + 50
  · exact chunk_ok (V := 78735) (a := 28550) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 28600 + 50
  · exact chunk_ok (V := 78735) (a := 28600) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 28650 + 50
  · exact chunk_ok (V := 78735) (a := 28650) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 28700 + 50
  · exact chunk_ok (V := 78735) (a := 28700) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 28750 + 50
  · exact chunk_ok (V := 78735) (a := 28750) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 28800 + 50
  · exact chunk_ok (V := 78735) (a := 28800) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 28850 + 50
  · exact chunk_ok (V := 78735) (a := 28850) (c := 50) (K := 169) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 28900 + 50
  · exact chunk_ok (V := 78735) (a := 28900) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 28950 + 50
  · exact chunk_ok (V := 78735) (a := 28950) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 29000 + 50
  · exact chunk_ok (V := 78735) (a := 29000) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 29050 + 50
  · exact chunk_ok (V := 78735) (a := 29050) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 29100 + 50
  · exact chunk_ok (V := 78735) (a := 29100) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 29150 + 50
  · exact chunk_ok (V := 78735) (a := 29150) (c := 50) (K := 170) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 29200 + 50
  · exact chunk_ok (V := 78735) (a := 29200) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 29250 + 50
  · exact chunk_ok (V := 78735) (a := 29250) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 29300 + 50
  · exact chunk_ok (V := 78735) (a := 29300) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 29350 + 50
  · exact chunk_ok (V := 78735) (a := 29350) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 29400 + 50
  · exact chunk_ok (V := 78735) (a := 29400) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 29450 + 50
  · exact chunk_ok (V := 78735) (a := 29450) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 29500 + 50
  · exact chunk_ok (V := 78735) (a := 29500) (c := 50) (K := 171) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 29550 + 50
  · exact chunk_ok (V := 78735) (a := 29550) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 29600 + 50
  · exact chunk_ok (V := 78735) (a := 29600) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 29650 + 50
  · exact chunk_ok (V := 78735) (a := 29650) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 29700 + 50
  · exact chunk_ok (V := 78735) (a := 29700) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 29750 + 50
  · exact chunk_ok (V := 78735) (a := 29750) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 29800 + 50
  · exact chunk_ok (V := 78735) (a := 29800) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 29850 + 50
  · exact chunk_ok (V := 78735) (a := 29850) (c := 50) (K := 172) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 29900 + 50
  · exact chunk_ok (V := 78735) (a := 29900) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 29950 + 50
  · exact chunk_ok (V := 78735) (a := 29950) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 30000 + 50
  · exact chunk_ok (V := 78735) (a := 30000) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 30050 + 50
  · exact chunk_ok (V := 78735) (a := 30050) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 30100 + 50
  · exact chunk_ok (V := 78735) (a := 30100) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 30150 + 50
  · exact chunk_ok (V := 78735) (a := 30150) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 30200 + 50
  · exact chunk_ok (V := 78735) (a := 30200) (c := 50) (K := 173) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 30250 + 50
  · exact chunk_ok (V := 78735) (a := 30250) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 30300 + 50
  · exact chunk_ok (V := 78735) (a := 30300) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 30350 + 50
  · exact chunk_ok (V := 78735) (a := 30350) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 30400 + 50
  · exact chunk_ok (V := 78735) (a := 30400) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 30450 + 50
  · exact chunk_ok (V := 78735) (a := 30450) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 30500 + 50
  · exact chunk_ok (V := 78735) (a := 30500) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 30550 + 50
  · exact chunk_ok (V := 78735) (a := 30550) (c := 50) (K := 174) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 30600 + 50
  · exact chunk_ok (V := 78735) (a := 30600) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 30650 + 50
  · exact chunk_ok (V := 78735) (a := 30650) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 30700 + 50
  · exact chunk_ok (V := 78735) (a := 30700) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 30750 + 50
  · exact chunk_ok (V := 78735) (a := 30750) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 30800 + 50
  · exact chunk_ok (V := 78735) (a := 30800) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 30850 + 50
  · exact chunk_ok (V := 78735) (a := 30850) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 30900 + 50
  · exact chunk_ok (V := 78735) (a := 30900) (c := 50) (K := 175) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 30950 + 50
  · exact chunk_ok (V := 78735) (a := 30950) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 31000 + 50
  · exact chunk_ok (V := 78735) (a := 31000) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 31050 + 50
  · exact chunk_ok (V := 78735) (a := 31050) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 31100 + 50
  · exact chunk_ok (V := 78735) (a := 31100) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 31150 + 50
  · exact chunk_ok (V := 78735) (a := 31150) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 31200 + 50
  · exact chunk_ok (V := 78735) (a := 31200) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 31250 + 50
  · exact chunk_ok (V := 78735) (a := 31250) (c := 50) (K := 176) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 31300 + 50
  · exact chunk_ok (V := 78735) (a := 31300) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 31350 + 50
  · exact chunk_ok (V := 78735) (a := 31350) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 31400 + 50
  · exact chunk_ok (V := 78735) (a := 31400) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 31450 + 50
  · exact chunk_ok (V := 78735) (a := 31450) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 31500 + 50
  · exact chunk_ok (V := 78735) (a := 31500) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 31550 + 50
  · exact chunk_ok (V := 78735) (a := 31550) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 31600 + 50
  · exact chunk_ok (V := 78735) (a := 31600) (c := 50) (K := 177) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 31650 + 50
  · exact chunk_ok (V := 78735) (a := 31650) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 31700 + 50
  · exact chunk_ok (V := 78735) (a := 31700) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 31750 + 50
  · exact chunk_ok (V := 78735) (a := 31750) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 31800 + 50
  · exact chunk_ok (V := 78735) (a := 31800) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 31850 + 50
  · exact chunk_ok (V := 78735) (a := 31850) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 31900 + 50
  · exact chunk_ok (V := 78735) (a := 31900) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 31950 + 50
  · exact chunk_ok (V := 78735) (a := 31950) (c := 50) (K := 178) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 32000 + 50
  · exact chunk_ok (V := 78735) (a := 32000) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 32050 + 50
  · exact chunk_ok (V := 78735) (a := 32050) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 32100 + 50
  · exact chunk_ok (V := 78735) (a := 32100) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 32150 + 50
  · exact chunk_ok (V := 78735) (a := 32150) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 32200 + 50
  · exact chunk_ok (V := 78735) (a := 32200) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 32250 + 50
  · exact chunk_ok (V := 78735) (a := 32250) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 32300 + 50
  · exact chunk_ok (V := 78735) (a := 32300) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 32350 + 50
  · exact chunk_ok (V := 78735) (a := 32350) (c := 50) (K := 179) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 32400 + 50
  · exact chunk_ok (V := 78735) (a := 32400) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 32450 + 50
  · exact chunk_ok (V := 78735) (a := 32450) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 32500 + 50
  · exact chunk_ok (V := 78735) (a := 32500) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 32550 + 50
  · exact chunk_ok (V := 78735) (a := 32550) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 32600 + 50
  · exact chunk_ok (V := 78735) (a := 32600) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 32650 + 50
  · exact chunk_ok (V := 78735) (a := 32650) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 32700 + 50
  · exact chunk_ok (V := 78735) (a := 32700) (c := 50) (K := 180) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 32750 + 50
  · exact chunk_ok (V := 78735) (a := 32750) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 32800 + 50
  · exact chunk_ok (V := 78735) (a := 32800) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 32850 + 50
  · exact chunk_ok (V := 78735) (a := 32850) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 32900 + 50
  · exact chunk_ok (V := 78735) (a := 32900) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 32950 + 50
  · exact chunk_ok (V := 78735) (a := 32950) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 33000 + 50
  · exact chunk_ok (V := 78735) (a := 33000) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 33050 + 50
  · exact chunk_ok (V := 78735) (a := 33050) (c := 50) (K := 181) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 33100 + 50
  · exact chunk_ok (V := 78735) (a := 33100) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 33150 + 50
  · exact chunk_ok (V := 78735) (a := 33150) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 33200 + 50
  · exact chunk_ok (V := 78735) (a := 33200) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 33250 + 50
  · exact chunk_ok (V := 78735) (a := 33250) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 33300 + 50
  · exact chunk_ok (V := 78735) (a := 33300) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 33350 + 50
  · exact chunk_ok (V := 78735) (a := 33350) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 33400 + 50
  · exact chunk_ok (V := 78735) (a := 33400) (c := 50) (K := 182) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 33450 + 50
  · exact chunk_ok (V := 78735) (a := 33450) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 33500 + 50
  · exact chunk_ok (V := 78735) (a := 33500) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 33550 + 50
  · exact chunk_ok (V := 78735) (a := 33550) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 33600 + 50
  · exact chunk_ok (V := 78735) (a := 33600) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 33650 + 50
  · exact chunk_ok (V := 78735) (a := 33650) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 33700 + 50
  · exact chunk_ok (V := 78735) (a := 33700) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 33750 + 50
  · exact chunk_ok (V := 78735) (a := 33750) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 33800 + 50
  · exact chunk_ok (V := 78735) (a := 33800) (c := 50) (K := 183) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 33850 + 50
  · exact chunk_ok (V := 78735) (a := 33850) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 33900 + 50
  · exact chunk_ok (V := 78735) (a := 33900) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 33950 + 50
  · exact chunk_ok (V := 78735) (a := 33950) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 34000 + 50
  · exact chunk_ok (V := 78735) (a := 34000) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 34050 + 50
  · exact chunk_ok (V := 78735) (a := 34050) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 34100 + 50
  · exact chunk_ok (V := 78735) (a := 34100) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 34150 + 50
  · exact chunk_ok (V := 78735) (a := 34150) (c := 50) (K := 184) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 34200 + 50
  · exact chunk_ok (V := 78735) (a := 34200) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 34250 + 50
  · exact chunk_ok (V := 78735) (a := 34250) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 34300 + 50
  · exact chunk_ok (V := 78735) (a := 34300) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 34350 + 50
  · exact chunk_ok (V := 78735) (a := 34350) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 34400 + 50
  · exact chunk_ok (V := 78735) (a := 34400) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 34450 + 50
  · exact chunk_ok (V := 78735) (a := 34450) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 34500 + 50
  · exact chunk_ok (V := 78735) (a := 34500) (c := 50) (K := 185) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 34550 + 50
  · exact chunk_ok (V := 78735) (a := 34550) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 34600 + 50
  · exact chunk_ok (V := 78735) (a := 34600) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 34650 + 50
  · exact chunk_ok (V := 78735) (a := 34650) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 34700 + 50
  · exact chunk_ok (V := 78735) (a := 34700) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 34750 + 50
  · exact chunk_ok (V := 78735) (a := 34750) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 34800 + 50
  · exact chunk_ok (V := 78735) (a := 34800) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 34850 + 50
  · exact chunk_ok (V := 78735) (a := 34850) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 34900 + 50
  · exact chunk_ok (V := 78735) (a := 34900) (c := 50) (K := 186) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 34950 + 50
  · exact chunk_ok (V := 78735) (a := 34950) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 35000 + 50
  · exact chunk_ok (V := 78735) (a := 35000) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 35050 + 50
  · exact chunk_ok (V := 78735) (a := 35050) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 35100 + 50
  · exact chunk_ok (V := 78735) (a := 35100) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 35150 + 50
  · exact chunk_ok (V := 78735) (a := 35150) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 35200 + 50
  · exact chunk_ok (V := 78735) (a := 35200) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 35250 + 50
  · exact chunk_ok (V := 78735) (a := 35250) (c := 50) (K := 187) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 35300 + 50
  · exact chunk_ok (V := 78735) (a := 35300) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 35350 + 50
  · exact chunk_ok (V := 78735) (a := 35350) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 35400 + 50
  · exact chunk_ok (V := 78735) (a := 35400) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 35450 + 50
  · exact chunk_ok (V := 78735) (a := 35450) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 35500 + 50
  · exact chunk_ok (V := 78735) (a := 35500) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 35550 + 50
  · exact chunk_ok (V := 78735) (a := 35550) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 35600 + 50
  · exact chunk_ok (V := 78735) (a := 35600) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 35650 + 50
  · exact chunk_ok (V := 78735) (a := 35650) (c := 50) (K := 188) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 35700 + 50
  · exact chunk_ok (V := 78735) (a := 35700) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 35750 + 50
  · exact chunk_ok (V := 78735) (a := 35750) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 35800 + 50
  · exact chunk_ok (V := 78735) (a := 35800) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 35850 + 50
  · exact chunk_ok (V := 78735) (a := 35850) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 35900 + 50
  · exact chunk_ok (V := 78735) (a := 35900) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 35950 + 50
  · exact chunk_ok (V := 78735) (a := 35950) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 36000 + 50
  · exact chunk_ok (V := 78735) (a := 36000) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 36050 + 50
  · exact chunk_ok (V := 78735) (a := 36050) (c := 50) (K := 189) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 36100 + 50
  · exact chunk_ok (V := 78735) (a := 36100) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 36150 + 50
  · exact chunk_ok (V := 78735) (a := 36150) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 36200 + 50
  · exact chunk_ok (V := 78735) (a := 36200) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 36250 + 50
  · exact chunk_ok (V := 78735) (a := 36250) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 36300 + 50
  · exact chunk_ok (V := 78735) (a := 36300) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 36350 + 50
  · exact chunk_ok (V := 78735) (a := 36350) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 36400 + 50
  · exact chunk_ok (V := 78735) (a := 36400) (c := 50) (K := 190) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 36450 + 50
  · exact chunk_ok (V := 78735) (a := 36450) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 36500 + 50
  · exact chunk_ok (V := 78735) (a := 36500) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 36550 + 50
  · exact chunk_ok (V := 78735) (a := 36550) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 36600 + 50
  · exact chunk_ok (V := 78735) (a := 36600) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 36650 + 50
  · exact chunk_ok (V := 78735) (a := 36650) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 36700 + 50
  · exact chunk_ok (V := 78735) (a := 36700) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 36750 + 50
  · exact chunk_ok (V := 78735) (a := 36750) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 36800 + 50
  · exact chunk_ok (V := 78735) (a := 36800) (c := 50) (K := 191) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 36850 + 50
  · exact chunk_ok (V := 78735) (a := 36850) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 36900 + 50
  · exact chunk_ok (V := 78735) (a := 36900) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 36950 + 50
  · exact chunk_ok (V := 78735) (a := 36950) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 37000 + 50
  · exact chunk_ok (V := 78735) (a := 37000) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 37050 + 50
  · exact chunk_ok (V := 78735) (a := 37050) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 37100 + 50
  · exact chunk_ok (V := 78735) (a := 37100) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 37150 + 50
  · exact chunk_ok (V := 78735) (a := 37150) (c := 50) (K := 192) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 37200 + 50
  · exact chunk_ok (V := 78735) (a := 37200) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 37250 + 50
  · exact chunk_ok (V := 78735) (a := 37250) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 37300 + 50
  · exact chunk_ok (V := 78735) (a := 37300) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 37350 + 50
  · exact chunk_ok (V := 78735) (a := 37350) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 37400 + 50
  · exact chunk_ok (V := 78735) (a := 37400) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 37450) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[37500, 50000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part3 (m : ℕ) (h0 : 0 < m) (hlo : 37500 ≤ m) (hhi : m < 50000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 37500 + 50
  · exact chunk_ok (V := 78735) (a := 37500) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 37550 + 50
  · exact chunk_ok (V := 78735) (a := 37550) (c := 50) (K := 193) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 37600 + 50
  · exact chunk_ok (V := 78735) (a := 37600) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 37650 + 50
  · exact chunk_ok (V := 78735) (a := 37650) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 37700 + 50
  · exact chunk_ok (V := 78735) (a := 37700) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 37750 + 50
  · exact chunk_ok (V := 78735) (a := 37750) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 37800 + 50
  · exact chunk_ok (V := 78735) (a := 37800) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 37850 + 50
  · exact chunk_ok (V := 78735) (a := 37850) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 37900 + 50
  · exact chunk_ok (V := 78735) (a := 37900) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 37950 + 50
  · exact chunk_ok (V := 78735) (a := 37950) (c := 50) (K := 194) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 38000 + 50
  · exact chunk_ok (V := 78735) (a := 38000) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 38050 + 50
  · exact chunk_ok (V := 78735) (a := 38050) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 38100 + 50
  · exact chunk_ok (V := 78735) (a := 38100) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 38150 + 50
  · exact chunk_ok (V := 78735) (a := 38150) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 38200 + 50
  · exact chunk_ok (V := 78735) (a := 38200) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 38250 + 50
  · exact chunk_ok (V := 78735) (a := 38250) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 38300 + 50
  · exact chunk_ok (V := 78735) (a := 38300) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 38350 + 50
  · exact chunk_ok (V := 78735) (a := 38350) (c := 50) (K := 195) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 38400 + 50
  · exact chunk_ok (V := 78735) (a := 38400) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 38450 + 50
  · exact chunk_ok (V := 78735) (a := 38450) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 38500 + 50
  · exact chunk_ok (V := 78735) (a := 38500) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 38550 + 50
  · exact chunk_ok (V := 78735) (a := 38550) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 38600 + 50
  · exact chunk_ok (V := 78735) (a := 38600) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 38650 + 50
  · exact chunk_ok (V := 78735) (a := 38650) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 38700 + 50
  · exact chunk_ok (V := 78735) (a := 38700) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 38750 + 50
  · exact chunk_ok (V := 78735) (a := 38750) (c := 50) (K := 196) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 38800 + 50
  · exact chunk_ok (V := 78735) (a := 38800) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 38850 + 50
  · exact chunk_ok (V := 78735) (a := 38850) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 38900 + 50
  · exact chunk_ok (V := 78735) (a := 38900) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 38950 + 50
  · exact chunk_ok (V := 78735) (a := 38950) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 39000 + 50
  · exact chunk_ok (V := 78735) (a := 39000) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 39050 + 50
  · exact chunk_ok (V := 78735) (a := 39050) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 39100 + 50
  · exact chunk_ok (V := 78735) (a := 39100) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 39150 + 50
  · exact chunk_ok (V := 78735) (a := 39150) (c := 50) (K := 197) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 39200 + 50
  · exact chunk_ok (V := 78735) (a := 39200) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 39250 + 50
  · exact chunk_ok (V := 78735) (a := 39250) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 39300 + 50
  · exact chunk_ok (V := 78735) (a := 39300) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 39350 + 50
  · exact chunk_ok (V := 78735) (a := 39350) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 39400 + 50
  · exact chunk_ok (V := 78735) (a := 39400) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 39450 + 50
  · exact chunk_ok (V := 78735) (a := 39450) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 39500 + 50
  · exact chunk_ok (V := 78735) (a := 39500) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 39550 + 50
  · exact chunk_ok (V := 78735) (a := 39550) (c := 50) (K := 198) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 39600 + 50
  · exact chunk_ok (V := 78735) (a := 39600) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 39650 + 50
  · exact chunk_ok (V := 78735) (a := 39650) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 39700 + 50
  · exact chunk_ok (V := 78735) (a := 39700) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 39750 + 50
  · exact chunk_ok (V := 78735) (a := 39750) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 39800 + 50
  · exact chunk_ok (V := 78735) (a := 39800) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 39850 + 50
  · exact chunk_ok (V := 78735) (a := 39850) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 39900 + 50
  · exact chunk_ok (V := 78735) (a := 39900) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 39950 + 50
  · exact chunk_ok (V := 78735) (a := 39950) (c := 50) (K := 199) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 40000 + 50
  · exact chunk_ok (V := 78735) (a := 40000) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 40050 + 50
  · exact chunk_ok (V := 78735) (a := 40050) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 40100 + 50
  · exact chunk_ok (V := 78735) (a := 40100) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 40150 + 50
  · exact chunk_ok (V := 78735) (a := 40150) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 40200 + 50
  · exact chunk_ok (V := 78735) (a := 40200) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 40250 + 50
  · exact chunk_ok (V := 78735) (a := 40250) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 40300 + 50
  · exact chunk_ok (V := 78735) (a := 40300) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 40350 + 50
  · exact chunk_ok (V := 78735) (a := 40350) (c := 50) (K := 200) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 40400 + 50
  · exact chunk_ok (V := 78735) (a := 40400) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 40450 + 50
  · exact chunk_ok (V := 78735) (a := 40450) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 40500 + 50
  · exact chunk_ok (V := 78735) (a := 40500) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 40550 + 50
  · exact chunk_ok (V := 78735) (a := 40550) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 40600 + 50
  · exact chunk_ok (V := 78735) (a := 40600) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 40650 + 50
  · exact chunk_ok (V := 78735) (a := 40650) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 40700 + 50
  · exact chunk_ok (V := 78735) (a := 40700) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 40750 + 50
  · exact chunk_ok (V := 78735) (a := 40750) (c := 50) (K := 201) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 40800 + 50
  · exact chunk_ok (V := 78735) (a := 40800) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 40850 + 50
  · exact chunk_ok (V := 78735) (a := 40850) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 40900 + 50
  · exact chunk_ok (V := 78735) (a := 40900) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 40950 + 50
  · exact chunk_ok (V := 78735) (a := 40950) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 41000 + 50
  · exact chunk_ok (V := 78735) (a := 41000) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 41050 + 50
  · exact chunk_ok (V := 78735) (a := 41050) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 41100 + 50
  · exact chunk_ok (V := 78735) (a := 41100) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 41150 + 50
  · exact chunk_ok (V := 78735) (a := 41150) (c := 50) (K := 202) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 41200 + 50
  · exact chunk_ok (V := 78735) (a := 41200) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 41250 + 50
  · exact chunk_ok (V := 78735) (a := 41250) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 41300 + 50
  · exact chunk_ok (V := 78735) (a := 41300) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 41350 + 50
  · exact chunk_ok (V := 78735) (a := 41350) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 41400 + 50
  · exact chunk_ok (V := 78735) (a := 41400) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 41450 + 50
  · exact chunk_ok (V := 78735) (a := 41450) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 41500 + 50
  · exact chunk_ok (V := 78735) (a := 41500) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 41550 + 50
  · exact chunk_ok (V := 78735) (a := 41550) (c := 50) (K := 203) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 41600 + 50
  · exact chunk_ok (V := 78735) (a := 41600) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 41650 + 50
  · exact chunk_ok (V := 78735) (a := 41650) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 41700 + 50
  · exact chunk_ok (V := 78735) (a := 41700) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 41750 + 50
  · exact chunk_ok (V := 78735) (a := 41750) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 41800 + 50
  · exact chunk_ok (V := 78735) (a := 41800) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 41850 + 50
  · exact chunk_ok (V := 78735) (a := 41850) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 41900 + 50
  · exact chunk_ok (V := 78735) (a := 41900) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 41950 + 50
  · exact chunk_ok (V := 78735) (a := 41950) (c := 50) (K := 204) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 42000 + 50
  · exact chunk_ok (V := 78735) (a := 42000) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 42050 + 50
  · exact chunk_ok (V := 78735) (a := 42050) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 42100 + 50
  · exact chunk_ok (V := 78735) (a := 42100) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 42150 + 50
  · exact chunk_ok (V := 78735) (a := 42150) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 42200 + 50
  · exact chunk_ok (V := 78735) (a := 42200) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 42250 + 50
  · exact chunk_ok (V := 78735) (a := 42250) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 42300 + 50
  · exact chunk_ok (V := 78735) (a := 42300) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 42350 + 50
  · exact chunk_ok (V := 78735) (a := 42350) (c := 50) (K := 205) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 42400 + 50
  · exact chunk_ok (V := 78735) (a := 42400) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 42450 + 50
  · exact chunk_ok (V := 78735) (a := 42450) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 42500 + 50
  · exact chunk_ok (V := 78735) (a := 42500) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 42550 + 50
  · exact chunk_ok (V := 78735) (a := 42550) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 42600 + 50
  · exact chunk_ok (V := 78735) (a := 42600) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 42650 + 50
  · exact chunk_ok (V := 78735) (a := 42650) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 42700 + 50
  · exact chunk_ok (V := 78735) (a := 42700) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 42750 + 50
  · exact chunk_ok (V := 78735) (a := 42750) (c := 50) (K := 206) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 42800 + 50
  · exact chunk_ok (V := 78735) (a := 42800) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 42850 + 50
  · exact chunk_ok (V := 78735) (a := 42850) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 42900 + 50
  · exact chunk_ok (V := 78735) (a := 42900) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 42950 + 50
  · exact chunk_ok (V := 78735) (a := 42950) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 43000 + 50
  · exact chunk_ok (V := 78735) (a := 43000) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 43050 + 50
  · exact chunk_ok (V := 78735) (a := 43050) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 43100 + 50
  · exact chunk_ok (V := 78735) (a := 43100) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 43150 + 50
  · exact chunk_ok (V := 78735) (a := 43150) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 43200 + 50
  · exact chunk_ok (V := 78735) (a := 43200) (c := 50) (K := 207) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 43250 + 50
  · exact chunk_ok (V := 78735) (a := 43250) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 43300 + 50
  · exact chunk_ok (V := 78735) (a := 43300) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 43350 + 50
  · exact chunk_ok (V := 78735) (a := 43350) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 43400 + 50
  · exact chunk_ok (V := 78735) (a := 43400) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 43450 + 50
  · exact chunk_ok (V := 78735) (a := 43450) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 43500 + 50
  · exact chunk_ok (V := 78735) (a := 43500) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 43550 + 50
  · exact chunk_ok (V := 78735) (a := 43550) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 43600 + 50
  · exact chunk_ok (V := 78735) (a := 43600) (c := 50) (K := 208) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 43650 + 50
  · exact chunk_ok (V := 78735) (a := 43650) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 43700 + 50
  · exact chunk_ok (V := 78735) (a := 43700) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 43750 + 50
  · exact chunk_ok (V := 78735) (a := 43750) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 43800 + 50
  · exact chunk_ok (V := 78735) (a := 43800) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 43850 + 50
  · exact chunk_ok (V := 78735) (a := 43850) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 43900 + 50
  · exact chunk_ok (V := 78735) (a := 43900) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 43950 + 50
  · exact chunk_ok (V := 78735) (a := 43950) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 44000 + 50
  · exact chunk_ok (V := 78735) (a := 44000) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 44050 + 50
  · exact chunk_ok (V := 78735) (a := 44050) (c := 50) (K := 209) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 44100 + 50
  · exact chunk_ok (V := 78735) (a := 44100) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 44150 + 50
  · exact chunk_ok (V := 78735) (a := 44150) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 44200 + 50
  · exact chunk_ok (V := 78735) (a := 44200) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 44250 + 50
  · exact chunk_ok (V := 78735) (a := 44250) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 44300 + 50
  · exact chunk_ok (V := 78735) (a := 44300) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 44350 + 50
  · exact chunk_ok (V := 78735) (a := 44350) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 44400 + 50
  · exact chunk_ok (V := 78735) (a := 44400) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 44450 + 50
  · exact chunk_ok (V := 78735) (a := 44450) (c := 50) (K := 210) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 44500 + 50
  · exact chunk_ok (V := 78735) (a := 44500) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 44550 + 50
  · exact chunk_ok (V := 78735) (a := 44550) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 44600 + 50
  · exact chunk_ok (V := 78735) (a := 44600) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 44650 + 50
  · exact chunk_ok (V := 78735) (a := 44650) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 44700 + 50
  · exact chunk_ok (V := 78735) (a := 44700) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 44750 + 50
  · exact chunk_ok (V := 78735) (a := 44750) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 44800 + 50
  · exact chunk_ok (V := 78735) (a := 44800) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 44850 + 50
  · exact chunk_ok (V := 78735) (a := 44850) (c := 50) (K := 211) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 44900 + 50
  · exact chunk_ok (V := 78735) (a := 44900) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 44950 + 50
  · exact chunk_ok (V := 78735) (a := 44950) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 45000 + 50
  · exact chunk_ok (V := 78735) (a := 45000) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 45050 + 50
  · exact chunk_ok (V := 78735) (a := 45050) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 45100 + 50
  · exact chunk_ok (V := 78735) (a := 45100) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 45150 + 50
  · exact chunk_ok (V := 78735) (a := 45150) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 45200 + 50
  · exact chunk_ok (V := 78735) (a := 45200) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 45250 + 50
  · exact chunk_ok (V := 78735) (a := 45250) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 45300 + 50
  · exact chunk_ok (V := 78735) (a := 45300) (c := 50) (K := 212) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 45350 + 50
  · exact chunk_ok (V := 78735) (a := 45350) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 45400 + 50
  · exact chunk_ok (V := 78735) (a := 45400) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 45450 + 50
  · exact chunk_ok (V := 78735) (a := 45450) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 45500 + 50
  · exact chunk_ok (V := 78735) (a := 45500) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 45550 + 50
  · exact chunk_ok (V := 78735) (a := 45550) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 45600 + 50
  · exact chunk_ok (V := 78735) (a := 45600) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 45650 + 50
  · exact chunk_ok (V := 78735) (a := 45650) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 45700 + 50
  · exact chunk_ok (V := 78735) (a := 45700) (c := 50) (K := 213) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 45750 + 50
  · exact chunk_ok (V := 78735) (a := 45750) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 45800 + 50
  · exact chunk_ok (V := 78735) (a := 45800) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 45850 + 50
  · exact chunk_ok (V := 78735) (a := 45850) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 45900 + 50
  · exact chunk_ok (V := 78735) (a := 45900) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 45950 + 50
  · exact chunk_ok (V := 78735) (a := 45950) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 46000 + 50
  · exact chunk_ok (V := 78735) (a := 46000) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 46050 + 50
  · exact chunk_ok (V := 78735) (a := 46050) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 46100 + 50
  · exact chunk_ok (V := 78735) (a := 46100) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 46150 + 50
  · exact chunk_ok (V := 78735) (a := 46150) (c := 50) (K := 214) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 46200 + 50
  · exact chunk_ok (V := 78735) (a := 46200) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 46250 + 50
  · exact chunk_ok (V := 78735) (a := 46250) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 46300 + 50
  · exact chunk_ok (V := 78735) (a := 46300) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 46350 + 50
  · exact chunk_ok (V := 78735) (a := 46350) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 46400 + 50
  · exact chunk_ok (V := 78735) (a := 46400) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 46450 + 50
  · exact chunk_ok (V := 78735) (a := 46450) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 46500 + 50
  · exact chunk_ok (V := 78735) (a := 46500) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 46550 + 50
  · exact chunk_ok (V := 78735) (a := 46550) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 46600 + 50
  · exact chunk_ok (V := 78735) (a := 46600) (c := 50) (K := 215) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 46650 + 50
  · exact chunk_ok (V := 78735) (a := 46650) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 46700 + 50
  · exact chunk_ok (V := 78735) (a := 46700) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 46750 + 50
  · exact chunk_ok (V := 78735) (a := 46750) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 46800 + 50
  · exact chunk_ok (V := 78735) (a := 46800) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 46850 + 50
  · exact chunk_ok (V := 78735) (a := 46850) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 46900 + 50
  · exact chunk_ok (V := 78735) (a := 46900) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 46950 + 50
  · exact chunk_ok (V := 78735) (a := 46950) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 47000 + 50
  · exact chunk_ok (V := 78735) (a := 47000) (c := 50) (K := 216) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 47050 + 50
  · exact chunk_ok (V := 78735) (a := 47050) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 47100 + 50
  · exact chunk_ok (V := 78735) (a := 47100) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 47150 + 50
  · exact chunk_ok (V := 78735) (a := 47150) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 47200 + 50
  · exact chunk_ok (V := 78735) (a := 47200) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 47250 + 50
  · exact chunk_ok (V := 78735) (a := 47250) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 47300 + 50
  · exact chunk_ok (V := 78735) (a := 47300) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 47350 + 50
  · exact chunk_ok (V := 78735) (a := 47350) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 47400 + 50
  · exact chunk_ok (V := 78735) (a := 47400) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 47450 + 50
  · exact chunk_ok (V := 78735) (a := 47450) (c := 50) (K := 217) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 47500 + 50
  · exact chunk_ok (V := 78735) (a := 47500) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 47550 + 50
  · exact chunk_ok (V := 78735) (a := 47550) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 47600 + 50
  · exact chunk_ok (V := 78735) (a := 47600) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 47650 + 50
  · exact chunk_ok (V := 78735) (a := 47650) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 47700 + 50
  · exact chunk_ok (V := 78735) (a := 47700) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 47750 + 50
  · exact chunk_ok (V := 78735) (a := 47750) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 47800 + 50
  · exact chunk_ok (V := 78735) (a := 47800) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 47850 + 50
  · exact chunk_ok (V := 78735) (a := 47850) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 47900 + 50
  · exact chunk_ok (V := 78735) (a := 47900) (c := 50) (K := 218) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 47950 + 50
  · exact chunk_ok (V := 78735) (a := 47950) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 48000 + 50
  · exact chunk_ok (V := 78735) (a := 48000) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 48050 + 50
  · exact chunk_ok (V := 78735) (a := 48050) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 48100 + 50
  · exact chunk_ok (V := 78735) (a := 48100) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 48150 + 50
  · exact chunk_ok (V := 78735) (a := 48150) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 48200 + 50
  · exact chunk_ok (V := 78735) (a := 48200) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 48250 + 50
  · exact chunk_ok (V := 78735) (a := 48250) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 48300 + 50
  · exact chunk_ok (V := 78735) (a := 48300) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 48350 + 50
  · exact chunk_ok (V := 78735) (a := 48350) (c := 50) (K := 219) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 48400 + 50
  · exact chunk_ok (V := 78735) (a := 48400) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 48450 + 50
  · exact chunk_ok (V := 78735) (a := 48450) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 48500 + 50
  · exact chunk_ok (V := 78735) (a := 48500) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 48550 + 50
  · exact chunk_ok (V := 78735) (a := 48550) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 48600 + 50
  · exact chunk_ok (V := 78735) (a := 48600) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 48650 + 50
  · exact chunk_ok (V := 78735) (a := 48650) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 48700 + 50
  · exact chunk_ok (V := 78735) (a := 48700) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 48750 + 50
  · exact chunk_ok (V := 78735) (a := 48750) (c := 50) (K := 220) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 48800 + 50
  · exact chunk_ok (V := 78735) (a := 48800) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 48850 + 50
  · exact chunk_ok (V := 78735) (a := 48850) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 48900 + 50
  · exact chunk_ok (V := 78735) (a := 48900) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 48950 + 50
  · exact chunk_ok (V := 78735) (a := 48950) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 49000 + 50
  · exact chunk_ok (V := 78735) (a := 49000) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 49050 + 50
  · exact chunk_ok (V := 78735) (a := 49050) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 49100 + 50
  · exact chunk_ok (V := 78735) (a := 49100) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 49150 + 50
  · exact chunk_ok (V := 78735) (a := 49150) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 49200 + 50
  · exact chunk_ok (V := 78735) (a := 49200) (c := 50) (K := 221) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 49250 + 50
  · exact chunk_ok (V := 78735) (a := 49250) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 49300 + 50
  · exact chunk_ok (V := 78735) (a := 49300) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 49350 + 50
  · exact chunk_ok (V := 78735) (a := 49350) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 49400 + 50
  · exact chunk_ok (V := 78735) (a := 49400) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 49450 + 50
  · exact chunk_ok (V := 78735) (a := 49450) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 49500 + 50
  · exact chunk_ok (V := 78735) (a := 49500) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 49550 + 50
  · exact chunk_ok (V := 78735) (a := 49550) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 49600 + 50
  · exact chunk_ok (V := 78735) (a := 49600) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 49650 + 50
  · exact chunk_ok (V := 78735) (a := 49650) (c := 50) (K := 222) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 49700 + 50
  · exact chunk_ok (V := 78735) (a := 49700) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 49750 + 50
  · exact chunk_ok (V := 78735) (a := 49750) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 49800 + 50
  · exact chunk_ok (V := 78735) (a := 49800) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 49850 + 50
  · exact chunk_ok (V := 78735) (a := 49850) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 49900 + 50
  · exact chunk_ok (V := 78735) (a := 49900) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 49950) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[50000, 62500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part4 (m : ℕ) (h0 : 0 < m) (hlo : 50000 ≤ m) (hhi : m < 62500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 50000 + 50
  · exact chunk_ok (V := 78735) (a := 50000) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 50050 + 50
  · exact chunk_ok (V := 78735) (a := 50050) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 50100 + 50
  · exact chunk_ok (V := 78735) (a := 50100) (c := 50) (K := 223) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 50150 + 50
  · exact chunk_ok (V := 78735) (a := 50150) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 50200 + 50
  · exact chunk_ok (V := 78735) (a := 50200) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 50250 + 50
  · exact chunk_ok (V := 78735) (a := 50250) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 50300 + 50
  · exact chunk_ok (V := 78735) (a := 50300) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 50350 + 50
  · exact chunk_ok (V := 78735) (a := 50350) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 50400 + 50
  · exact chunk_ok (V := 78735) (a := 50400) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 50450 + 50
  · exact chunk_ok (V := 78735) (a := 50450) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 50500 + 50
  · exact chunk_ok (V := 78735) (a := 50500) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 50550 + 50
  · exact chunk_ok (V := 78735) (a := 50550) (c := 50) (K := 224) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 50600 + 50
  · exact chunk_ok (V := 78735) (a := 50600) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 50650 + 50
  · exact chunk_ok (V := 78735) (a := 50650) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 50700 + 50
  · exact chunk_ok (V := 78735) (a := 50700) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 50750 + 50
  · exact chunk_ok (V := 78735) (a := 50750) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 50800 + 50
  · exact chunk_ok (V := 78735) (a := 50800) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 50850 + 50
  · exact chunk_ok (V := 78735) (a := 50850) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 50900 + 50
  · exact chunk_ok (V := 78735) (a := 50900) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 50950 + 50
  · exact chunk_ok (V := 78735) (a := 50950) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 51000 + 50
  · exact chunk_ok (V := 78735) (a := 51000) (c := 50) (K := 225) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 51050 + 50
  · exact chunk_ok (V := 78735) (a := 51050) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 51100 + 50
  · exact chunk_ok (V := 78735) (a := 51100) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 51150 + 50
  · exact chunk_ok (V := 78735) (a := 51150) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 51200 + 50
  · exact chunk_ok (V := 78735) (a := 51200) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 51250 + 50
  · exact chunk_ok (V := 78735) (a := 51250) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 51300 + 50
  · exact chunk_ok (V := 78735) (a := 51300) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 51350 + 50
  · exact chunk_ok (V := 78735) (a := 51350) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 51400 + 50
  · exact chunk_ok (V := 78735) (a := 51400) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 51450 + 50
  · exact chunk_ok (V := 78735) (a := 51450) (c := 50) (K := 226) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 51500 + 50
  · exact chunk_ok (V := 78735) (a := 51500) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 51550 + 50
  · exact chunk_ok (V := 78735) (a := 51550) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 51600 + 50
  · exact chunk_ok (V := 78735) (a := 51600) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 51650 + 50
  · exact chunk_ok (V := 78735) (a := 51650) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 51700 + 50
  · exact chunk_ok (V := 78735) (a := 51700) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 51750 + 50
  · exact chunk_ok (V := 78735) (a := 51750) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 51800 + 50
  · exact chunk_ok (V := 78735) (a := 51800) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 51850 + 50
  · exact chunk_ok (V := 78735) (a := 51850) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 51900 + 50
  · exact chunk_ok (V := 78735) (a := 51900) (c := 50) (K := 227) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 51950 + 50
  · exact chunk_ok (V := 78735) (a := 51950) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 52000 + 50
  · exact chunk_ok (V := 78735) (a := 52000) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 52050 + 50
  · exact chunk_ok (V := 78735) (a := 52050) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 52100 + 50
  · exact chunk_ok (V := 78735) (a := 52100) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 52150 + 50
  · exact chunk_ok (V := 78735) (a := 52150) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 52200 + 50
  · exact chunk_ok (V := 78735) (a := 52200) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 52250 + 50
  · exact chunk_ok (V := 78735) (a := 52250) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 52300 + 50
  · exact chunk_ok (V := 78735) (a := 52300) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 52350 + 50
  · exact chunk_ok (V := 78735) (a := 52350) (c := 50) (K := 228) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 52400 + 50
  · exact chunk_ok (V := 78735) (a := 52400) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 52450 + 50
  · exact chunk_ok (V := 78735) (a := 52450) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 52500 + 50
  · exact chunk_ok (V := 78735) (a := 52500) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 52550 + 50
  · exact chunk_ok (V := 78735) (a := 52550) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 52600 + 50
  · exact chunk_ok (V := 78735) (a := 52600) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 52650 + 50
  · exact chunk_ok (V := 78735) (a := 52650) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 52700 + 50
  · exact chunk_ok (V := 78735) (a := 52700) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 52750 + 50
  · exact chunk_ok (V := 78735) (a := 52750) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 52800 + 50
  · exact chunk_ok (V := 78735) (a := 52800) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 52850 + 50
  · exact chunk_ok (V := 78735) (a := 52850) (c := 50) (K := 229) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 52900 + 50
  · exact chunk_ok (V := 78735) (a := 52900) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 52950 + 50
  · exact chunk_ok (V := 78735) (a := 52950) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 53000 + 50
  · exact chunk_ok (V := 78735) (a := 53000) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 53050 + 50
  · exact chunk_ok (V := 78735) (a := 53050) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 53100 + 50
  · exact chunk_ok (V := 78735) (a := 53100) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 53150 + 50
  · exact chunk_ok (V := 78735) (a := 53150) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 53200 + 50
  · exact chunk_ok (V := 78735) (a := 53200) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 53250 + 50
  · exact chunk_ok (V := 78735) (a := 53250) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 53300 + 50
  · exact chunk_ok (V := 78735) (a := 53300) (c := 50) (K := 230) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 53350 + 50
  · exact chunk_ok (V := 78735) (a := 53350) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 53400 + 50
  · exact chunk_ok (V := 78735) (a := 53400) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 53450 + 50
  · exact chunk_ok (V := 78735) (a := 53450) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 53500 + 50
  · exact chunk_ok (V := 78735) (a := 53500) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 53550 + 50
  · exact chunk_ok (V := 78735) (a := 53550) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 53600 + 50
  · exact chunk_ok (V := 78735) (a := 53600) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 53650 + 50
  · exact chunk_ok (V := 78735) (a := 53650) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 53700 + 50
  · exact chunk_ok (V := 78735) (a := 53700) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 53750 + 50
  · exact chunk_ok (V := 78735) (a := 53750) (c := 50) (K := 231) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 53800 + 50
  · exact chunk_ok (V := 78735) (a := 53800) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 53850 + 50
  · exact chunk_ok (V := 78735) (a := 53850) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 53900 + 50
  · exact chunk_ok (V := 78735) (a := 53900) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 53950 + 50
  · exact chunk_ok (V := 78735) (a := 53950) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 54000 + 50
  · exact chunk_ok (V := 78735) (a := 54000) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 54050 + 50
  · exact chunk_ok (V := 78735) (a := 54050) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 54100 + 50
  · exact chunk_ok (V := 78735) (a := 54100) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 54150 + 50
  · exact chunk_ok (V := 78735) (a := 54150) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 54200 + 50
  · exact chunk_ok (V := 78735) (a := 54200) (c := 50) (K := 232) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 54250 + 50
  · exact chunk_ok (V := 78735) (a := 54250) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 54300 + 50
  · exact chunk_ok (V := 78735) (a := 54300) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 54350 + 50
  · exact chunk_ok (V := 78735) (a := 54350) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 54400 + 50
  · exact chunk_ok (V := 78735) (a := 54400) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 54450 + 50
  · exact chunk_ok (V := 78735) (a := 54450) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 54500 + 50
  · exact chunk_ok (V := 78735) (a := 54500) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 54550 + 50
  · exact chunk_ok (V := 78735) (a := 54550) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 54600 + 50
  · exact chunk_ok (V := 78735) (a := 54600) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 54650 + 50
  · exact chunk_ok (V := 78735) (a := 54650) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 54700 + 50
  · exact chunk_ok (V := 78735) (a := 54700) (c := 50) (K := 233) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 54750 + 50
  · exact chunk_ok (V := 78735) (a := 54750) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 54800 + 50
  · exact chunk_ok (V := 78735) (a := 54800) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 54850 + 50
  · exact chunk_ok (V := 78735) (a := 54850) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 54900 + 50
  · exact chunk_ok (V := 78735) (a := 54900) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 54950 + 50
  · exact chunk_ok (V := 78735) (a := 54950) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 55000 + 50
  · exact chunk_ok (V := 78735) (a := 55000) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 55050 + 50
  · exact chunk_ok (V := 78735) (a := 55050) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 55100 + 50
  · exact chunk_ok (V := 78735) (a := 55100) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 55150 + 50
  · exact chunk_ok (V := 78735) (a := 55150) (c := 50) (K := 234) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 55200 + 50
  · exact chunk_ok (V := 78735) (a := 55200) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 55250 + 50
  · exact chunk_ok (V := 78735) (a := 55250) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 55300 + 50
  · exact chunk_ok (V := 78735) (a := 55300) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 55350 + 50
  · exact chunk_ok (V := 78735) (a := 55350) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 55400 + 50
  · exact chunk_ok (V := 78735) (a := 55400) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 55450 + 50
  · exact chunk_ok (V := 78735) (a := 55450) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 55500 + 50
  · exact chunk_ok (V := 78735) (a := 55500) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 55550 + 50
  · exact chunk_ok (V := 78735) (a := 55550) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 55600 + 50
  · exact chunk_ok (V := 78735) (a := 55600) (c := 50) (K := 235) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 55650 + 50
  · exact chunk_ok (V := 78735) (a := 55650) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 55700 + 50
  · exact chunk_ok (V := 78735) (a := 55700) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 55750 + 50
  · exact chunk_ok (V := 78735) (a := 55750) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 55800 + 50
  · exact chunk_ok (V := 78735) (a := 55800) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 55850 + 50
  · exact chunk_ok (V := 78735) (a := 55850) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 55900 + 50
  · exact chunk_ok (V := 78735) (a := 55900) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 55950 + 50
  · exact chunk_ok (V := 78735) (a := 55950) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 56000 + 50
  · exact chunk_ok (V := 78735) (a := 56000) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 56050 + 50
  · exact chunk_ok (V := 78735) (a := 56050) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 56100 + 50
  · exact chunk_ok (V := 78735) (a := 56100) (c := 50) (K := 236) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 56150 + 50
  · exact chunk_ok (V := 78735) (a := 56150) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 56200 + 50
  · exact chunk_ok (V := 78735) (a := 56200) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 56250 + 50
  · exact chunk_ok (V := 78735) (a := 56250) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 56300 + 50
  · exact chunk_ok (V := 78735) (a := 56300) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 56350 + 50
  · exact chunk_ok (V := 78735) (a := 56350) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 56400 + 50
  · exact chunk_ok (V := 78735) (a := 56400) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 56450 + 50
  · exact chunk_ok (V := 78735) (a := 56450) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 56500 + 50
  · exact chunk_ok (V := 78735) (a := 56500) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 56550 + 50
  · exact chunk_ok (V := 78735) (a := 56550) (c := 50) (K := 237) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 56600 + 50
  · exact chunk_ok (V := 78735) (a := 56600) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 56650 + 50
  · exact chunk_ok (V := 78735) (a := 56650) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 56700 + 50
  · exact chunk_ok (V := 78735) (a := 56700) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 56750 + 50
  · exact chunk_ok (V := 78735) (a := 56750) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 56800 + 50
  · exact chunk_ok (V := 78735) (a := 56800) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 56850 + 50
  · exact chunk_ok (V := 78735) (a := 56850) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 56900 + 50
  · exact chunk_ok (V := 78735) (a := 56900) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 56950 + 50
  · exact chunk_ok (V := 78735) (a := 56950) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 57000 + 50
  · exact chunk_ok (V := 78735) (a := 57000) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 57050 + 50
  · exact chunk_ok (V := 78735) (a := 57050) (c := 50) (K := 238) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 57100 + 50
  · exact chunk_ok (V := 78735) (a := 57100) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 57150 + 50
  · exact chunk_ok (V := 78735) (a := 57150) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 57200 + 50
  · exact chunk_ok (V := 78735) (a := 57200) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 57250 + 50
  · exact chunk_ok (V := 78735) (a := 57250) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 57300 + 50
  · exact chunk_ok (V := 78735) (a := 57300) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 57350 + 50
  · exact chunk_ok (V := 78735) (a := 57350) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 57400 + 50
  · exact chunk_ok (V := 78735) (a := 57400) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 57450 + 50
  · exact chunk_ok (V := 78735) (a := 57450) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 57500 + 50
  · exact chunk_ok (V := 78735) (a := 57500) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 57550 + 50
  · exact chunk_ok (V := 78735) (a := 57550) (c := 50) (K := 239) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 57600 + 50
  · exact chunk_ok (V := 78735) (a := 57600) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 57650 + 50
  · exact chunk_ok (V := 78735) (a := 57650) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 57700 + 50
  · exact chunk_ok (V := 78735) (a := 57700) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 57750 + 50
  · exact chunk_ok (V := 78735) (a := 57750) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 57800 + 50
  · exact chunk_ok (V := 78735) (a := 57800) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 57850 + 50
  · exact chunk_ok (V := 78735) (a := 57850) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 57900 + 50
  · exact chunk_ok (V := 78735) (a := 57900) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 57950 + 50
  · exact chunk_ok (V := 78735) (a := 57950) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 58000 + 50
  · exact chunk_ok (V := 78735) (a := 58000) (c := 50) (K := 240) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 58050 + 50
  · exact chunk_ok (V := 78735) (a := 58050) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 58100 + 50
  · exact chunk_ok (V := 78735) (a := 58100) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 58150 + 50
  · exact chunk_ok (V := 78735) (a := 58150) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 58200 + 50
  · exact chunk_ok (V := 78735) (a := 58200) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 58250 + 50
  · exact chunk_ok (V := 78735) (a := 58250) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 58300 + 50
  · exact chunk_ok (V := 78735) (a := 58300) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 58350 + 50
  · exact chunk_ok (V := 78735) (a := 58350) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 58400 + 50
  · exact chunk_ok (V := 78735) (a := 58400) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 58450 + 50
  · exact chunk_ok (V := 78735) (a := 58450) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 58500 + 50
  · exact chunk_ok (V := 78735) (a := 58500) (c := 50) (K := 241) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 58550 + 50
  · exact chunk_ok (V := 78735) (a := 58550) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 58600 + 50
  · exact chunk_ok (V := 78735) (a := 58600) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 58650 + 50
  · exact chunk_ok (V := 78735) (a := 58650) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 58700 + 50
  · exact chunk_ok (V := 78735) (a := 58700) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 58750 + 50
  · exact chunk_ok (V := 78735) (a := 58750) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 58800 + 50
  · exact chunk_ok (V := 78735) (a := 58800) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 58850 + 50
  · exact chunk_ok (V := 78735) (a := 58850) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 58900 + 50
  · exact chunk_ok (V := 78735) (a := 58900) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 58950 + 50
  · exact chunk_ok (V := 78735) (a := 58950) (c := 50) (K := 242) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 59000 + 50
  · exact chunk_ok (V := 78735) (a := 59000) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 59050 + 50
  · exact chunk_ok (V := 78735) (a := 59050) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 59100 + 50
  · exact chunk_ok (V := 78735) (a := 59100) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 59150 + 50
  · exact chunk_ok (V := 78735) (a := 59150) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 59200 + 50
  · exact chunk_ok (V := 78735) (a := 59200) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 59250 + 50
  · exact chunk_ok (V := 78735) (a := 59250) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 59300 + 50
  · exact chunk_ok (V := 78735) (a := 59300) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 59350 + 50
  · exact chunk_ok (V := 78735) (a := 59350) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 59400 + 50
  · exact chunk_ok (V := 78735) (a := 59400) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 59450 + 50
  · exact chunk_ok (V := 78735) (a := 59450) (c := 50) (K := 243) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 59500 + 50
  · exact chunk_ok (V := 78735) (a := 59500) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 59550 + 50
  · exact chunk_ok (V := 78735) (a := 59550) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 59600 + 50
  · exact chunk_ok (V := 78735) (a := 59600) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 59650 + 50
  · exact chunk_ok (V := 78735) (a := 59650) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 59700 + 50
  · exact chunk_ok (V := 78735) (a := 59700) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 59750 + 50
  · exact chunk_ok (V := 78735) (a := 59750) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 59800 + 50
  · exact chunk_ok (V := 78735) (a := 59800) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 59850 + 50
  · exact chunk_ok (V := 78735) (a := 59850) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 59900 + 50
  · exact chunk_ok (V := 78735) (a := 59900) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 59950 + 50
  · exact chunk_ok (V := 78735) (a := 59950) (c := 50) (K := 244) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 60000 + 50
  · exact chunk_ok (V := 78735) (a := 60000) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 60050 + 50
  · exact chunk_ok (V := 78735) (a := 60050) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 60100 + 50
  · exact chunk_ok (V := 78735) (a := 60100) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 60150 + 50
  · exact chunk_ok (V := 78735) (a := 60150) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 60200 + 50
  · exact chunk_ok (V := 78735) (a := 60200) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 60250 + 50
  · exact chunk_ok (V := 78735) (a := 60250) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 60300 + 50
  · exact chunk_ok (V := 78735) (a := 60300) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 60350 + 50
  · exact chunk_ok (V := 78735) (a := 60350) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 60400 + 50
  · exact chunk_ok (V := 78735) (a := 60400) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 60450 + 50
  · exact chunk_ok (V := 78735) (a := 60450) (c := 50) (K := 245) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 60500 + 50
  · exact chunk_ok (V := 78735) (a := 60500) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 60550 + 50
  · exact chunk_ok (V := 78735) (a := 60550) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 60600 + 50
  · exact chunk_ok (V := 78735) (a := 60600) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 60650 + 50
  · exact chunk_ok (V := 78735) (a := 60650) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 60700 + 50
  · exact chunk_ok (V := 78735) (a := 60700) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 60750 + 50
  · exact chunk_ok (V := 78735) (a := 60750) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 60800 + 50
  · exact chunk_ok (V := 78735) (a := 60800) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 60850 + 50
  · exact chunk_ok (V := 78735) (a := 60850) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 60900 + 50
  · exact chunk_ok (V := 78735) (a := 60900) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 60950 + 50
  · exact chunk_ok (V := 78735) (a := 60950) (c := 50) (K := 246) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 61000 + 50
  · exact chunk_ok (V := 78735) (a := 61000) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 61050 + 50
  · exact chunk_ok (V := 78735) (a := 61050) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 61100 + 50
  · exact chunk_ok (V := 78735) (a := 61100) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 61150 + 50
  · exact chunk_ok (V := 78735) (a := 61150) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 61200 + 50
  · exact chunk_ok (V := 78735) (a := 61200) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 61250 + 50
  · exact chunk_ok (V := 78735) (a := 61250) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 61300 + 50
  · exact chunk_ok (V := 78735) (a := 61300) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 61350 + 50
  · exact chunk_ok (V := 78735) (a := 61350) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 61400 + 50
  · exact chunk_ok (V := 78735) (a := 61400) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 61450 + 50
  · exact chunk_ok (V := 78735) (a := 61450) (c := 50) (K := 247) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 61500 + 50
  · exact chunk_ok (V := 78735) (a := 61500) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 61550 + 50
  · exact chunk_ok (V := 78735) (a := 61550) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 61600 + 50
  · exact chunk_ok (V := 78735) (a := 61600) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 61650 + 50
  · exact chunk_ok (V := 78735) (a := 61650) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 61700 + 50
  · exact chunk_ok (V := 78735) (a := 61700) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 61750 + 50
  · exact chunk_ok (V := 78735) (a := 61750) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 61800 + 50
  · exact chunk_ok (V := 78735) (a := 61800) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 61850 + 50
  · exact chunk_ok (V := 78735) (a := 61850) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 61900 + 50
  · exact chunk_ok (V := 78735) (a := 61900) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 61950 + 50
  · exact chunk_ok (V := 78735) (a := 61950) (c := 50) (K := 248) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 62000 + 50
  · exact chunk_ok (V := 78735) (a := 62000) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 62050 + 50
  · exact chunk_ok (V := 78735) (a := 62050) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 62100 + 50
  · exact chunk_ok (V := 78735) (a := 62100) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 62150 + 50
  · exact chunk_ok (V := 78735) (a := 62150) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 62200 + 50
  · exact chunk_ok (V := 78735) (a := 62200) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 62250 + 50
  · exact chunk_ok (V := 78735) (a := 62250) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 62300 + 50
  · exact chunk_ok (V := 78735) (a := 62300) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 62350 + 50
  · exact chunk_ok (V := 78735) (a := 62350) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 62400 + 50
  · exact chunk_ok (V := 78735) (a := 62400) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 62450) (c := 50) (K := 249) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[62500, 75000)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part5 (m : ℕ) (h0 : 0 < m) (hlo : 62500 ≤ m) (hhi : m < 75000) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 62500 + 50
  · exact chunk_ok (V := 78735) (a := 62500) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 62550 + 50
  · exact chunk_ok (V := 78735) (a := 62550) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 62600 + 50
  · exact chunk_ok (V := 78735) (a := 62600) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 62650 + 50
  · exact chunk_ok (V := 78735) (a := 62650) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 62700 + 50
  · exact chunk_ok (V := 78735) (a := 62700) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 62750 + 50
  · exact chunk_ok (V := 78735) (a := 62750) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 62800 + 50
  · exact chunk_ok (V := 78735) (a := 62800) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 62850 + 50
  · exact chunk_ok (V := 78735) (a := 62850) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 62900 + 50
  · exact chunk_ok (V := 78735) (a := 62900) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 62950 + 50
  · exact chunk_ok (V := 78735) (a := 62950) (c := 50) (K := 250) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 63000 + 50
  · exact chunk_ok (V := 78735) (a := 63000) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 63050 + 50
  · exact chunk_ok (V := 78735) (a := 63050) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 63100 + 50
  · exact chunk_ok (V := 78735) (a := 63100) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 63150 + 50
  · exact chunk_ok (V := 78735) (a := 63150) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 63200 + 50
  · exact chunk_ok (V := 78735) (a := 63200) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 63250 + 50
  · exact chunk_ok (V := 78735) (a := 63250) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 63300 + 50
  · exact chunk_ok (V := 78735) (a := 63300) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 63350 + 50
  · exact chunk_ok (V := 78735) (a := 63350) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 63400 + 50
  · exact chunk_ok (V := 78735) (a := 63400) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 63450 + 50
  · exact chunk_ok (V := 78735) (a := 63450) (c := 50) (K := 251) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 63500 + 50
  · exact chunk_ok (V := 78735) (a := 63500) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 63550 + 50
  · exact chunk_ok (V := 78735) (a := 63550) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 63600 + 50
  · exact chunk_ok (V := 78735) (a := 63600) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 63650 + 50
  · exact chunk_ok (V := 78735) (a := 63650) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 63700 + 50
  · exact chunk_ok (V := 78735) (a := 63700) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 63750 + 50
  · exact chunk_ok (V := 78735) (a := 63750) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 63800 + 50
  · exact chunk_ok (V := 78735) (a := 63800) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 63850 + 50
  · exact chunk_ok (V := 78735) (a := 63850) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 63900 + 50
  · exact chunk_ok (V := 78735) (a := 63900) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 63950 + 50
  · exact chunk_ok (V := 78735) (a := 63950) (c := 50) (K := 252) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 64000 + 50
  · exact chunk_ok (V := 78735) (a := 64000) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 64050 + 50
  · exact chunk_ok (V := 78735) (a := 64050) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 64100 + 50
  · exact chunk_ok (V := 78735) (a := 64100) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 64150 + 50
  · exact chunk_ok (V := 78735) (a := 64150) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 64200 + 50
  · exact chunk_ok (V := 78735) (a := 64200) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 64250 + 50
  · exact chunk_ok (V := 78735) (a := 64250) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 64300 + 50
  · exact chunk_ok (V := 78735) (a := 64300) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 64350 + 50
  · exact chunk_ok (V := 78735) (a := 64350) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 64400 + 50
  · exact chunk_ok (V := 78735) (a := 64400) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 64450 + 50
  · exact chunk_ok (V := 78735) (a := 64450) (c := 50) (K := 253) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 64500 + 50
  · exact chunk_ok (V := 78735) (a := 64500) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 64550 + 50
  · exact chunk_ok (V := 78735) (a := 64550) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 64600 + 50
  · exact chunk_ok (V := 78735) (a := 64600) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 64650 + 50
  · exact chunk_ok (V := 78735) (a := 64650) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 64700 + 50
  · exact chunk_ok (V := 78735) (a := 64700) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 64750 + 50
  · exact chunk_ok (V := 78735) (a := 64750) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 64800 + 50
  · exact chunk_ok (V := 78735) (a := 64800) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 64850 + 50
  · exact chunk_ok (V := 78735) (a := 64850) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 64900 + 50
  · exact chunk_ok (V := 78735) (a := 64900) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 64950 + 50
  · exact chunk_ok (V := 78735) (a := 64950) (c := 50) (K := 254) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 65000 + 50
  · exact chunk_ok (V := 78735) (a := 65000) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 65050 + 50
  · exact chunk_ok (V := 78735) (a := 65050) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 65100 + 50
  · exact chunk_ok (V := 78735) (a := 65100) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 65150 + 50
  · exact chunk_ok (V := 78735) (a := 65150) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 65200 + 50
  · exact chunk_ok (V := 78735) (a := 65200) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 65250 + 50
  · exact chunk_ok (V := 78735) (a := 65250) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 65300 + 50
  · exact chunk_ok (V := 78735) (a := 65300) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 65350 + 50
  · exact chunk_ok (V := 78735) (a := 65350) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 65400 + 50
  · exact chunk_ok (V := 78735) (a := 65400) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 65450 + 50
  · exact chunk_ok (V := 78735) (a := 65450) (c := 50) (K := 255) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 65500 + 50
  · exact chunk_ok (V := 78735) (a := 65500) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 65550 + 50
  · exact chunk_ok (V := 78735) (a := 65550) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 65600 + 50
  · exact chunk_ok (V := 78735) (a := 65600) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 65650 + 50
  · exact chunk_ok (V := 78735) (a := 65650) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 65700 + 50
  · exact chunk_ok (V := 78735) (a := 65700) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 65750 + 50
  · exact chunk_ok (V := 78735) (a := 65750) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 65800 + 50
  · exact chunk_ok (V := 78735) (a := 65800) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 65850 + 50
  · exact chunk_ok (V := 78735) (a := 65850) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 65900 + 50
  · exact chunk_ok (V := 78735) (a := 65900) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 65950 + 50
  · exact chunk_ok (V := 78735) (a := 65950) (c := 50) (K := 256) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 66000 + 50
  · exact chunk_ok (V := 78735) (a := 66000) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 66050 + 50
  · exact chunk_ok (V := 78735) (a := 66050) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 66100 + 50
  · exact chunk_ok (V := 78735) (a := 66100) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 66150 + 50
  · exact chunk_ok (V := 78735) (a := 66150) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 66200 + 50
  · exact chunk_ok (V := 78735) (a := 66200) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 66250 + 50
  · exact chunk_ok (V := 78735) (a := 66250) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 66300 + 50
  · exact chunk_ok (V := 78735) (a := 66300) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 66350 + 50
  · exact chunk_ok (V := 78735) (a := 66350) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 66400 + 50
  · exact chunk_ok (V := 78735) (a := 66400) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 66450 + 50
  · exact chunk_ok (V := 78735) (a := 66450) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 66500 + 50
  · exact chunk_ok (V := 78735) (a := 66500) (c := 50) (K := 257) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 66550 + 50
  · exact chunk_ok (V := 78735) (a := 66550) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 66600 + 50
  · exact chunk_ok (V := 78735) (a := 66600) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 66650 + 50
  · exact chunk_ok (V := 78735) (a := 66650) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 66700 + 50
  · exact chunk_ok (V := 78735) (a := 66700) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 66750 + 50
  · exact chunk_ok (V := 78735) (a := 66750) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 66800 + 50
  · exact chunk_ok (V := 78735) (a := 66800) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 66850 + 50
  · exact chunk_ok (V := 78735) (a := 66850) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 66900 + 50
  · exact chunk_ok (V := 78735) (a := 66900) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 66950 + 50
  · exact chunk_ok (V := 78735) (a := 66950) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 67000 + 50
  · exact chunk_ok (V := 78735) (a := 67000) (c := 50) (K := 258) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 67050 + 50
  · exact chunk_ok (V := 78735) (a := 67050) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 67100 + 50
  · exact chunk_ok (V := 78735) (a := 67100) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 67150 + 50
  · exact chunk_ok (V := 78735) (a := 67150) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 67200 + 50
  · exact chunk_ok (V := 78735) (a := 67200) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 67250 + 50
  · exact chunk_ok (V := 78735) (a := 67250) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 67300 + 50
  · exact chunk_ok (V := 78735) (a := 67300) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 67350 + 50
  · exact chunk_ok (V := 78735) (a := 67350) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 67400 + 50
  · exact chunk_ok (V := 78735) (a := 67400) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 67450 + 50
  · exact chunk_ok (V := 78735) (a := 67450) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 67500 + 50
  · exact chunk_ok (V := 78735) (a := 67500) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 67550 + 50
  · exact chunk_ok (V := 78735) (a := 67550) (c := 50) (K := 259) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 67600 + 50
  · exact chunk_ok (V := 78735) (a := 67600) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 67650 + 50
  · exact chunk_ok (V := 78735) (a := 67650) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 67700 + 50
  · exact chunk_ok (V := 78735) (a := 67700) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 67750 + 50
  · exact chunk_ok (V := 78735) (a := 67750) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 67800 + 50
  · exact chunk_ok (V := 78735) (a := 67800) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 67850 + 50
  · exact chunk_ok (V := 78735) (a := 67850) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 67900 + 50
  · exact chunk_ok (V := 78735) (a := 67900) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 67950 + 50
  · exact chunk_ok (V := 78735) (a := 67950) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 68000 + 50
  · exact chunk_ok (V := 78735) (a := 68000) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 68050 + 50
  · exact chunk_ok (V := 78735) (a := 68050) (c := 50) (K := 260) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 68100 + 50
  · exact chunk_ok (V := 78735) (a := 68100) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 68150 + 50
  · exact chunk_ok (V := 78735) (a := 68150) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 68200 + 50
  · exact chunk_ok (V := 78735) (a := 68200) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 68250 + 50
  · exact chunk_ok (V := 78735) (a := 68250) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 68300 + 50
  · exact chunk_ok (V := 78735) (a := 68300) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 68350 + 50
  · exact chunk_ok (V := 78735) (a := 68350) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 68400 + 50
  · exact chunk_ok (V := 78735) (a := 68400) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 68450 + 50
  · exact chunk_ok (V := 78735) (a := 68450) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 68500 + 50
  · exact chunk_ok (V := 78735) (a := 68500) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 68550 + 50
  · exact chunk_ok (V := 78735) (a := 68550) (c := 50) (K := 261) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 68600 + 50
  · exact chunk_ok (V := 78735) (a := 68600) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 68650 + 50
  · exact chunk_ok (V := 78735) (a := 68650) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 68700 + 50
  · exact chunk_ok (V := 78735) (a := 68700) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 68750 + 50
  · exact chunk_ok (V := 78735) (a := 68750) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 68800 + 50
  · exact chunk_ok (V := 78735) (a := 68800) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 68850 + 50
  · exact chunk_ok (V := 78735) (a := 68850) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 68900 + 50
  · exact chunk_ok (V := 78735) (a := 68900) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 68950 + 50
  · exact chunk_ok (V := 78735) (a := 68950) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 69000 + 50
  · exact chunk_ok (V := 78735) (a := 69000) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 69050 + 50
  · exact chunk_ok (V := 78735) (a := 69050) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 69100 + 50
  · exact chunk_ok (V := 78735) (a := 69100) (c := 50) (K := 262) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 69150 + 50
  · exact chunk_ok (V := 78735) (a := 69150) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 69200 + 50
  · exact chunk_ok (V := 78735) (a := 69200) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 69250 + 50
  · exact chunk_ok (V := 78735) (a := 69250) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 69300 + 50
  · exact chunk_ok (V := 78735) (a := 69300) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 69350 + 50
  · exact chunk_ok (V := 78735) (a := 69350) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 69400 + 50
  · exact chunk_ok (V := 78735) (a := 69400) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 69450 + 50
  · exact chunk_ok (V := 78735) (a := 69450) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 69500 + 50
  · exact chunk_ok (V := 78735) (a := 69500) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 69550 + 50
  · exact chunk_ok (V := 78735) (a := 69550) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 69600 + 50
  · exact chunk_ok (V := 78735) (a := 69600) (c := 50) (K := 263) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 69650 + 50
  · exact chunk_ok (V := 78735) (a := 69650) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 69700 + 50
  · exact chunk_ok (V := 78735) (a := 69700) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 69750 + 50
  · exact chunk_ok (V := 78735) (a := 69750) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 69800 + 50
  · exact chunk_ok (V := 78735) (a := 69800) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 69850 + 50
  · exact chunk_ok (V := 78735) (a := 69850) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 69900 + 50
  · exact chunk_ok (V := 78735) (a := 69900) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 69950 + 50
  · exact chunk_ok (V := 78735) (a := 69950) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 70000 + 50
  · exact chunk_ok (V := 78735) (a := 70000) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 70050 + 50
  · exact chunk_ok (V := 78735) (a := 70050) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 70100 + 50
  · exact chunk_ok (V := 78735) (a := 70100) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 70150 + 50
  · exact chunk_ok (V := 78735) (a := 70150) (c := 50) (K := 264) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 70200 + 50
  · exact chunk_ok (V := 78735) (a := 70200) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 70250 + 50
  · exact chunk_ok (V := 78735) (a := 70250) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 70300 + 50
  · exact chunk_ok (V := 78735) (a := 70300) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 70350 + 50
  · exact chunk_ok (V := 78735) (a := 70350) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 70400 + 50
  · exact chunk_ok (V := 78735) (a := 70400) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 70450 + 50
  · exact chunk_ok (V := 78735) (a := 70450) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 70500 + 50
  · exact chunk_ok (V := 78735) (a := 70500) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 70550 + 50
  · exact chunk_ok (V := 78735) (a := 70550) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 70600 + 50
  · exact chunk_ok (V := 78735) (a := 70600) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 70650 + 50
  · exact chunk_ok (V := 78735) (a := 70650) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 70700 + 50
  · exact chunk_ok (V := 78735) (a := 70700) (c := 50) (K := 265) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 70750 + 50
  · exact chunk_ok (V := 78735) (a := 70750) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 70800 + 50
  · exact chunk_ok (V := 78735) (a := 70800) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 70850 + 50
  · exact chunk_ok (V := 78735) (a := 70850) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 70900 + 50
  · exact chunk_ok (V := 78735) (a := 70900) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 70950 + 50
  · exact chunk_ok (V := 78735) (a := 70950) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 71000 + 50
  · exact chunk_ok (V := 78735) (a := 71000) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 71050 + 50
  · exact chunk_ok (V := 78735) (a := 71050) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 71100 + 50
  · exact chunk_ok (V := 78735) (a := 71100) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 71150 + 50
  · exact chunk_ok (V := 78735) (a := 71150) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 71200 + 50
  · exact chunk_ok (V := 78735) (a := 71200) (c := 50) (K := 266) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 71250 + 50
  · exact chunk_ok (V := 78735) (a := 71250) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 71300 + 50
  · exact chunk_ok (V := 78735) (a := 71300) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 71350 + 50
  · exact chunk_ok (V := 78735) (a := 71350) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 71400 + 50
  · exact chunk_ok (V := 78735) (a := 71400) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 71450 + 50
  · exact chunk_ok (V := 78735) (a := 71450) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 71500 + 50
  · exact chunk_ok (V := 78735) (a := 71500) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 71550 + 50
  · exact chunk_ok (V := 78735) (a := 71550) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 71600 + 50
  · exact chunk_ok (V := 78735) (a := 71600) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 71650 + 50
  · exact chunk_ok (V := 78735) (a := 71650) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 71700 + 50
  · exact chunk_ok (V := 78735) (a := 71700) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 71750 + 50
  · exact chunk_ok (V := 78735) (a := 71750) (c := 50) (K := 267) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 71800 + 50
  · exact chunk_ok (V := 78735) (a := 71800) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 71850 + 50
  · exact chunk_ok (V := 78735) (a := 71850) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 71900 + 50
  · exact chunk_ok (V := 78735) (a := 71900) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 71950 + 50
  · exact chunk_ok (V := 78735) (a := 71950) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 72000 + 50
  · exact chunk_ok (V := 78735) (a := 72000) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 72050 + 50
  · exact chunk_ok (V := 78735) (a := 72050) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 72100 + 50
  · exact chunk_ok (V := 78735) (a := 72100) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 72150 + 50
  · exact chunk_ok (V := 78735) (a := 72150) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 72200 + 50
  · exact chunk_ok (V := 78735) (a := 72200) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 72250 + 50
  · exact chunk_ok (V := 78735) (a := 72250) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 72300 + 50
  · exact chunk_ok (V := 78735) (a := 72300) (c := 50) (K := 268) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 72350 + 50
  · exact chunk_ok (V := 78735) (a := 72350) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 72400 + 50
  · exact chunk_ok (V := 78735) (a := 72400) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 72450 + 50
  · exact chunk_ok (V := 78735) (a := 72450) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 72500 + 50
  · exact chunk_ok (V := 78735) (a := 72500) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 72550 + 50
  · exact chunk_ok (V := 78735) (a := 72550) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 72600 + 50
  · exact chunk_ok (V := 78735) (a := 72600) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 72650 + 50
  · exact chunk_ok (V := 78735) (a := 72650) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 72700 + 50
  · exact chunk_ok (V := 78735) (a := 72700) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 72750 + 50
  · exact chunk_ok (V := 78735) (a := 72750) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 72800 + 50
  · exact chunk_ok (V := 78735) (a := 72800) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 72850 + 50
  · exact chunk_ok (V := 78735) (a := 72850) (c := 50) (K := 269) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 72900 + 50
  · exact chunk_ok (V := 78735) (a := 72900) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 72950 + 50
  · exact chunk_ok (V := 78735) (a := 72950) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 73000 + 50
  · exact chunk_ok (V := 78735) (a := 73000) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 73050 + 50
  · exact chunk_ok (V := 78735) (a := 73050) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 73100 + 50
  · exact chunk_ok (V := 78735) (a := 73100) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 73150 + 50
  · exact chunk_ok (V := 78735) (a := 73150) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 73200 + 50
  · exact chunk_ok (V := 78735) (a := 73200) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 73250 + 50
  · exact chunk_ok (V := 78735) (a := 73250) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 73300 + 50
  · exact chunk_ok (V := 78735) (a := 73300) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 73350 + 50
  · exact chunk_ok (V := 78735) (a := 73350) (c := 50) (K := 270) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 73400 + 50
  · exact chunk_ok (V := 78735) (a := 73400) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 73450 + 50
  · exact chunk_ok (V := 78735) (a := 73450) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 73500 + 50
  · exact chunk_ok (V := 78735) (a := 73500) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 73550 + 50
  · exact chunk_ok (V := 78735) (a := 73550) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 73600 + 50
  · exact chunk_ok (V := 78735) (a := 73600) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 73650 + 50
  · exact chunk_ok (V := 78735) (a := 73650) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 73700 + 50
  · exact chunk_ok (V := 78735) (a := 73700) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 73750 + 50
  · exact chunk_ok (V := 78735) (a := 73750) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 73800 + 50
  · exact chunk_ok (V := 78735) (a := 73800) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 73850 + 50
  · exact chunk_ok (V := 78735) (a := 73850) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 73900 + 50
  · exact chunk_ok (V := 78735) (a := 73900) (c := 50) (K := 271) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 73950 + 50
  · exact chunk_ok (V := 78735) (a := 73950) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 74000 + 50
  · exact chunk_ok (V := 78735) (a := 74000) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 74050 + 50
  · exact chunk_ok (V := 78735) (a := 74050) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 74100 + 50
  · exact chunk_ok (V := 78735) (a := 74100) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 74150 + 50
  · exact chunk_ok (V := 78735) (a := 74150) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 74200 + 50
  · exact chunk_ok (V := 78735) (a := 74200) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 74250 + 50
  · exact chunk_ok (V := 78735) (a := 74250) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 74300 + 50
  · exact chunk_ok (V := 78735) (a := 74300) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 74350 + 50
  · exact chunk_ok (V := 78735) (a := 74350) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 74400 + 50
  · exact chunk_ok (V := 78735) (a := 74400) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 74450 + 50
  · exact chunk_ok (V := 78735) (a := 74450) (c := 50) (K := 272) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 74500 + 50
  · exact chunk_ok (V := 78735) (a := 74500) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 74550 + 50
  · exact chunk_ok (V := 78735) (a := 74550) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 74600 + 50
  · exact chunk_ok (V := 78735) (a := 74600) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 74650 + 50
  · exact chunk_ok (V := 78735) (a := 74650) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 74700 + 50
  · exact chunk_ok (V := 78735) (a := 74700) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 74750 + 50
  · exact chunk_ok (V := 78735) (a := 74750) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 74800 + 50
  · exact chunk_ok (V := 78735) (a := 74800) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 74850 + 50
  · exact chunk_ok (V := 78735) (a := 74850) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 74900 + 50
  · exact chunk_ok (V := 78735) (a := 74900) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 74950) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[75000, 87500)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part6 (m : ℕ) (h0 : 0 < m) (hlo : 75000 ≤ m) (hhi : m < 87500) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 75000 + 50
  · exact chunk_ok (V := 78735) (a := 75000) (c := 50) (K := 273) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 75050 + 50
  · exact chunk_ok (V := 78735) (a := 75050) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 75100 + 50
  · exact chunk_ok (V := 78735) (a := 75100) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 75150 + 50
  · exact chunk_ok (V := 78735) (a := 75150) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 75200 + 50
  · exact chunk_ok (V := 78735) (a := 75200) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 75250 + 50
  · exact chunk_ok (V := 78735) (a := 75250) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 75300 + 50
  · exact chunk_ok (V := 78735) (a := 75300) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 75350 + 50
  · exact chunk_ok (V := 78735) (a := 75350) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 75400 + 50
  · exact chunk_ok (V := 78735) (a := 75400) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 75450 + 50
  · exact chunk_ok (V := 78735) (a := 75450) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 75500 + 50
  · exact chunk_ok (V := 78735) (a := 75500) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 75550 + 50
  · exact chunk_ok (V := 78735) (a := 75550) (c := 50) (K := 274) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 75600 + 50
  · exact chunk_ok (V := 78735) (a := 75600) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 75650 + 50
  · exact chunk_ok (V := 78735) (a := 75650) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 75700 + 50
  · exact chunk_ok (V := 78735) (a := 75700) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 75750 + 50
  · exact chunk_ok (V := 78735) (a := 75750) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 75800 + 50
  · exact chunk_ok (V := 78735) (a := 75800) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 75850 + 50
  · exact chunk_ok (V := 78735) (a := 75850) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 75900 + 50
  · exact chunk_ok (V := 78735) (a := 75900) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 75950 + 50
  · exact chunk_ok (V := 78735) (a := 75950) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 76000 + 50
  · exact chunk_ok (V := 78735) (a := 76000) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 76050 + 50
  · exact chunk_ok (V := 78735) (a := 76050) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 76100 + 50
  · exact chunk_ok (V := 78735) (a := 76100) (c := 50) (K := 275) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 76150 + 50
  · exact chunk_ok (V := 78735) (a := 76150) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 76200 + 50
  · exact chunk_ok (V := 78735) (a := 76200) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 76250 + 50
  · exact chunk_ok (V := 78735) (a := 76250) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 76300 + 50
  · exact chunk_ok (V := 78735) (a := 76300) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 76350 + 50
  · exact chunk_ok (V := 78735) (a := 76350) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 76400 + 50
  · exact chunk_ok (V := 78735) (a := 76400) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 76450 + 50
  · exact chunk_ok (V := 78735) (a := 76450) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 76500 + 50
  · exact chunk_ok (V := 78735) (a := 76500) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 76550 + 50
  · exact chunk_ok (V := 78735) (a := 76550) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 76600 + 50
  · exact chunk_ok (V := 78735) (a := 76600) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 76650 + 50
  · exact chunk_ok (V := 78735) (a := 76650) (c := 50) (K := 276) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 76700 + 50
  · exact chunk_ok (V := 78735) (a := 76700) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 76750 + 50
  · exact chunk_ok (V := 78735) (a := 76750) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 76800 + 50
  · exact chunk_ok (V := 78735) (a := 76800) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 76850 + 50
  · exact chunk_ok (V := 78735) (a := 76850) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 76900 + 50
  · exact chunk_ok (V := 78735) (a := 76900) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 76950 + 50
  · exact chunk_ok (V := 78735) (a := 76950) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 77000 + 50
  · exact chunk_ok (V := 78735) (a := 77000) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 77050 + 50
  · exact chunk_ok (V := 78735) (a := 77050) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 77100 + 50
  · exact chunk_ok (V := 78735) (a := 77100) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 77150 + 50
  · exact chunk_ok (V := 78735) (a := 77150) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 77200 + 50
  · exact chunk_ok (V := 78735) (a := 77200) (c := 50) (K := 277) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 77250 + 50
  · exact chunk_ok (V := 78735) (a := 77250) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 77300 + 50
  · exact chunk_ok (V := 78735) (a := 77300) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 77350 + 50
  · exact chunk_ok (V := 78735) (a := 77350) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 77400 + 50
  · exact chunk_ok (V := 78735) (a := 77400) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 77450 + 50
  · exact chunk_ok (V := 78735) (a := 77450) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 77500 + 50
  · exact chunk_ok (V := 78735) (a := 77500) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 77550 + 50
  · exact chunk_ok (V := 78735) (a := 77550) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 77600 + 50
  · exact chunk_ok (V := 78735) (a := 77600) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 77650 + 50
  · exact chunk_ok (V := 78735) (a := 77650) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 77700 + 50
  · exact chunk_ok (V := 78735) (a := 77700) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 77750 + 50
  · exact chunk_ok (V := 78735) (a := 77750) (c := 50) (K := 278) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 77800 + 50
  · exact chunk_ok (V := 78735) (a := 77800) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 77850 + 50
  · exact chunk_ok (V := 78735) (a := 77850) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 77900 + 50
  · exact chunk_ok (V := 78735) (a := 77900) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 77950 + 50
  · exact chunk_ok (V := 78735) (a := 77950) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 78000 + 50
  · exact chunk_ok (V := 78735) (a := 78000) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 78050 + 50
  · exact chunk_ok (V := 78735) (a := 78050) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 78100 + 50
  · exact chunk_ok (V := 78735) (a := 78100) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 78150 + 50
  · exact chunk_ok (V := 78735) (a := 78150) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 78200 + 50
  · exact chunk_ok (V := 78735) (a := 78200) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 78250 + 50
  · exact chunk_ok (V := 78735) (a := 78250) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 78300 + 50
  · exact chunk_ok (V := 78735) (a := 78300) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 78350 + 50
  · exact chunk_ok (V := 78735) (a := 78350) (c := 50) (K := 279) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 78400 + 50
  · exact chunk_ok (V := 78735) (a := 78400) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 78450 + 50
  · exact chunk_ok (V := 78735) (a := 78450) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 78500 + 50
  · exact chunk_ok (V := 78735) (a := 78500) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 78550 + 50
  · exact chunk_ok (V := 78735) (a := 78550) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 78600 + 50
  · exact chunk_ok (V := 78735) (a := 78600) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 78650 + 50
  · exact chunk_ok (V := 78735) (a := 78650) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 78700 + 50
  · exact chunk_ok (V := 78735) (a := 78700) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 78750 + 50
  · exact chunk_ok (V := 78735) (a := 78750) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 78800 + 50
  · exact chunk_ok (V := 78735) (a := 78800) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 78850 + 50
  · exact chunk_ok (V := 78735) (a := 78850) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 78900 + 50
  · exact chunk_ok (V := 78735) (a := 78900) (c := 50) (K := 280) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 78950 + 50
  · exact chunk_ok (V := 78735) (a := 78950) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 79000 + 50
  · exact chunk_ok (V := 78735) (a := 79000) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 79050 + 50
  · exact chunk_ok (V := 78735) (a := 79050) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 79100 + 50
  · exact chunk_ok (V := 78735) (a := 79100) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 79150 + 50
  · exact chunk_ok (V := 78735) (a := 79150) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 79200 + 50
  · exact chunk_ok (V := 78735) (a := 79200) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 79250 + 50
  · exact chunk_ok (V := 78735) (a := 79250) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 79300 + 50
  · exact chunk_ok (V := 78735) (a := 79300) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 79350 + 50
  · exact chunk_ok (V := 78735) (a := 79350) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 79400 + 50
  · exact chunk_ok (V := 78735) (a := 79400) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 79450 + 50
  · exact chunk_ok (V := 78735) (a := 79450) (c := 50) (K := 281) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 79500 + 50
  · exact chunk_ok (V := 78735) (a := 79500) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 79550 + 50
  · exact chunk_ok (V := 78735) (a := 79550) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 79600 + 50
  · exact chunk_ok (V := 78735) (a := 79600) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 79650 + 50
  · exact chunk_ok (V := 78735) (a := 79650) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 79700 + 50
  · exact chunk_ok (V := 78735) (a := 79700) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 79750 + 50
  · exact chunk_ok (V := 78735) (a := 79750) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 79800 + 50
  · exact chunk_ok (V := 78735) (a := 79800) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 79850 + 50
  · exact chunk_ok (V := 78735) (a := 79850) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 79900 + 50
  · exact chunk_ok (V := 78735) (a := 79900) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 79950 + 50
  · exact chunk_ok (V := 78735) (a := 79950) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 80000 + 50
  · exact chunk_ok (V := 78735) (a := 80000) (c := 50) (K := 282) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 80050 + 50
  · exact chunk_ok (V := 78735) (a := 80050) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 80100 + 50
  · exact chunk_ok (V := 78735) (a := 80100) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 80150 + 50
  · exact chunk_ok (V := 78735) (a := 80150) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 80200 + 50
  · exact chunk_ok (V := 78735) (a := 80200) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 80250 + 50
  · exact chunk_ok (V := 78735) (a := 80250) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 80300 + 50
  · exact chunk_ok (V := 78735) (a := 80300) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 80350 + 50
  · exact chunk_ok (V := 78735) (a := 80350) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 80400 + 50
  · exact chunk_ok (V := 78735) (a := 80400) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 80450 + 50
  · exact chunk_ok (V := 78735) (a := 80450) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 80500 + 50
  · exact chunk_ok (V := 78735) (a := 80500) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 80550 + 50
  · exact chunk_ok (V := 78735) (a := 80550) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 80600 + 50
  · exact chunk_ok (V := 78735) (a := 80600) (c := 50) (K := 283) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 80650 + 50
  · exact chunk_ok (V := 78735) (a := 80650) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 80700 + 50
  · exact chunk_ok (V := 78735) (a := 80700) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 80750 + 50
  · exact chunk_ok (V := 78735) (a := 80750) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 80800 + 50
  · exact chunk_ok (V := 78735) (a := 80800) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 80850 + 50
  · exact chunk_ok (V := 78735) (a := 80850) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 80900 + 50
  · exact chunk_ok (V := 78735) (a := 80900) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 80950 + 50
  · exact chunk_ok (V := 78735) (a := 80950) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 81000 + 50
  · exact chunk_ok (V := 78735) (a := 81000) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 81050 + 50
  · exact chunk_ok (V := 78735) (a := 81050) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 81100 + 50
  · exact chunk_ok (V := 78735) (a := 81100) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 81150 + 50
  · exact chunk_ok (V := 78735) (a := 81150) (c := 50) (K := 284) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 81200 + 50
  · exact chunk_ok (V := 78735) (a := 81200) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 81250 + 50
  · exact chunk_ok (V := 78735) (a := 81250) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 81300 + 50
  · exact chunk_ok (V := 78735) (a := 81300) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 81350 + 50
  · exact chunk_ok (V := 78735) (a := 81350) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 81400 + 50
  · exact chunk_ok (V := 78735) (a := 81400) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 81450 + 50
  · exact chunk_ok (V := 78735) (a := 81450) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 81500 + 50
  · exact chunk_ok (V := 78735) (a := 81500) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 81550 + 50
  · exact chunk_ok (V := 78735) (a := 81550) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 81600 + 50
  · exact chunk_ok (V := 78735) (a := 81600) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 81650 + 50
  · exact chunk_ok (V := 78735) (a := 81650) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 81700 + 50
  · exact chunk_ok (V := 78735) (a := 81700) (c := 50) (K := 285) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 81750 + 50
  · exact chunk_ok (V := 78735) (a := 81750) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 81800 + 50
  · exact chunk_ok (V := 78735) (a := 81800) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 81850 + 50
  · exact chunk_ok (V := 78735) (a := 81850) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 81900 + 50
  · exact chunk_ok (V := 78735) (a := 81900) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 81950 + 50
  · exact chunk_ok (V := 78735) (a := 81950) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 82000 + 50
  · exact chunk_ok (V := 78735) (a := 82000) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 82050 + 50
  · exact chunk_ok (V := 78735) (a := 82050) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 82100 + 50
  · exact chunk_ok (V := 78735) (a := 82100) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 82150 + 50
  · exact chunk_ok (V := 78735) (a := 82150) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 82200 + 50
  · exact chunk_ok (V := 78735) (a := 82200) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 82250 + 50
  · exact chunk_ok (V := 78735) (a := 82250) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 82300 + 50
  · exact chunk_ok (V := 78735) (a := 82300) (c := 50) (K := 286) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 82350 + 50
  · exact chunk_ok (V := 78735) (a := 82350) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 82400 + 50
  · exact chunk_ok (V := 78735) (a := 82400) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 82450 + 50
  · exact chunk_ok (V := 78735) (a := 82450) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 82500 + 50
  · exact chunk_ok (V := 78735) (a := 82500) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 82550 + 50
  · exact chunk_ok (V := 78735) (a := 82550) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 82600 + 50
  · exact chunk_ok (V := 78735) (a := 82600) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 82650 + 50
  · exact chunk_ok (V := 78735) (a := 82650) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 82700 + 50
  · exact chunk_ok (V := 78735) (a := 82700) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 82750 + 50
  · exact chunk_ok (V := 78735) (a := 82750) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 82800 + 50
  · exact chunk_ok (V := 78735) (a := 82800) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 82850 + 50
  · exact chunk_ok (V := 78735) (a := 82850) (c := 50) (K := 287) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 82900 + 50
  · exact chunk_ok (V := 78735) (a := 82900) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 82950 + 50
  · exact chunk_ok (V := 78735) (a := 82950) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 83000 + 50
  · exact chunk_ok (V := 78735) (a := 83000) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 83050 + 50
  · exact chunk_ok (V := 78735) (a := 83050) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 83100 + 50
  · exact chunk_ok (V := 78735) (a := 83100) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 83150 + 50
  · exact chunk_ok (V := 78735) (a := 83150) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 83200 + 50
  · exact chunk_ok (V := 78735) (a := 83200) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 83250 + 50
  · exact chunk_ok (V := 78735) (a := 83250) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 83300 + 50
  · exact chunk_ok (V := 78735) (a := 83300) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 83350 + 50
  · exact chunk_ok (V := 78735) (a := 83350) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 83400 + 50
  · exact chunk_ok (V := 78735) (a := 83400) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 83450 + 50
  · exact chunk_ok (V := 78735) (a := 83450) (c := 50) (K := 288) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 83500 + 50
  · exact chunk_ok (V := 78735) (a := 83500) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 83550 + 50
  · exact chunk_ok (V := 78735) (a := 83550) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 83600 + 50
  · exact chunk_ok (V := 78735) (a := 83600) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 83650 + 50
  · exact chunk_ok (V := 78735) (a := 83650) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 83700 + 50
  · exact chunk_ok (V := 78735) (a := 83700) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 83750 + 50
  · exact chunk_ok (V := 78735) (a := 83750) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 83800 + 50
  · exact chunk_ok (V := 78735) (a := 83800) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 83850 + 50
  · exact chunk_ok (V := 78735) (a := 83850) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 83900 + 50
  · exact chunk_ok (V := 78735) (a := 83900) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 83950 + 50
  · exact chunk_ok (V := 78735) (a := 83950) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 84000 + 50
  · exact chunk_ok (V := 78735) (a := 84000) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 84050 + 50
  · exact chunk_ok (V := 78735) (a := 84050) (c := 50) (K := 289) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 84100 + 50
  · exact chunk_ok (V := 78735) (a := 84100) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 84150 + 50
  · exact chunk_ok (V := 78735) (a := 84150) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 84200 + 50
  · exact chunk_ok (V := 78735) (a := 84200) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 84250 + 50
  · exact chunk_ok (V := 78735) (a := 84250) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 84300 + 50
  · exact chunk_ok (V := 78735) (a := 84300) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 84350 + 50
  · exact chunk_ok (V := 78735) (a := 84350) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 84400 + 50
  · exact chunk_ok (V := 78735) (a := 84400) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 84450 + 50
  · exact chunk_ok (V := 78735) (a := 84450) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 84500 + 50
  · exact chunk_ok (V := 78735) (a := 84500) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 84550 + 50
  · exact chunk_ok (V := 78735) (a := 84550) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 84600 + 50
  · exact chunk_ok (V := 78735) (a := 84600) (c := 50) (K := 290) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 84650 + 50
  · exact chunk_ok (V := 78735) (a := 84650) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 84700 + 50
  · exact chunk_ok (V := 78735) (a := 84700) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 84750 + 50
  · exact chunk_ok (V := 78735) (a := 84750) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 84800 + 50
  · exact chunk_ok (V := 78735) (a := 84800) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 84850 + 50
  · exact chunk_ok (V := 78735) (a := 84850) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 84900 + 50
  · exact chunk_ok (V := 78735) (a := 84900) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 84950 + 50
  · exact chunk_ok (V := 78735) (a := 84950) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 85000 + 50
  · exact chunk_ok (V := 78735) (a := 85000) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 85050 + 50
  · exact chunk_ok (V := 78735) (a := 85050) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 85100 + 50
  · exact chunk_ok (V := 78735) (a := 85100) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 85150 + 50
  · exact chunk_ok (V := 78735) (a := 85150) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 85200 + 50
  · exact chunk_ok (V := 78735) (a := 85200) (c := 50) (K := 291) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 85250 + 50
  · exact chunk_ok (V := 78735) (a := 85250) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 85300 + 50
  · exact chunk_ok (V := 78735) (a := 85300) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 85350 + 50
  · exact chunk_ok (V := 78735) (a := 85350) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 85400 + 50
  · exact chunk_ok (V := 78735) (a := 85400) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 85450 + 50
  · exact chunk_ok (V := 78735) (a := 85450) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 85500 + 50
  · exact chunk_ok (V := 78735) (a := 85500) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 85550 + 50
  · exact chunk_ok (V := 78735) (a := 85550) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 85600 + 50
  · exact chunk_ok (V := 78735) (a := 85600) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 85650 + 50
  · exact chunk_ok (V := 78735) (a := 85650) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 85700 + 50
  · exact chunk_ok (V := 78735) (a := 85700) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 85750 + 50
  · exact chunk_ok (V := 78735) (a := 85750) (c := 50) (K := 292) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 85800 + 50
  · exact chunk_ok (V := 78735) (a := 85800) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 85850 + 50
  · exact chunk_ok (V := 78735) (a := 85850) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 85900 + 50
  · exact chunk_ok (V := 78735) (a := 85900) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 85950 + 50
  · exact chunk_ok (V := 78735) (a := 85950) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 86000 + 50
  · exact chunk_ok (V := 78735) (a := 86000) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 86050 + 50
  · exact chunk_ok (V := 78735) (a := 86050) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 86100 + 50
  · exact chunk_ok (V := 78735) (a := 86100) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 86150 + 50
  · exact chunk_ok (V := 78735) (a := 86150) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 86200 + 50
  · exact chunk_ok (V := 78735) (a := 86200) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 86250 + 50
  · exact chunk_ok (V := 78735) (a := 86250) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 86300 + 50
  · exact chunk_ok (V := 78735) (a := 86300) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 86350 + 50
  · exact chunk_ok (V := 78735) (a := 86350) (c := 50) (K := 293) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 86400 + 50
  · exact chunk_ok (V := 78735) (a := 86400) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 86450 + 50
  · exact chunk_ok (V := 78735) (a := 86450) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 86500 + 50
  · exact chunk_ok (V := 78735) (a := 86500) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 86550 + 50
  · exact chunk_ok (V := 78735) (a := 86550) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 86600 + 50
  · exact chunk_ok (V := 78735) (a := 86600) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 86650 + 50
  · exact chunk_ok (V := 78735) (a := 86650) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 86700 + 50
  · exact chunk_ok (V := 78735) (a := 86700) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 86750 + 50
  · exact chunk_ok (V := 78735) (a := 86750) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 86800 + 50
  · exact chunk_ok (V := 78735) (a := 86800) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 86850 + 50
  · exact chunk_ok (V := 78735) (a := 86850) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 86900 + 50
  · exact chunk_ok (V := 78735) (a := 86900) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 86950 + 50
  · exact chunk_ok (V := 78735) (a := 86950) (c := 50) (K := 294) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 87000 + 50
  · exact chunk_ok (V := 78735) (a := 87000) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 87050 + 50
  · exact chunk_ok (V := 78735) (a := 87050) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 87100 + 50
  · exact chunk_ok (V := 78735) (a := 87100) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 87150 + 50
  · exact chunk_ok (V := 78735) (a := 87150) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 87200 + 50
  · exact chunk_ok (V := 78735) (a := 87200) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 87250 + 50
  · exact chunk_ok (V := 78735) (a := 87250) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 87300 + 50
  · exact chunk_ok (V := 78735) (a := 87300) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 87350 + 50
  · exact chunk_ok (V := 78735) (a := 87350) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 87400 + 50
  · exact chunk_ok (V := 78735) (a := 87400) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 87450) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

set_option maxHeartbeats 0 in
/-- `[87500, 99998)`, one kernel-evaluated chunk per branch, checked one after another. -/
theorem part7 (m : ℕ) (h0 : 0 < m) (hlo : 87500 ≤ m) (hhi : m < 99998) :
    digitProductSum m < 78735 := by
  by_cases g0 : m < 87500 + 50
  · exact chunk_ok (V := 78735) (a := 87500) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m hlo g0 h0
  by_cases g1 : m < 87550 + 50
  · exact chunk_ok (V := 78735) (a := 87550) (c := 50) (K := 295) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g0) g1 h0
  by_cases g2 : m < 87600 + 50
  · exact chunk_ok (V := 78735) (a := 87600) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g1) g2 h0
  by_cases g3 : m < 87650 + 50
  · exact chunk_ok (V := 78735) (a := 87650) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g2) g3 h0
  by_cases g4 : m < 87700 + 50
  · exact chunk_ok (V := 78735) (a := 87700) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g3) g4 h0
  by_cases g5 : m < 87750 + 50
  · exact chunk_ok (V := 78735) (a := 87750) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g4) g5 h0
  by_cases g6 : m < 87800 + 50
  · exact chunk_ok (V := 78735) (a := 87800) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g5) g6 h0
  by_cases g7 : m < 87850 + 50
  · exact chunk_ok (V := 78735) (a := 87850) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g6) g7 h0
  by_cases g8 : m < 87900 + 50
  · exact chunk_ok (V := 78735) (a := 87900) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g7) g8 h0
  by_cases g9 : m < 87950 + 50
  · exact chunk_ok (V := 78735) (a := 87950) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g8) g9 h0
  by_cases g10 : m < 88000 + 50
  · exact chunk_ok (V := 78735) (a := 88000) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g9) g10 h0
  by_cases g11 : m < 88050 + 50
  · exact chunk_ok (V := 78735) (a := 88050) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g10) g11 h0
  by_cases g12 : m < 88100 + 50
  · exact chunk_ok (V := 78735) (a := 88100) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g11) g12 h0
  by_cases g13 : m < 88150 + 50
  · exact chunk_ok (V := 78735) (a := 88150) (c := 50) (K := 296) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g12) g13 h0
  by_cases g14 : m < 88200 + 50
  · exact chunk_ok (V := 78735) (a := 88200) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g13) g14 h0
  by_cases g15 : m < 88250 + 50
  · exact chunk_ok (V := 78735) (a := 88250) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g14) g15 h0
  by_cases g16 : m < 88300 + 50
  · exact chunk_ok (V := 78735) (a := 88300) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g15) g16 h0
  by_cases g17 : m < 88350 + 50
  · exact chunk_ok (V := 78735) (a := 88350) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g16) g17 h0
  by_cases g18 : m < 88400 + 50
  · exact chunk_ok (V := 78735) (a := 88400) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g17) g18 h0
  by_cases g19 : m < 88450 + 50
  · exact chunk_ok (V := 78735) (a := 88450) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g18) g19 h0
  by_cases g20 : m < 88500 + 50
  · exact chunk_ok (V := 78735) (a := 88500) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g19) g20 h0
  by_cases g21 : m < 88550 + 50
  · exact chunk_ok (V := 78735) (a := 88550) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g20) g21 h0
  by_cases g22 : m < 88600 + 50
  · exact chunk_ok (V := 78735) (a := 88600) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g21) g22 h0
  by_cases g23 : m < 88650 + 50
  · exact chunk_ok (V := 78735) (a := 88650) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g22) g23 h0
  by_cases g24 : m < 88700 + 50
  · exact chunk_ok (V := 78735) (a := 88700) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g23) g24 h0
  by_cases g25 : m < 88750 + 50
  · exact chunk_ok (V := 78735) (a := 88750) (c := 50) (K := 297) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g24) g25 h0
  by_cases g26 : m < 88800 + 50
  · exact chunk_ok (V := 78735) (a := 88800) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g25) g26 h0
  by_cases g27 : m < 88850 + 50
  · exact chunk_ok (V := 78735) (a := 88850) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g26) g27 h0
  by_cases g28 : m < 88900 + 50
  · exact chunk_ok (V := 78735) (a := 88900) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g27) g28 h0
  by_cases g29 : m < 88950 + 50
  · exact chunk_ok (V := 78735) (a := 88950) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g28) g29 h0
  by_cases g30 : m < 89000 + 50
  · exact chunk_ok (V := 78735) (a := 89000) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g29) g30 h0
  by_cases g31 : m < 89050 + 50
  · exact chunk_ok (V := 78735) (a := 89050) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g30) g31 h0
  by_cases g32 : m < 89100 + 50
  · exact chunk_ok (V := 78735) (a := 89100) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g31) g32 h0
  by_cases g33 : m < 89150 + 50
  · exact chunk_ok (V := 78735) (a := 89150) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g32) g33 h0
  by_cases g34 : m < 89200 + 50
  · exact chunk_ok (V := 78735) (a := 89200) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g33) g34 h0
  by_cases g35 : m < 89250 + 50
  · exact chunk_ok (V := 78735) (a := 89250) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g34) g35 h0
  by_cases g36 : m < 89300 + 50
  · exact chunk_ok (V := 78735) (a := 89300) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g35) g36 h0
  by_cases g37 : m < 89350 + 50
  · exact chunk_ok (V := 78735) (a := 89350) (c := 50) (K := 298) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g36) g37 h0
  by_cases g38 : m < 89400 + 50
  · exact chunk_ok (V := 78735) (a := 89400) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g37) g38 h0
  by_cases g39 : m < 89450 + 50
  · exact chunk_ok (V := 78735) (a := 89450) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g38) g39 h0
  by_cases g40 : m < 89500 + 50
  · exact chunk_ok (V := 78735) (a := 89500) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g39) g40 h0
  by_cases g41 : m < 89550 + 50
  · exact chunk_ok (V := 78735) (a := 89550) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g40) g41 h0
  by_cases g42 : m < 89600 + 50
  · exact chunk_ok (V := 78735) (a := 89600) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g41) g42 h0
  by_cases g43 : m < 89650 + 50
  · exact chunk_ok (V := 78735) (a := 89650) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g42) g43 h0
  by_cases g44 : m < 89700 + 50
  · exact chunk_ok (V := 78735) (a := 89700) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g43) g44 h0
  by_cases g45 : m < 89750 + 50
  · exact chunk_ok (V := 78735) (a := 89750) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g44) g45 h0
  by_cases g46 : m < 89800 + 50
  · exact chunk_ok (V := 78735) (a := 89800) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g45) g46 h0
  by_cases g47 : m < 89850 + 50
  · exact chunk_ok (V := 78735) (a := 89850) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g46) g47 h0
  by_cases g48 : m < 89900 + 50
  · exact chunk_ok (V := 78735) (a := 89900) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g47) g48 h0
  by_cases g49 : m < 89950 + 50
  · exact chunk_ok (V := 78735) (a := 89950) (c := 50) (K := 299) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g48) g49 h0
  by_cases g50 : m < 90000 + 50
  · exact chunk_ok (V := 78735) (a := 90000) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g49) g50 h0
  by_cases g51 : m < 90050 + 50
  · exact chunk_ok (V := 78735) (a := 90050) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g50) g51 h0
  by_cases g52 : m < 90100 + 50
  · exact chunk_ok (V := 78735) (a := 90100) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g51) g52 h0
  by_cases g53 : m < 90150 + 50
  · exact chunk_ok (V := 78735) (a := 90150) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g52) g53 h0
  by_cases g54 : m < 90200 + 50
  · exact chunk_ok (V := 78735) (a := 90200) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g53) g54 h0
  by_cases g55 : m < 90250 + 50
  · exact chunk_ok (V := 78735) (a := 90250) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g54) g55 h0
  by_cases g56 : m < 90300 + 50
  · exact chunk_ok (V := 78735) (a := 90300) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g55) g56 h0
  by_cases g57 : m < 90350 + 50
  · exact chunk_ok (V := 78735) (a := 90350) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g56) g57 h0
  by_cases g58 : m < 90400 + 50
  · exact chunk_ok (V := 78735) (a := 90400) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g57) g58 h0
  by_cases g59 : m < 90450 + 50
  · exact chunk_ok (V := 78735) (a := 90450) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g58) g59 h0
  by_cases g60 : m < 90500 + 50
  · exact chunk_ok (V := 78735) (a := 90500) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g59) g60 h0
  by_cases g61 : m < 90550 + 50
  · exact chunk_ok (V := 78735) (a := 90550) (c := 50) (K := 300) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g60) g61 h0
  by_cases g62 : m < 90600 + 50
  · exact chunk_ok (V := 78735) (a := 90600) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g61) g62 h0
  by_cases g63 : m < 90650 + 50
  · exact chunk_ok (V := 78735) (a := 90650) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g62) g63 h0
  by_cases g64 : m < 90700 + 50
  · exact chunk_ok (V := 78735) (a := 90700) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g63) g64 h0
  by_cases g65 : m < 90750 + 50
  · exact chunk_ok (V := 78735) (a := 90750) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g64) g65 h0
  by_cases g66 : m < 90800 + 50
  · exact chunk_ok (V := 78735) (a := 90800) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g65) g66 h0
  by_cases g67 : m < 90850 + 50
  · exact chunk_ok (V := 78735) (a := 90850) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g66) g67 h0
  by_cases g68 : m < 90900 + 50
  · exact chunk_ok (V := 78735) (a := 90900) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g67) g68 h0
  by_cases g69 : m < 90950 + 50
  · exact chunk_ok (V := 78735) (a := 90950) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g68) g69 h0
  by_cases g70 : m < 91000 + 50
  · exact chunk_ok (V := 78735) (a := 91000) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g69) g70 h0
  by_cases g71 : m < 91050 + 50
  · exact chunk_ok (V := 78735) (a := 91050) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g70) g71 h0
  by_cases g72 : m < 91100 + 50
  · exact chunk_ok (V := 78735) (a := 91100) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g71) g72 h0
  by_cases g73 : m < 91150 + 50
  · exact chunk_ok (V := 78735) (a := 91150) (c := 50) (K := 301) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g72) g73 h0
  by_cases g74 : m < 91200 + 50
  · exact chunk_ok (V := 78735) (a := 91200) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g73) g74 h0
  by_cases g75 : m < 91250 + 50
  · exact chunk_ok (V := 78735) (a := 91250) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g74) g75 h0
  by_cases g76 : m < 91300 + 50
  · exact chunk_ok (V := 78735) (a := 91300) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g75) g76 h0
  by_cases g77 : m < 91350 + 50
  · exact chunk_ok (V := 78735) (a := 91350) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g76) g77 h0
  by_cases g78 : m < 91400 + 50
  · exact chunk_ok (V := 78735) (a := 91400) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g77) g78 h0
  by_cases g79 : m < 91450 + 50
  · exact chunk_ok (V := 78735) (a := 91450) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g78) g79 h0
  by_cases g80 : m < 91500 + 50
  · exact chunk_ok (V := 78735) (a := 91500) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g79) g80 h0
  by_cases g81 : m < 91550 + 50
  · exact chunk_ok (V := 78735) (a := 91550) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g80) g81 h0
  by_cases g82 : m < 91600 + 50
  · exact chunk_ok (V := 78735) (a := 91600) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g81) g82 h0
  by_cases g83 : m < 91650 + 50
  · exact chunk_ok (V := 78735) (a := 91650) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g82) g83 h0
  by_cases g84 : m < 91700 + 50
  · exact chunk_ok (V := 78735) (a := 91700) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g83) g84 h0
  by_cases g85 : m < 91750 + 50
  · exact chunk_ok (V := 78735) (a := 91750) (c := 50) (K := 302) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g84) g85 h0
  by_cases g86 : m < 91800 + 50
  · exact chunk_ok (V := 78735) (a := 91800) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g85) g86 h0
  by_cases g87 : m < 91850 + 50
  · exact chunk_ok (V := 78735) (a := 91850) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g86) g87 h0
  by_cases g88 : m < 91900 + 50
  · exact chunk_ok (V := 78735) (a := 91900) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g87) g88 h0
  by_cases g89 : m < 91950 + 50
  · exact chunk_ok (V := 78735) (a := 91950) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g88) g89 h0
  by_cases g90 : m < 92000 + 50
  · exact chunk_ok (V := 78735) (a := 92000) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g89) g90 h0
  by_cases g91 : m < 92050 + 50
  · exact chunk_ok (V := 78735) (a := 92050) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g90) g91 h0
  by_cases g92 : m < 92100 + 50
  · exact chunk_ok (V := 78735) (a := 92100) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g91) g92 h0
  by_cases g93 : m < 92150 + 50
  · exact chunk_ok (V := 78735) (a := 92150) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g92) g93 h0
  by_cases g94 : m < 92200 + 50
  · exact chunk_ok (V := 78735) (a := 92200) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g93) g94 h0
  by_cases g95 : m < 92250 + 50
  · exact chunk_ok (V := 78735) (a := 92250) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g94) g95 h0
  by_cases g96 : m < 92300 + 50
  · exact chunk_ok (V := 78735) (a := 92300) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g95) g96 h0
  by_cases g97 : m < 92350 + 50
  · exact chunk_ok (V := 78735) (a := 92350) (c := 50) (K := 303) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g96) g97 h0
  by_cases g98 : m < 92400 + 50
  · exact chunk_ok (V := 78735) (a := 92400) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g97) g98 h0
  by_cases g99 : m < 92450 + 50
  · exact chunk_ok (V := 78735) (a := 92450) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g98) g99 h0
  by_cases g100 : m < 92500 + 50
  · exact chunk_ok (V := 78735) (a := 92500) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g99) g100 h0
  by_cases g101 : m < 92550 + 50
  · exact chunk_ok (V := 78735) (a := 92550) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g100) g101 h0
  by_cases g102 : m < 92600 + 50
  · exact chunk_ok (V := 78735) (a := 92600) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g101) g102 h0
  by_cases g103 : m < 92650 + 50
  · exact chunk_ok (V := 78735) (a := 92650) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g102) g103 h0
  by_cases g104 : m < 92700 + 50
  · exact chunk_ok (V := 78735) (a := 92700) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g103) g104 h0
  by_cases g105 : m < 92750 + 50
  · exact chunk_ok (V := 78735) (a := 92750) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g104) g105 h0
  by_cases g106 : m < 92800 + 50
  · exact chunk_ok (V := 78735) (a := 92800) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g105) g106 h0
  by_cases g107 : m < 92850 + 50
  · exact chunk_ok (V := 78735) (a := 92850) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g106) g107 h0
  by_cases g108 : m < 92900 + 50
  · exact chunk_ok (V := 78735) (a := 92900) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g107) g108 h0
  by_cases g109 : m < 92950 + 50
  · exact chunk_ok (V := 78735) (a := 92950) (c := 50) (K := 304) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g108) g109 h0
  by_cases g110 : m < 93000 + 50
  · exact chunk_ok (V := 78735) (a := 93000) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g109) g110 h0
  by_cases g111 : m < 93050 + 50
  · exact chunk_ok (V := 78735) (a := 93050) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g110) g111 h0
  by_cases g112 : m < 93100 + 50
  · exact chunk_ok (V := 78735) (a := 93100) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g111) g112 h0
  by_cases g113 : m < 93150 + 50
  · exact chunk_ok (V := 78735) (a := 93150) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g112) g113 h0
  by_cases g114 : m < 93200 + 50
  · exact chunk_ok (V := 78735) (a := 93200) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g113) g114 h0
  by_cases g115 : m < 93250 + 50
  · exact chunk_ok (V := 78735) (a := 93250) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g114) g115 h0
  by_cases g116 : m < 93300 + 50
  · exact chunk_ok (V := 78735) (a := 93300) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g115) g116 h0
  by_cases g117 : m < 93350 + 50
  · exact chunk_ok (V := 78735) (a := 93350) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g116) g117 h0
  by_cases g118 : m < 93400 + 50
  · exact chunk_ok (V := 78735) (a := 93400) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g117) g118 h0
  by_cases g119 : m < 93450 + 50
  · exact chunk_ok (V := 78735) (a := 93450) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g118) g119 h0
  by_cases g120 : m < 93500 + 50
  · exact chunk_ok (V := 78735) (a := 93500) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g119) g120 h0
  by_cases g121 : m < 93550 + 50
  · exact chunk_ok (V := 78735) (a := 93550) (c := 50) (K := 305) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g120) g121 h0
  by_cases g122 : m < 93600 + 50
  · exact chunk_ok (V := 78735) (a := 93600) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g121) g122 h0
  by_cases g123 : m < 93650 + 50
  · exact chunk_ok (V := 78735) (a := 93650) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g122) g123 h0
  by_cases g124 : m < 93700 + 50
  · exact chunk_ok (V := 78735) (a := 93700) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g123) g124 h0
  by_cases g125 : m < 93750 + 50
  · exact chunk_ok (V := 78735) (a := 93750) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g124) g125 h0
  by_cases g126 : m < 93800 + 50
  · exact chunk_ok (V := 78735) (a := 93800) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g125) g126 h0
  by_cases g127 : m < 93850 + 50
  · exact chunk_ok (V := 78735) (a := 93850) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g126) g127 h0
  by_cases g128 : m < 93900 + 50
  · exact chunk_ok (V := 78735) (a := 93900) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g127) g128 h0
  by_cases g129 : m < 93950 + 50
  · exact chunk_ok (V := 78735) (a := 93950) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g128) g129 h0
  by_cases g130 : m < 94000 + 50
  · exact chunk_ok (V := 78735) (a := 94000) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g129) g130 h0
  by_cases g131 : m < 94050 + 50
  · exact chunk_ok (V := 78735) (a := 94050) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g130) g131 h0
  by_cases g132 : m < 94100 + 50
  · exact chunk_ok (V := 78735) (a := 94100) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g131) g132 h0
  by_cases g133 : m < 94150 + 50
  · exact chunk_ok (V := 78735) (a := 94150) (c := 50) (K := 306) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g132) g133 h0
  by_cases g134 : m < 94200 + 50
  · exact chunk_ok (V := 78735) (a := 94200) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g133) g134 h0
  by_cases g135 : m < 94250 + 50
  · exact chunk_ok (V := 78735) (a := 94250) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g134) g135 h0
  by_cases g136 : m < 94300 + 50
  · exact chunk_ok (V := 78735) (a := 94300) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g135) g136 h0
  by_cases g137 : m < 94350 + 50
  · exact chunk_ok (V := 78735) (a := 94350) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g136) g137 h0
  by_cases g138 : m < 94400 + 50
  · exact chunk_ok (V := 78735) (a := 94400) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g137) g138 h0
  by_cases g139 : m < 94450 + 50
  · exact chunk_ok (V := 78735) (a := 94450) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g138) g139 h0
  by_cases g140 : m < 94500 + 50
  · exact chunk_ok (V := 78735) (a := 94500) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g139) g140 h0
  by_cases g141 : m < 94550 + 50
  · exact chunk_ok (V := 78735) (a := 94550) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g140) g141 h0
  by_cases g142 : m < 94600 + 50
  · exact chunk_ok (V := 78735) (a := 94600) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g141) g142 h0
  by_cases g143 : m < 94650 + 50
  · exact chunk_ok (V := 78735) (a := 94650) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g142) g143 h0
  by_cases g144 : m < 94700 + 50
  · exact chunk_ok (V := 78735) (a := 94700) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g143) g144 h0
  by_cases g145 : m < 94750 + 50
  · exact chunk_ok (V := 78735) (a := 94750) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g144) g145 h0
  by_cases g146 : m < 94800 + 50
  · exact chunk_ok (V := 78735) (a := 94800) (c := 50) (K := 307) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g145) g146 h0
  by_cases g147 : m < 94850 + 50
  · exact chunk_ok (V := 78735) (a := 94850) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g146) g147 h0
  by_cases g148 : m < 94900 + 50
  · exact chunk_ok (V := 78735) (a := 94900) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g147) g148 h0
  by_cases g149 : m < 94950 + 50
  · exact chunk_ok (V := 78735) (a := 94950) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g148) g149 h0
  by_cases g150 : m < 95000 + 50
  · exact chunk_ok (V := 78735) (a := 95000) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g149) g150 h0
  by_cases g151 : m < 95050 + 50
  · exact chunk_ok (V := 78735) (a := 95050) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g150) g151 h0
  by_cases g152 : m < 95100 + 50
  · exact chunk_ok (V := 78735) (a := 95100) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g151) g152 h0
  by_cases g153 : m < 95150 + 50
  · exact chunk_ok (V := 78735) (a := 95150) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g152) g153 h0
  by_cases g154 : m < 95200 + 50
  · exact chunk_ok (V := 78735) (a := 95200) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g153) g154 h0
  by_cases g155 : m < 95250 + 50
  · exact chunk_ok (V := 78735) (a := 95250) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g154) g155 h0
  by_cases g156 : m < 95300 + 50
  · exact chunk_ok (V := 78735) (a := 95300) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g155) g156 h0
  by_cases g157 : m < 95350 + 50
  · exact chunk_ok (V := 78735) (a := 95350) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g156) g157 h0
  by_cases g158 : m < 95400 + 50
  · exact chunk_ok (V := 78735) (a := 95400) (c := 50) (K := 308) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g157) g158 h0
  by_cases g159 : m < 95450 + 50
  · exact chunk_ok (V := 78735) (a := 95450) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g158) g159 h0
  by_cases g160 : m < 95500 + 50
  · exact chunk_ok (V := 78735) (a := 95500) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g159) g160 h0
  by_cases g161 : m < 95550 + 50
  · exact chunk_ok (V := 78735) (a := 95550) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g160) g161 h0
  by_cases g162 : m < 95600 + 50
  · exact chunk_ok (V := 78735) (a := 95600) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g161) g162 h0
  by_cases g163 : m < 95650 + 50
  · exact chunk_ok (V := 78735) (a := 95650) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g162) g163 h0
  by_cases g164 : m < 95700 + 50
  · exact chunk_ok (V := 78735) (a := 95700) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g163) g164 h0
  by_cases g165 : m < 95750 + 50
  · exact chunk_ok (V := 78735) (a := 95750) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g164) g165 h0
  by_cases g166 : m < 95800 + 50
  · exact chunk_ok (V := 78735) (a := 95800) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g165) g166 h0
  by_cases g167 : m < 95850 + 50
  · exact chunk_ok (V := 78735) (a := 95850) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g166) g167 h0
  by_cases g168 : m < 95900 + 50
  · exact chunk_ok (V := 78735) (a := 95900) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g167) g168 h0
  by_cases g169 : m < 95950 + 50
  · exact chunk_ok (V := 78735) (a := 95950) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g168) g169 h0
  by_cases g170 : m < 96000 + 50
  · exact chunk_ok (V := 78735) (a := 96000) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g169) g170 h0
  by_cases g171 : m < 96050 + 50
  · exact chunk_ok (V := 78735) (a := 96050) (c := 50) (K := 309) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g170) g171 h0
  by_cases g172 : m < 96100 + 50
  · exact chunk_ok (V := 78735) (a := 96100) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g171) g172 h0
  by_cases g173 : m < 96150 + 50
  · exact chunk_ok (V := 78735) (a := 96150) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g172) g173 h0
  by_cases g174 : m < 96200 + 50
  · exact chunk_ok (V := 78735) (a := 96200) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g173) g174 h0
  by_cases g175 : m < 96250 + 50
  · exact chunk_ok (V := 78735) (a := 96250) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g174) g175 h0
  by_cases g176 : m < 96300 + 50
  · exact chunk_ok (V := 78735) (a := 96300) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g175) g176 h0
  by_cases g177 : m < 96350 + 50
  · exact chunk_ok (V := 78735) (a := 96350) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g176) g177 h0
  by_cases g178 : m < 96400 + 50
  · exact chunk_ok (V := 78735) (a := 96400) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g177) g178 h0
  by_cases g179 : m < 96450 + 50
  · exact chunk_ok (V := 78735) (a := 96450) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g178) g179 h0
  by_cases g180 : m < 96500 + 50
  · exact chunk_ok (V := 78735) (a := 96500) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g179) g180 h0
  by_cases g181 : m < 96550 + 50
  · exact chunk_ok (V := 78735) (a := 96550) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g180) g181 h0
  by_cases g182 : m < 96600 + 50
  · exact chunk_ok (V := 78735) (a := 96600) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g181) g182 h0
  by_cases g183 : m < 96650 + 50
  · exact chunk_ok (V := 78735) (a := 96650) (c := 50) (K := 310) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g182) g183 h0
  by_cases g184 : m < 96700 + 50
  · exact chunk_ok (V := 78735) (a := 96700) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g183) g184 h0
  by_cases g185 : m < 96750 + 50
  · exact chunk_ok (V := 78735) (a := 96750) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g184) g185 h0
  by_cases g186 : m < 96800 + 50
  · exact chunk_ok (V := 78735) (a := 96800) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g185) g186 h0
  by_cases g187 : m < 96850 + 50
  · exact chunk_ok (V := 78735) (a := 96850) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g186) g187 h0
  by_cases g188 : m < 96900 + 50
  · exact chunk_ok (V := 78735) (a := 96900) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g187) g188 h0
  by_cases g189 : m < 96950 + 50
  · exact chunk_ok (V := 78735) (a := 96950) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g188) g189 h0
  by_cases g190 : m < 97000 + 50
  · exact chunk_ok (V := 78735) (a := 97000) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g189) g190 h0
  by_cases g191 : m < 97050 + 50
  · exact chunk_ok (V := 78735) (a := 97050) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g190) g191 h0
  by_cases g192 : m < 97100 + 50
  · exact chunk_ok (V := 78735) (a := 97100) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g191) g192 h0
  by_cases g193 : m < 97150 + 50
  · exact chunk_ok (V := 78735) (a := 97150) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g192) g193 h0
  by_cases g194 : m < 97200 + 50
  · exact chunk_ok (V := 78735) (a := 97200) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g193) g194 h0
  by_cases g195 : m < 97250 + 50
  · exact chunk_ok (V := 78735) (a := 97250) (c := 50) (K := 311) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g194) g195 h0
  by_cases g196 : m < 97300 + 50
  · exact chunk_ok (V := 78735) (a := 97300) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g195) g196 h0
  by_cases g197 : m < 97350 + 50
  · exact chunk_ok (V := 78735) (a := 97350) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g196) g197 h0
  by_cases g198 : m < 97400 + 50
  · exact chunk_ok (V := 78735) (a := 97400) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g197) g198 h0
  by_cases g199 : m < 97450 + 50
  · exact chunk_ok (V := 78735) (a := 97450) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g198) g199 h0
  by_cases g200 : m < 97500 + 50
  · exact chunk_ok (V := 78735) (a := 97500) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g199) g200 h0
  by_cases g201 : m < 97550 + 50
  · exact chunk_ok (V := 78735) (a := 97550) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g200) g201 h0
  by_cases g202 : m < 97600 + 50
  · exact chunk_ok (V := 78735) (a := 97600) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g201) g202 h0
  by_cases g203 : m < 97650 + 50
  · exact chunk_ok (V := 78735) (a := 97650) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g202) g203 h0
  by_cases g204 : m < 97700 + 50
  · exact chunk_ok (V := 78735) (a := 97700) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g203) g204 h0
  by_cases g205 : m < 97750 + 50
  · exact chunk_ok (V := 78735) (a := 97750) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g204) g205 h0
  by_cases g206 : m < 97800 + 50
  · exact chunk_ok (V := 78735) (a := 97800) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g205) g206 h0
  by_cases g207 : m < 97850 + 50
  · exact chunk_ok (V := 78735) (a := 97850) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g206) g207 h0
  by_cases g208 : m < 97900 + 50
  · exact chunk_ok (V := 78735) (a := 97900) (c := 50) (K := 312) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g207) g208 h0
  by_cases g209 : m < 97950 + 50
  · exact chunk_ok (V := 78735) (a := 97950) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g208) g209 h0
  by_cases g210 : m < 98000 + 50
  · exact chunk_ok (V := 78735) (a := 98000) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g209) g210 h0
  by_cases g211 : m < 98050 + 50
  · exact chunk_ok (V := 78735) (a := 98050) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g210) g211 h0
  by_cases g212 : m < 98100 + 50
  · exact chunk_ok (V := 78735) (a := 98100) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g211) g212 h0
  by_cases g213 : m < 98150 + 50
  · exact chunk_ok (V := 78735) (a := 98150) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g212) g213 h0
  by_cases g214 : m < 98200 + 50
  · exact chunk_ok (V := 78735) (a := 98200) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g213) g214 h0
  by_cases g215 : m < 98250 + 50
  · exact chunk_ok (V := 78735) (a := 98250) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g214) g215 h0
  by_cases g216 : m < 98300 + 50
  · exact chunk_ok (V := 78735) (a := 98300) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g215) g216 h0
  by_cases g217 : m < 98350 + 50
  · exact chunk_ok (V := 78735) (a := 98350) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g216) g217 h0
  by_cases g218 : m < 98400 + 50
  · exact chunk_ok (V := 78735) (a := 98400) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g217) g218 h0
  by_cases g219 : m < 98450 + 50
  · exact chunk_ok (V := 78735) (a := 98450) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g218) g219 h0
  by_cases g220 : m < 98500 + 50
  · exact chunk_ok (V := 78735) (a := 98500) (c := 50) (K := 313) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g219) g220 h0
  by_cases g221 : m < 98550 + 50
  · exact chunk_ok (V := 78735) (a := 98550) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g220) g221 h0
  by_cases g222 : m < 98600 + 50
  · exact chunk_ok (V := 78735) (a := 98600) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g221) g222 h0
  by_cases g223 : m < 98650 + 50
  · exact chunk_ok (V := 78735) (a := 98650) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g222) g223 h0
  by_cases g224 : m < 98700 + 50
  · exact chunk_ok (V := 78735) (a := 98700) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g223) g224 h0
  by_cases g225 : m < 98750 + 50
  · exact chunk_ok (V := 78735) (a := 98750) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g224) g225 h0
  by_cases g226 : m < 98800 + 50
  · exact chunk_ok (V := 78735) (a := 98800) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g225) g226 h0
  by_cases g227 : m < 98850 + 50
  · exact chunk_ok (V := 78735) (a := 98850) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g226) g227 h0
  by_cases g228 : m < 98900 + 50
  · exact chunk_ok (V := 78735) (a := 98900) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g227) g228 h0
  by_cases g229 : m < 98950 + 50
  · exact chunk_ok (V := 78735) (a := 98950) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g228) g229 h0
  by_cases g230 : m < 99000 + 50
  · exact chunk_ok (V := 78735) (a := 99000) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g229) g230 h0
  by_cases g231 : m < 99050 + 50
  · exact chunk_ok (V := 78735) (a := 99050) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g230) g231 h0
  by_cases g232 : m < 99100 + 50
  · exact chunk_ok (V := 78735) (a := 99100) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g231) g232 h0
  by_cases g233 : m < 99150 + 50
  · exact chunk_ok (V := 78735) (a := 99150) (c := 50) (K := 314) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g232) g233 h0
  by_cases g234 : m < 99200 + 50
  · exact chunk_ok (V := 78735) (a := 99200) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g233) g234 h0
  by_cases g235 : m < 99250 + 50
  · exact chunk_ok (V := 78735) (a := 99250) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g234) g235 h0
  by_cases g236 : m < 99300 + 50
  · exact chunk_ok (V := 78735) (a := 99300) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g235) g236 h0
  by_cases g237 : m < 99350 + 50
  · exact chunk_ok (V := 78735) (a := 99350) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g236) g237 h0
  by_cases g238 : m < 99400 + 50
  · exact chunk_ok (V := 78735) (a := 99400) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g237) g238 h0
  by_cases g239 : m < 99450 + 50
  · exact chunk_ok (V := 78735) (a := 99450) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g238) g239 h0
  by_cases g240 : m < 99500 + 50
  · exact chunk_ok (V := 78735) (a := 99500) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g239) g240 h0
  by_cases g241 : m < 99550 + 50
  · exact chunk_ok (V := 78735) (a := 99550) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g240) g241 h0
  by_cases g242 : m < 99600 + 50
  · exact chunk_ok (V := 78735) (a := 99600) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g241) g242 h0
  by_cases g243 : m < 99650 + 50
  · exact chunk_ok (V := 78735) (a := 99650) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g242) g243 h0
  by_cases g244 : m < 99700 + 50
  · exact chunk_ok (V := 78735) (a := 99700) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g243) g244 h0
  by_cases g245 : m < 99750 + 50
  · exact chunk_ok (V := 78735) (a := 99750) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g244) g245 h0
  by_cases g246 : m < 99800 + 50
  · exact chunk_ok (V := 78735) (a := 99800) (c := 50) (K := 315) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g245) g246 h0
  by_cases g247 : m < 99850 + 50
  · exact chunk_ok (V := 78735) (a := 99850) (c := 50) (K := 316) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g246) g247 h0
  by_cases g248 : m < 99900 + 50
  · exact chunk_ok (V := 78735) (a := 99900) (c := 50) (K := 316) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g247) g248 h0
  exact chunk_ok (V := 78735) (a := 99950) (c := 48) (K := 316) (by decide +kernel) (Nat.le_of_ble_eq_true rfl) m (Nat.le_of_not_lt g248) (lt_of_lt_of_eq hhi (by norm_num)) h0

theorem below_99998 (m : ℕ) (h0 : 0 < m) (hm : m < 99998) : digitProductSum m < 78735 := by
  by_cases q0 : m < 12500
  · exact part0 m h0 (Nat.zero_le m) q0
  by_cases q1 : m < 25000
  · exact part1 m h0 (Nat.le_of_not_lt q0) q1
  by_cases q2 : m < 37500
  · exact part2 m h0 (Nat.le_of_not_lt q1) q2
  by_cases q3 : m < 50000
  · exact part3 m h0 (Nat.le_of_not_lt q2) q3
  by_cases q4 : m < 62500
  · exact part4 m h0 (Nat.le_of_not_lt q3) q4
  by_cases q5 : m < 75000
  · exact part5 m h0 (Nat.le_of_not_lt q4) q5
  by_cases q6 : m < 87500
  · exact part6 m h0 (Nat.le_of_not_lt q5) q6
  exact part7 m h0 (Nat.le_of_not_lt q6) hm

end A093811Record99998

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 := by
  show OMA.S_oeis_a093811.recordAt (10 ^ 5 - 2)
  rw [show (10 : ℕ) ^ 5 - 2 = 99998 by norm_num]
  refine ⟨by norm_num, fun m hm hlt => ?_⟩
  rw [A093811Record99998.value_99998]
  exact A093811Record99998.below_99998 m hm hlt
