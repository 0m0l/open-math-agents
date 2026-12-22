import OMAReductions.R_oeis_a113191_R1
import Mathlib.NumberTheory.FLT.Three

/-!
# Refinement of step `oeis-a113191.R1.H4` (odd Lucas gaps)

`H4` states: for odd gap `2k+3`, with `p` an odd prime, `a` not a square and
`27 < a^p`, one has `lucas (n + 2k + 3) ≠ lucas n + a^p`.

This file proves one slice of `H4` outright and reduces the rest to the two
named residual statements `H1` and `H2`:

* `H3` is the gap-`3` slice (`k = 0`) and is *proved here* (`h3_proved`):
  `lucas (n+3) - lucas n = 2 * lucas (n+1)`, the 2-adic structure forces
  `p = 3`, `a = 2b` and `lucas (n+1) = 4 b^3`, and the tripling identity
  `lucas (3t) = lucas t^3 + 3 * lucas t` turns this into
  `(lucas t + 1)^3 + (lucas t - 1)^3 = (2b)^3`, contradicting Fermat's Last
  Theorem for exponent 3;
* `H1` (exponent `3`) and `H2` (prime exponent `p ≥ 5`) are the residual with
  `k ≥ 1`, further restricted to the odd gaps whose difference
  `lucas (n + 2k+3) - lucas n` is *not* `2`, `4` or `6` mod 8: for odd `p ≥ 3`
  one has `a^p % 8 ∈ {0,1,3,5,7}`, so such a class admits no perfect power at
  all.  The swept classes are enumerated by `killed_class_count`, a `decide`
  check on the period-`12` table of `lucas` mod 8.

`theorem main` derives `H4` from `H1`, `H2` and the proved `H3`.  `H1` and `H2`
are strict weakenings of `H4`: they keep only `k ≥ 1` and only the classes that
the elementary 2-adic tests cannot decide, and `H3` is closed.  Hence the open
core of `H4` loses the whole gap-`3` slice and every swept class; this file is
a reduction, not a restatement.

Credit: @MBimrose (closer lead sw-h07.15.12); the residue table was first
measured by worker sw-h07.15.12.6.
-/

namespace OMA.R_oeis_a113191_R1_H4_R1

open OMA.S_oeis_a113191 (lucas)

theorem lucas_step (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := rfl

theorem lucas_pos : ∀ n : ℕ, 0 < lucas n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => norm_num [lucas]
  | more n h0 h1 =>
      rw [lucas_step]
      omega

theorem lucas_two_le (n : ℕ) (hn : n ≠ 1) : 2 ≤ lucas n := by
  rcases n with _ | _ | k
  · norm_num [lucas]
  · exact absurd rfl hn
  · rw [lucas_step]
    have h1 := lucas_pos k
    have h2 := lucas_pos (k + 1)
    omega

/-! ### The ℤ-valued addition formula -/

private def lz (n : ℕ) : ℤ := (lucas n : ℤ)

private theorem lz_step (n : ℕ) : lz (n + 2) = lz n + lz (n + 1) := by
  show ((lucas (n + 2) : ℕ) : ℤ) = ((lucas n : ℕ) : ℤ) + ((lucas (n + 1) : ℕ) : ℤ)
  rw [lucas_step]
  push_cast
  ring

private theorem lz_add (n : ℕ) : ∀ m : ℕ, n ≤ m →
    lz (m + n) = lz m * lz n - (-1 : ℤ) ^ n * lz (m - n) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      intro m _
      simp only [Nat.add_zero, Nat.sub_zero, pow_zero, one_mul]
      show lz m = lz m * lz 0 - lz m
      have h0 : lz 0 = 2 := by norm_num [lz, lucas]
      rw [h0]
      ring
  | one =>
      intro m hm
      have hstep : lz (m + 1) = lz (m - 1) + lz m := by
        have h : m - 1 + 2 = m + 1 := by omega
        rw [← h, lz_step, show m - 1 + 1 = m by omega]
      rw [hstep]
      have hl1 : lz 1 = 1 := by norm_num [lz, lucas]
      rw [hl1]
      norm_num
      ring
  | more n ih0 ih1 =>
      intro m hm
      have hm0 : n ≤ m := by omega
      have hm1 : n + 1 ≤ m := by omega
      have h0 := ih0 m hm0
      have h1 := ih1 m hm1
      have key : lz (m + (n + 2)) = lz (m + n) + lz (m + (n + 1)) := by
        rw [show m + (n + 2) = (m + n) + 2 by omega,
            show m + (n + 1) = (m + n) + 1 by omega, lz_step]
      rw [key, h0, h1]
      have hsign : (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n := by
        rw [pow_add]
        norm_num
      have hs1 : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by
        rw [pow_succ]
        ring
      have hsub : m - (n + 2) = (m - n) - 2 := by omega
      have hsub1 : m - (n + 1) = (m - n) - 1 := by omega
      have hdd : lz (m - n) = lz ((m - n) - 2) + lz ((m - n) - 1) := by
        have e := lz_step ((m - n) - 2)
        rw [show (m - n) - 2 + 2 = m - n by omega,
            show (m - n) - 2 + 1 = (m - n) - 1 by omega] at e
        exact e
      have hL2 : lz (n + 2) = lz n + lz (n + 1) := lz_step n
      rw [hsign, hs1, hsub, hsub1, hL2, hdd]
      ring

private theorem lz_two_mul (t : ℕ) : lz (2 * t) = lz t * lz t - 2 * (-1 : ℤ) ^ t := by
  have h := lz_add t t (le_refl t)
  rw [show t + t = 2 * t by omega] at h
  rw [h]
  norm_num [lz, lucas]
  ring

private theorem lz_three_mul (t : ℕ) : lz (3 * t) = lz t ^ 3 - 3 * (-1 : ℤ) ^ t * lz t := by
  have h := lz_add t (2 * t) (by omega)
  rw [show 2 * t + t = 3 * t by omega, show 2 * t - t = t by omega] at h
  rw [h, lz_two_mul]
  ring

private theorem lz_three_mul_odd (t : ℕ) (ht : Odd t) : lz (3 * t) = lz t ^ 3 + 3 * lz t := by
  rw [lz_three_mul, Odd.neg_one_pow ht]
  ring

/-! ### Periodicity modulo 4 and modulo 8 -/

private theorem lz_four_step (n : ℕ) : lz (n + 4) = 3 * lz (n + 2) - lz n := by
  have h2 : lz (n + 3) = lz (n + 1) + lz (n + 2) := lz_step (n + 1)
  have h3 : lz (n + 4) = lz (n + 2) + lz (n + 3) := lz_step (n + 2)
  linear_combination h3 + h2 - lz_step n

private theorem lz_six (n : ℕ) : lz (n + 6) = 8 * lz (n + 2) - 3 * lz n := by
  have h1 : lz (n + 4) = 3 * lz (n + 2) - lz n := lz_four_step n
  have h2 : lz ((n + 2) + 4) = 3 * lz ((n + 2) + 2) - lz (n + 2) := lz_four_step (n + 2)
  rw [show (n + 2) + 4 = n + 6 by omega, show (n + 2) + 2 = n + 4 by omega] at h2
  rw [h2, h1]
  ring

private theorem lz_twelve (n : ℕ) : lz (n + 12) = 8 * lz (n + 8) - 3 * lz (n + 6) := by
  have h := lz_six (n + 6)
  rw [show n + 6 + 6 = n + 12 by omega,
      show n + 6 + 2 = n + 8 by omega] at h
  exact h

theorem lucas_mod_four_period (n : ℕ) : lucas (n + 6) % 4 = lucas n % 4 := by
  have h : lucas (n + 6) ≡ lucas n [MOD 4] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨lz n - 2 * lz (n + 2), ?_⟩
    have hs : ((lucas (n + 6) : ℕ) : ℤ) = 8 * ((lucas (n + 2) : ℕ) : ℤ) - 3 * ((lucas n : ℕ) : ℤ) := lz_six n
    push_cast
    rw [hs]
    simp only [lz]
    ring
  simpa [Nat.ModEq] using h

theorem lucas_mod_four_period_mul (n k : ℕ) :
    lucas (n + 6 * k) % 4 = lucas n % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have e : n + 6 * (k + 1) = (n + 6 * k) + 6 := by ring
      rw [e, lucas_mod_four_period, ih]

theorem four_dvd_lucas_iff (m : ℕ) : 4 ∣ lucas m ↔ m % 6 = 3 := by
  have hm : m = m % 6 + 6 * (m / 6) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod m 6).symm
  have hper : lucas m % 4 = lucas (m % 6) % 4 := by
    conv_lhs => rw [hm]
    rw [lucas_mod_four_period_mul]
  rw [Nat.dvd_iff_mod_eq_zero, hper]
  have hr : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : m % 6 <;> norm_num [lucas]

theorem lucas_mod_eight_period (n : ℕ) : lucas (n + 12) % 8 = lucas n % 8 := by
  have h : lucas (n + 12) ≡ lucas n [MOD 8] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨3 * lz (n + 2) - lz (n + 8) - lz n, ?_⟩
    have h12 : ((lucas (n + 12) : ℕ) : ℤ) = 8 * ((lucas (n + 8) : ℕ) : ℤ) - 3 * ((lucas (n + 6) : ℕ) : ℤ) := lz_twelve n
    have h6 : ((lucas (n + 6) : ℕ) : ℤ) = 8 * ((lucas (n + 2) : ℕ) : ℤ) - 3 * ((lucas n : ℕ) : ℤ) := lz_six n
    push_cast
    rw [h12, h6]
    simp only [lz]
    ring
  simpa [Nat.ModEq] using h

theorem lucas_mod_eight_period_mul (n k : ℕ) :
    lucas (n + 12 * k) % 8 = lucas n % 8 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have e : n + 12 * (k + 1) = (n + 12 * k) + 12 := by ring
      rw [e, lucas_mod_eight_period, ih]

theorem not_eight_dvd_lucas (m : ℕ) : ¬ 8 ∣ lucas m := by
  intro h
  have hm : m = m % 12 + 12 * (m / 12) := by
    rw [Nat.add_comm]
    exact (Nat.div_add_mod m 12).symm
  have hper : lucas m % 8 = lucas (m % 12) % 8 := by
    conv_lhs => rw [hm]
    rw [lucas_mod_eight_period_mul]
  have h0 : lucas m % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  rw [hper] at h0
  have hr : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases h12 : m % 12 <;> norm_num [lucas] at h0

/-! ### The gap-3 instance of H4 -/

theorem gap3_H4 : ∀ n a p : ℕ, p.Prime → 2 < p → 27 < a ^ p →
    lucas (n + 3) ≠ lucas n + a ^ p := by
  intro n a p hp hp2 hbig h
  have hgap : lucas (n + 3) = lucas n + 2 * lucas (n + 1) := by
    have h1 : lucas (n + 2) = lucas n + lucas (n + 1) := rfl
    have h2 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := rfl
    omega
  have hEq : a ^ p = 2 * lucas (n + 1) := by omega
  have h2dvd : 2 ∣ a ^ p := by
    rw [hEq]
    exact dvd_mul_right 2 _
  have haeven : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  obtain ⟨b, hb⟩ := haeven
  have hp1 : 1 ≤ p := hp.one_le
  have hbp : 2 ^ (p - 1) * b ^ p = lucas (n + 1) := by
    have h2 : (2 * b) ^ p = 2 * (2 ^ (p - 1) * b ^ p) := by
      rw [mul_pow]
      have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [hpow]
      ring
    rw [hb, h2] at hEq
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hEq
  have h4dvd : 4 ∣ lucas (n + 1) := by
    refine ⟨2 ^ (p - 3) * b ^ p, ?_⟩
    have hp3 : 3 ≤ p := by omega
    have hp' : p - 1 = (p - 3) + 2 := by omega
    rw [← hbp, hp', pow_add]
    ring
  have hp3eq : p = 3 := by
    by_contra hne
    have hp5 : 5 ≤ p := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · omega
      · have hp3 : 3 ≤ p := by omega
        omega
    have h8dvd : 8 ∣ lucas (n + 1) := by
      refine ⟨2 ^ (p - 4) * b ^ p, ?_⟩
      have hp' : p - 1 = (p - 4) + 3 := by omega
      rw [← hbp, hp', pow_add]
      ring
    exact not_eight_dvd_lucas (n + 1) h8dvd
  have hmod : (n + 1) % 6 = 3 := (four_dvd_lucas_iff (n + 1)).mp h4dvd
  obtain ⟨q, hq⟩ : ∃ q, n + 1 = 6 * q + 3 := by
    refine ⟨(n + 1) / 6, ?_⟩
    have := Nat.div_add_mod (n + 1) 6
    omega
  have ht : n + 1 = 3 * (2 * q + 1) := by omega
  have htodd : Odd (2 * q + 1) := ⟨q, by ring⟩
  have hL : lucas (n + 1) = 4 * b ^ 3 := by
    rw [hp3eq] at hbp
    norm_num at hbp
    omega
  have hfourZ : ((4 * b ^ 3 : ℕ) : ℤ) =
      ((lucas (2 * q + 1) : ℕ) : ℤ) ^ 3 + 3 * ((lucas (2 * q + 1) : ℕ) : ℤ) := by
    rw [ht] at hL
    have htri : lz (3 * (2 * q + 1)) = lz (2 * q + 1) ^ 3 + 3 * lz (2 * q + 1) :=
      lz_three_mul_odd (2 * q + 1) htodd
    rw [← hL]
    simpa only [lz] using htri
  have hfourZ2 : (4 : ℤ) * (b : ℤ) ^ 3 =
      ((lucas (2 * q + 1) : ℕ) : ℤ) ^ 3 + 3 * ((lucas (2 * q + 1) : ℕ) : ℤ) := by
    have h1 : ((4 * b ^ 3 : ℕ) : ℤ) = 4 * ((b : ℕ) : ℤ) ^ 3 := by push_cast; ring
    rw [h1] at hfourZ
    exact hfourZ
  have hb1 : 1 ≤ b := by
    have h8 : 8 * b ^ 3 = a ^ p := by rw [hb, hp3eq]; ring
    have h27 : 27 < 8 * b ^ 3 := by rw [h8]; exact hbig
    rcases Nat.eq_zero_or_pos b with h0 | hpos
    · rw [h0] at h27
      norm_num at h27
    · exact hpos
  rcases eq_or_ne (2 * q + 1) 1 with ht1 | ht1
  · -- t = 1: then n+1 = 3, so a^p = 2*L(3) = 8, contradicting 27 < a^p
    have hq0 : q = 0 := by omega
    subst hq0
    have hL3 : lucas (n + 1) = 4 := by
      rw [show n + 1 = 3 by omega]
      norm_num [lucas]
    rw [hL3] at hEq
    rw [hp3eq] at hEq hbig
    norm_num at hEq
    omega
  · have hLt2 : 2 ≤ lucas (2 * q + 1) := lucas_two_le _ ht1
    have hLt1 : 1 ≤ lucas (2 * q + 1) := by omega
    have hZ : ((lucas (2 * q + 1) + 1 : ℕ) : ℤ) ^ 3 +
        ((lucas (2 * q + 1) - 1 : ℕ) : ℤ) ^ 3 = ((2 * b : ℕ) : ℤ) ^ 3 := by
      have hsub : ((lucas (2 * q + 1) - 1 : ℕ) : ℤ) = ((lucas (2 * q + 1) : ℕ) : ℤ) - 1 := by
        push_cast [hLt1]
        ring
      rw [hsub]
      push_cast
      linear_combination -2 * hfourZ2
    have hflt : (lucas (2 * q + 1) + 1) ^ 3 + (lucas (2 * q + 1) - 1) ^ 3 =
        (2 * b) ^ 3 := by
      exact_mod_cast hZ
    exact (fermatLastTheoremThree (lucas (2 * q + 1) + 1) (lucas (2 * q + 1) - 1) (2 * b)
      (by omega) (by omega) (by omega)) hflt


/-! ### The mod-8 sieve for odd gaps -/

/-- `a ^ p % 8` is never `2`, `4` or `6` when `p ≥ 3` (oddness of `p` is not needed). -/
theorem pow_mod_eight_odd (a p : ℕ) (hp3 : 3 ≤ p) :
    a ^ p % 8 ≠ 2 ∧ a ^ p % 8 ≠ 4 ∧ a ^ p % 8 ≠ 6 := by
  by_cases h2 : 2 ∣ a
  · obtain ⟨c, rfl⟩ := h2
    have hdvd : 8 ∣ (2 * c) ^ p := by
      have h8 : 8 ∣ 2 ^ p := by
        have h : 2 ^ 3 ∣ 2 ^ p := pow_dvd_pow 2 hp3
        simpa using h
      rw [mul_pow]
      exact dvd_mul_of_dvd_left h8 _
    have h0 : (2 * c) ^ p % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    refine ⟨?_, ?_, ?_⟩ <;> rw [h0] <;> norm_num
  · have ha1 : a % 2 = 1 := by
      have hne : a % 2 ≠ 0 := fun hh => h2 (Nat.dvd_iff_mod_eq_zero.mpr hh)
      have hlt : a % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hme : a ^ p % 2 = 1 := by
      have h1 : a ≡ 1 [MOD 2] := ha1
      have h2' : a ^ p ≡ 1 ^ p [MOD 2] := h1.pow p
      rw [Nat.ModEq] at h2'
      norm_num at h2'
      exact h2'
    have hmod8 : a ^ p % 8 % 2 = 1 := by
      have h1 : a ^ p % 8 ≡ a ^ p [MOD 8] := Nat.mod_modEq _ _
      have h2' : a ^ p % 8 ≡ a ^ p [MOD 2] := h1.of_dvd (show 2 ∣ 8 by norm_num)
      rw [Nat.ModEq] at h2'
      omega
    refine ⟨?_, ?_, ?_⟩ <;> intro hc <;> rw [hc] at hmod8 <;> norm_num at hmod8

/-- Killed sieve classes admit no perfect power with odd exponent `≥ 3`. -/
theorem not_pp_of_killed (n g a p : ℕ) (hp3 : 3 ≤ p)
    (hk : (lucas (n + g) + 8 - lucas n) % 8 ∈ ({2, 4, 6} : Finset ℕ)) :
    lucas (n + g) ≠ lucas n + a ^ p := by
  intro h
  rw [h] at hk
  have he : lucas n + a ^ p + 8 - lucas n = a ^ p + 8 := by omega
  rw [he] at hk
  have hval : (a ^ p + 8) % 8 = a ^ p % 8 := by
    have h8 : a ^ p + 8 = a ^ p + 8 * 1 := by norm_num
    rw [h8]
    exact Nat.add_mul_mod_self_left (a ^ p) 8 1
  rw [hval] at hk
  have hpp := pow_mod_eight_odd a p hp3
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h' | h' | h'
  · exact hpp.1 h'
  · exact hpp.2.1 h'
  · exact hpp.2.2 h'


/-- Over one full period (`n mod 12`, odd gap `mod 12`, i.e. 72 classes), 32 classes have
`lucas (n+g) - lucas n` equal to `2`, `4` or `6` modulo 8 and are therefore swept. -/
theorem killed_class_count :
    ((Finset.univ.filter fun q : Fin 12 × Fin 12 =>
        q.2.val % 2 = 1 ∧
          (lucas (q.1.val + q.2.val) + 8 - lucas q.1.val) % 8 ∈ ({2, 4, 6} : Finset ℕ)).card) = 32 := by
  decide

/-! ### The residual statements of `H4` -/

/-- Residual of `H4` for exponent `3`, odd gaps `>= 5`, non-killed mod-8 classes. -/
def H1 : Prop :=
  ∀ n k a : ℕ, ¬ IsSquare a → 27 < a ^ 3 → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ 3

/-- Residual of `H4` for prime exponents `p >= 5`, odd gaps `>= 5`, non-killed mod-8 classes. -/
def H2 : Prop :=
  ∀ n k a p : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare a → 27 < a ^ p → 1 ≤ k →
    (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∉ ({2, 4, 6} : Finset ℕ) →
    lucas (n + (2 * k + 3)) ≠ lucas n + a ^ p

/-- The gap-`3` instance of `H4` (`k = 0`).  Proved below (`h3_proved`) and therefore
removed from the open core by this reduction. -/
def H3 : Prop :=
  ∀ n a p : ℕ, p.Prime → 2 < p → 27 < a ^ p → lucas (n + 3) ≠ lucas n + a ^ p

/-- `H3` holds: this is the gap-3 theorem proved in this file. -/
theorem h3_proved : H3 := gap3_H4

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113191_R1.H4 := by
  intro h1 h2 h3 n k a p hp hp2 hsq h27
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simpa using h3 n a p hp hp2 h27
  · by_cases hkilled :
        (lucas (n + (2 * k + 3)) + 8 - lucas n) % 8 ∈ ({2, 4, 6} : Finset ℕ)
    · have hp3 : 3 ≤ p := by
        have h2' := hp.two_le
        omega
      exact not_pp_of_killed n (2 * k + 3) a p hp3 hkilled
    · by_cases hp3' : p = 3
      · subst hp3'
        exact h1 n k a hsq h27 hk hkilled
      · have hp5 : 5 ≤ p := by
          rcases hp.eq_two_or_odd with h | h
          · omega
          · omega
        exact h2 n k a p hp hp5 hsq h27 hk hkilled

end OMA.R_oeis_a113191_R1_H4_R1
