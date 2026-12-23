import OMAReductions.R_OeisA261307_conjecture_R1


/-!
# Reduction `OeisA261307.conjecture.R1.H1.R3` of the step `OeisA261307.conjecture.R1.H1`

The step is `H1 := ∀ n, 2 < n → 1 < a n → a n ∣ 7*n+6 → Nat.Prime (7*(n+1)+6)` for the OEIS A261307
countdown `a 0 = 0, a 1 = 1, a(n+1) = |a n - gcd (a n) (7 n + 6)|`.

This file reduces the step to a SINGLE block-level arithmetic statement with NO `minFac` on the
right-hand side.  Vocabulary (all of it is only about the orbit, nothing is assumed):

* the potential `P m = 7m + 6 + 7 a(m)`;
* a RUN START `m`: `m = 1`, or `a (m-1) = 0` (a restart), or `1 < gcd (a (m-1)) (7(m-1)+6)` (a jump
  landing); between consecutive run starts the orbit is FREE and `P` is constant while `a` drops by
  exactly one per step (`free_iter`);
* a BLOCK starts at a restart `m0 ≥ 3` (there `a m0 = 7 m0 - 1` and `P m0 = 56 m0 - 1`); `INBLOCK m0 m`
  says `m0 ≤ m` and there is no zero between `m0` and `m`;
* the block LOSS is `L = a m0 - a m`, the total countdown decrement from the restart to `m`.

Provenance: this reduction builds on the merged reduction `OeisA261307.conjecture.R1` (credit @LDJAI);
the adapted recurrence, restart and positive-step helper proofs are taken from it, with credit.

`H1` (the open content, about 30 characters of arithmetic): every JUMP LANDING `m` of every block
whose violator hypothesis `minFac (P m) ≤ a m` holds satisfies

    `9*L + 9*Nat.sqrt (56*m0 - 1) + 9 ≤ 7*m0`.

`H2`: at a run start with a violator, `minFac (P m) ≤ Nat.sqrt (P m)`; this is PROVED here
(`h2_proved`: `minFac (P m) ≤ a m` forces `P m` composite, hence `minFac² ≤ P m`).

`main : H1 → H2 → step`.  At a run start `m ≥ 3`:
* `a (m-1) = 0`: the restart case of the (INV) inequality, proved here without assumptions
  (`caseA_inv`: `m ≥ 95` from `minFac² ≤ P`, `3 ≤ m ≤ 94` by kernel evaluation; the only restart run
  starts in `[3,94]` are `m = 3` (`P = 167` prime, no violator) and `m = 24` (`minFac 1343 = 17`));
* otherwise `m` is a jump landing: take the last restart `m0 ≤ m` (`exists_block`), so `INBLOCK m0 m`.
  Inside a block `P` never increases and `a` never increases (`block_mono`), and `P` is constant on
  free runs, so `P m ≤ P m0 = 56 m0 - 1` and `a m + L = a m0 = 7 m0 - 1`.  With `mu := minFac (P m)`
  we have `mu ≤ sqrt (P m) ≤ sqrt (P m0)` (`H2`), and then

      `9*a m - P m  =  9*(a m0 - L) - P m  ≥  7*m0 - 8 - 9*L  >  9*sqrt (56*m0 - 1)`,
      i.e.  `7*m + 6 + 9*mu < 2*a m`

  precisely the block-loss form `9*L + 9*sqrt (56*m0-1) + 9 ≤ 7*m0` of `H1`
  (`inv_minFac_of_block_loss`, pure arithmetic).  Hence (INV) holds at every run start, and the
  no-abrupt-jump argument (`no_abrupt`: a nonunit jump ends the run and negates (INV)) proves the step.

The remaining task for the next lane is exactly `H1`: an exact walk shows the inequality holds in
every block that contains a non-exempt landing (`minFac (P m) ≤ a m`); it fails only at restart run
starts (where `L = 0` and `mu` can be much smaller than `sqrt P0`), which is why `H1` is stated for
jump landings only -- those are handled by `caseA_inv` above.
-/

namespace OMA.R_OeisA261307_conjecture_R1_H1_R3

open OeisA261307

/-- The potential `P n = 7n + 6 + 7 a(n) = 7(n + a(n)) + 6`. -/
private def P (n : ℕ) : ℕ := 7*n + 6 + 7*(a n)

/-- A "run start": `m = 1`, or `m` follows a zero (restart), or `m` follows a jump. -/
private def IsRunStart (m : ℕ) : Prop :=
  m = 1 ∨ a (m-1) = 0 ∨ 1 < Nat.gcd (a (m-1)) (7*(m-1)+6)

/-- A block start: a restart index `m ≥ 3`, so `a m = 7m-1` and `P m = 56m-1`. -/
private def RESTART_START (m : ℕ) : Prop := 3 ≤ m ∧ a (m-1) = 0

/-- `m0` starts the block that contains `m`: `m0 ≤ m` and no zero of `a` in `[m0, m)`. -/
private def INBLOCK (m0 m : ℕ) : Prop :=
  3 ≤ m0 ∧ a (m0 - 1) = 0 ∧ m0 ≤ m ∧ ∀ j, m0 ≤ j → j < m → a j ≠ 0

set_option maxHeartbeats 2000000 in
/-- The recursion for `n ≥ 1`, valid for every value of `a n`: when `a n > 0` the gcd is at most `a n`, so the `natAbs` is vacuous, and when `a n = 0` both sides equal `7n+6`. -/
theorem step_natAbs (n : ℕ) (hn : 0 < n) :
    a (n+1) = Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (7*n+6) : ℤ)) := by
  cases n with
  | zero => omega
  | succ k => rfl

set_option maxHeartbeats 2000000 in
/-- `gcd (a n) (7n+6) = gcd (a n) (P n)` with `P n = 7n+6+7 a(n)`. -/
theorem gcd_eq_P (n : ℕ) : Nat.gcd (a n) (7*n+6) = Nat.gcd (a n) (7*n + 6 + 7*(a n)) := by
  rw [← Nat.gcd_add_mul_right_right (a n) (7*n+6) 7, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
/-- A free step: `a` drops by one and the potential is unchanged. -/
theorem free_step (n : ℕ) (hn : 0 < n) (hg : Nat.gcd (a n) (7*n+6) = 1) :
    a (n+1) = a n - 1 ∧ 7*(n+1) + 6 + 7*(a (n+1)) = 7*n + 6 + 7*(a n) := by
  have ha : 0 < a n := by
    rcases Nat.eq_zero_or_pos (a n) with h | h
    · rw [h, Nat.gcd_zero_left] at hg
      omega
    · exact h
  have hstep : a (n+1) = a n - Nat.gcd (a n) (7*n+6) := by
    rw [step_natAbs n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
    rfl
  rw [hstep, hg]
  constructor
  · omega
  · omega

set_option maxHeartbeats 2000000 in
/-- Iterating free steps: on a free run `a` drops by exactly one per step and `P` is constant. -/
theorem free_iter (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k)
    (hfree : ∀ j, m ≤ j → j < k → Nat.gcd (a j) (7*j+6) = 1) :
    a k = a m - (k - m) ∧ 7*k + 6 + 7*(a k) = 7*m + 6 + 7*(a m) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hgk : Nat.gcd (a k) (7*k+6) = 1 := hfree k hk (by omega)
    have hk1 : 0 < k := by omega
    have hs := free_step k hk1 hgk
    have ihm := ih (fun j hj hjk => hfree j hj (by omega))
    constructor
    · rw [hs.1, ihm.1]
      have : 0 < a m := by
        by_contra hc
        have h0 : a m = 0 := by omega
        have hz := hfree m le_rfl (by omega)
        rw [h0, Nat.gcd_zero_left] at hz
        omega
      omega
    · rw [hs.2, ihm.2]

set_option maxHeartbeats 2000000 in
/-- One step of the sequence (when `a n > 0` the gcd is at most `a n`, so the `natAbs` is vacuous). -/
theorem step (n : ℕ) (hn : 0 < n) (ha : 0 < a n) :
    a (n+1) = a n - Nat.gcd (a n) (7*n+6) := by
  rw [step_natAbs n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  rfl

set_option maxHeartbeats 2000000 in
/-- Restart value: a zero is followed by the potential value. -/
theorem restart (n : ℕ) (hn : 0 < n) (hz : a n = 0) : a (n+1) = 7*n+6 := by
  rw [step_natAbs n hn, hz, Nat.gcd_zero_left]
  change Int.natAbs (-(Int.ofNat (7*n+6))) = 7*n+6
  rw [Int.natAbs_neg]
  rfl

set_option maxHeartbeats 2000000 in
/-- `gcd (a n) (7n+6) = gcd (a n) (P n)`. -/
theorem gcd_eq (n : ℕ) : Nat.gcd (a n) (7*n+6) = Nat.gcd (a n) (P n) := by
  unfold P
  rw [← Nat.gcd_add_mul_right_right (a n) (7*n+6) 7, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
/-- At a restart index `m ≥ 3`: `a m = 7m-1` and `P m = 56m-1`. -/
theorem restart_values (m : ℕ) (hm : 3 ≤ m) (hz : a (m-1) = 0) :
    a m = 7*m - 1 ∧ P m = 56*m - 1 := by
  obtain h1 : a ((m-1)+1) = 7*(m-1)+6 := restart (m-1) (by omega) hz
  rw [show m - 1 + 1 = m by omega] at h1
  have h2 : P m = 7*m + 6 + 7*(a m) := rfl
  constructor
  · omega
  · rw [h2, h1]; omega

set_option maxHeartbeats 2000000 in
/-- For `m ≥ 95` the violator hypothesis forces compositeness, and `minFac² ≤ P` gives the bound. -/
theorem caseA_large (m : ℕ) (hm : 95 ≤ m) (h : Nat.minFac (56*m - 1) ≤ 7*m - 1) :
    9 * Nat.minFac (56*m - 1) < 7*m - 8 := by
  have hP : 0 < 56*m - 1 := by omega
  have hnprime : ¬ (56*m - 1).Prime := by
    rw [Nat.not_prime_iff_minFac_lt (by omega)]
    exact lt_of_le_of_lt h (by omega)
  have hsq : (Nat.minFac (56*m - 1))^2 ≤ 56*m - 1 := Nat.minFac_sq_le_self hP hnprime
  have hmu : 0 < Nat.minFac (56*m - 1) := Nat.minFac_pos _
  obtain ⟨k, rfl⟩ : ∃ k, m = 95 + k := ⟨m - 95, by omega⟩
  have h1 : 56*(95+k) - 1 = 5319 + 56*k := by omega
  have h2 : 7*(95+k) - 8 = 657 + 7*k := by omega
  have hkey : 81 * (56*(95+k) - 1) < (7*(95+k) - 8)^2 := by
    rw [h1, h2]
    nlinarith
  have hstep : (9 * Nat.minFac (56*(95+k) - 1))^2 < (7*(95+k) - 8)^2 := by
    have h9 : (9 * Nat.minFac (56*(95+k) - 1))^2 = 81 * (Nat.minFac (56*(95+k) - 1))^2 := by ring
    rw [h9]
    nlinarith
  have hnn : 0 < 9 * Nat.minFac (56*(95+k) - 1) := by
    have := hmu; omega
  have hnn2 : 0 < 7*(95+k) - 8 := by omega
  nlinarith [hstep, hnn, hnn2]

set_option maxHeartbeats 2000000 in
/-- In `[1,94]` the only restart run starts (`a (m-1) = 0`) are `m = 3` and `m = 24`. -/
theorem small_restarts : ∀ m ∈ Finset.Icc 3 94, a (m-1) = 0 → m = 3 ∨ m = 24 := by
  decide

set_option maxHeartbeats 2000000 in
/-- Case A for `m ≤ 94` (the two explicit restarts). -/
theorem caseA_small (m : ℕ) (hm3 : 3 ≤ m) (hm94 : m ≤ 94) (hz : a (m-1) = 0)
    (h : Nat.minFac (56*m - 1) ≤ 7*m - 1) : 9 * Nat.minFac (56*m - 1) < 7*m - 8 := by
  have hmem : m ∈ Finset.Icc 3 94 := Finset.mem_Icc.mpr ⟨hm3, hm94⟩
  rcases small_restarts m hmem hz with h3 | h24
  · subst h3
    have hp : Nat.Prime 167 := by set_option maxRecDepth 4096 in decide
    have h167 : Nat.minFac 167 = 167 := hp.minFac_eq
    rw [h167] at h
    omega
  · subst h24
    have h56 : 56*24 - 1 = 1343 := by norm_num
    rw [h56]
    have h17 : 17 ∣ 1343 := by norm_num
    have := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 17) h17
    omega

set_option maxHeartbeats 2000000 in
/-- **Case A inequality**, unconditional form: at a restart run start (which has a violator),
`9 * minFac (56m-1) < 7m - 8`. -/
theorem caseA_ineq (m : ℕ) (hm : 3 ≤ m) (hz : a (m-1) = 0)
    (h : Nat.minFac (56*m - 1) ≤ 7*m - 1) : 9 * Nat.minFac (56*m - 1) < 7*m - 8 := by
  rcases Nat.lt_or_ge m 95 with hlt | hge
  · exact caseA_small m hm (by omega) hz h
  · exact caseA_large m hge h

set_option maxHeartbeats 2000000 in
/-- The restart case of (INV): if a restart run start `m ≥ 3` has a violator
(`minFac (P m) ≤ a m`) then `2*(a m) > 7m+6 + 9*minFac (P m)`. -/
theorem caseA_inv (m : ℕ) (hm : 3 ≤ m) (hz : a (m-1) = 0)
    (h : Nat.minFac (P m) ≤ a m) : 2*(a m) > 7*m + 6 + 9*Nat.minFac (P m) := by
  obtain ⟨hy, hP⟩ := restart_values m hm hz
  rw [hP, hy] at h
  rw [hy, hP]
  have := caseA_ineq m hm hz h
  omega

set_option maxHeartbeats 2000000 in
/-- (★) is unconditional: `a m < 7m+6` for every `m ≥ 1` (the `7m+6` side grows by 7 per step, a
restart only jumps to `7n+6 = (7(n+1)+6) - 7`). -/
theorem a_lt_b (m : ℕ) (hm : 1 ≤ m) : a m < 7*m + 6 := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      rw [show a (0+1) = 1 from rfl]
      omega
    · have ih' : a n < 7*n + 6 := ih (by omega)
      rcases Nat.eq_zero_or_pos (a n) with hz | hpos
      · rw [restart n (by omega) hz]
        omega
      · have hstep := step n (by omega) hpos
        have hle : a (n+1) ≤ a n := by rw [hstep]; exact Nat.sub_le _ _
        omega

set_option maxHeartbeats 2000000 in
/-- If a prime `p ≤ r` divides `P`, some integer in `(s, s+r]` is divisible by `p`. -/
theorem exists_multiple (s p r : ℕ) (hp : 0 < p) (hpr : p ≤ r) :
    ∃ t, s < t ∧ t ≤ s + r ∧ p ∣ t := by
  have hmod : s / p * p + s % p = s := by rw [Nat.mul_comm]; exact Nat.div_add_mod s p
  have hlt : s % p < p := Nat.mod_lt _ hp
  have hdle : s / p * p ≤ s := by omega
  refine ⟨(s / p + 1) * p, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have : (s / p + 1) * p = p * (s / p + 1) := Nat.mul_comm _ _
    rw [this]
    exact dvd_mul_right p (s / p + 1)

set_option maxHeartbeats 2000000 in
/-- **No abrupt jump**, given (★) `a m < 7m+6` at run starts and the (INV) inequality there. -/
theorem no_abrupt
    (hINV : ∀ m : ℕ, 3 ≤ m → IsRunStart m → Nat.minFac (P m) ≤ a m →
      2*(a m) > 7*m + 6 + 9*Nat.minFac (P m))
    (m n : ℕ) (hm : 3 ≤ m) (hs : IsRunStart m) (hmn : m ≤ n)
    (hfree : ∀ j, m ≤ j → j < n → Nat.gcd (a j) (7*j+6) = 1)
    (hy : 1 < a n) (hdvd : a n ∣ 7*n+6) : False := by
  obtain ⟨hiter1, hiter2⟩ := free_iter m n (by omega) hmn hfree
  set y := a m
  set s := a n
  set r := n - m
  set Pm := P m
  have hy_eq : y = s + r := by omega
  have hPmdef : Pm = 7*m+6+7*y := rfl
  have hPs : Pm = 7*n+6+7*s := by omega
  have hPm_s : s ∣ Pm := by
    rw [hPs]
    exact Nat.dvd_add hdvd (dvd_mul_left s 7)
  have hstar' : y < 7*m+6 := a_lt_b m (by omega)
  have hsb : s < 7*m+6 := by omega
  have hPm_eq : Pm = 7*y + 7*m + 6 := by omega
  obtain ⟨q, hq⟩ : ∃ q, Pm = s * q := ⟨Pm / s, by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hPm_s).symm⟩
  have hq8 : 8 ≤ q := by
    have : Pm ≥ 8*s := by nlinarith
    have hpos : 0 < s := by omega
    nlinarith [Nat.div_mul_cancel hPm_s]
  set e := Pm - 8*y with he
  have he_pos : 0 < e := by
    have : 8*y < Pm := by omega
    omega
  have hL1 : s * (q - 8) = 8*r + e := by
    have h2 : s * (q - 8) = s*q - 8*s := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm s 8]
    omega
  have hq9 : 9 ≤ q := by
    have hpos : 0 < s := by omega
    nlinarith [hL1, he_pos, hpos]
  -- r < minFac Pm
  set mu := Nat.minFac Pm
  have hPm_ne1 : Pm ≠ 1 := by omega
  have hmu_prime : mu.Prime := Nat.minFac_prime hPm_ne1
  have hmu_dvd : mu ∣ Pm := Nat.minFac_dvd _
  have hr : r < mu := by
    by_contra hcon
    have hle : mu ≤ r := by omega
    have hmu_pos : 0 < mu := Nat.minFac_pos _
    obtain ⟨t, ht1, ht2, htdvd⟩ := exists_multiple s mu r hmu_pos hle
    -- t = a j with j = m + (y - t)
    set j := m + (y - t) with hjdef
    have hj1 : m ≤ j := by omega
    have hj2 : j < n := by omega
    have hg := hfree j hj1 hj2
    have hiter := free_iter m j (by omega) hj1 (fun i hi1 hi2 => hfree i hi1 (by omega))
    have haj : a j = t := by
      have := hiter.1
      omega
    have hPj : P j = Pm := by
      rw [show P j = 7*j+6+7*(a j) from rfl, show Pm = 7*m+6+7*(a m) from rfl]
      exact hiter.2
    have hgcd : Nat.gcd t Pm = 1 := by
      rw [← hPj, ← haj]
      rw [← gcd_eq]
      exact hg
    have hdiv : mu ∣ Nat.gcd t Pm := Nat.dvd_gcd htdvd hmu_dvd
    rw [hgcd] at hdiv
    have hmu2 : 2 ≤ mu := hmu_prime.two_le
    have hle1 : mu ≤ 1 := Nat.le_of_dvd (by norm_num : 0 < 1) hdiv
    omega
  have hmu_le_y : mu ≤ y := by
    have h2 : 2 ≤ s := by omega
    have := Nat.minFac_le_of_dvd h2 hPm_s
    omega
  have hamm : mu ≤ a m := hmu_le_y
  have hINVm := hINV m hm hs hamm
  have hident : (2*(y:ℤ) - (7*(m:ℤ) + 6)) = (s:ℤ) * (9 - (q:ℤ)) + 9*(r:ℤ) := by
    have h1 : (Pm:ℤ) = (s:ℤ) * q := by exact_mod_cast hq
    have h2 : (Pm:ℤ) = 7*(y:ℤ) + 7*(m:ℤ) + 6 := by exact_mod_cast hPm_eq
    have h3 : (y:ℤ) = (s:ℤ) + r := by exact_mod_cast hy_eq
    nlinarith [h1, h2, h3]
  have hnonpos : (s:ℤ) * (9 - (q:ℤ)) ≤ 0 := by
    have : (9:ℤ) - q ≤ 0 := by omega
    nlinarith [Nat.cast_nonneg (α := ℤ) s]
  have hsmall : 2*(y:ℤ) - (7*(m:ℤ) + 6) < 9*(mu:ℤ) := by
    have hr' : (r:ℤ) < (mu:ℤ) := by omega
    nlinarith [hident, hnonpos, hr']
  have hbig : 2*(y:ℤ) - (7*(m:ℤ) + 6) > 9*(mu:ℤ) := by
    have : (2*(a m) : ℤ) > 7*(m:ℤ) + 6 + 9*(mu:ℤ) := by exact_mod_cast hINVm
    have : (y:ℤ) = a m := rfl
    linarith
  linarith

/-- The block-loss inequality of the reduction, `L = a m0 - a m` being the total value loss of the
block from its restart `m0` to the run start `m`: from `9L + 9*sqrt(P0) + 9 ≤ 7m0` and any
`mu ≤ sqrt(P m)` one gets `7m + 6 + 9*mu < 2*a m` (the (INV) inequality).  Pure arithmetic. -/
theorem inv_of_block_loss
    (m0 L m y Pmu : ℕ) (mu : ℕ)
    (hv : 7*m0 ≤ y + L + 1)
    (hP : Pmu + 1 ≤ 56*m0)
    (hPf : Pmu = 7*m + 6 + 7*y)
    (hmu : mu ≤ Nat.sqrt Pmu)
    (hblock : 9*L + 9*(Nat.sqrt (56*m0 - 1)) + 9 ≤ 7*m0)
    : 7*m + 6 + 9*mu < 2*y := by
  have hP0 : Pmu ≤ 56*m0 - 1 := by omega
  have hs : mu ≤ Nat.sqrt (56*m0 - 1) :=
    le_trans hmu (Nat.sqrt_le_sqrt hP0)
  have h1 : 9*mu ≤ 9*(Nat.sqrt (56*m0 - 1)) := by omega
  have h2 : 9*(Nat.sqrt (56*m0 - 1)) + 9 + 9*L ≤ 7*m0 := by omega
  have h3 : Pmu + 9*mu + 10 + 9*L ≤ 63*m0 := by omega
  have h4 : 63*m0 ≤ 9*y + 9 + 9*L := by omega
  have h5 : Pmu + 9*mu + 1 ≤ 9*y := by omega
  omega

set_option maxHeartbeats 2000000 in
/-- The same statement in the `(INV)` shape, with `mu = Nat.minFac (P m)`. -/
theorem inv_minFac_of_block_loss
    (m0 L m y Pmu : ℕ)
    (hv : 7*m0 ≤ y + L + 1)
    (hP : Pmu + 1 ≤ 56*m0)
    (hPf : Pmu = 7*m + 6 + 7*y)
    (hsqrt : Nat.minFac Pmu ≤ Nat.sqrt Pmu)
    (hblock : 9*L + 9*(Nat.sqrt (56*m0 - 1)) + 9 ≤ 7*m0)
    : 7*m + 6 + 9*Nat.minFac Pmu < 2*y :=
  inv_of_block_loss m0 L m y Pmu (Nat.minFac Pmu) hv hP hPf hsqrt hblock

set_option maxHeartbeats 2000000 in
/-- Inside a block neither the value nor the potential increases. -/
theorem block_step (j : ℕ) (hj : 3 ≤ j) (ha : a j ≠ 0) :
    P (j+1) ≤ P j ∧ a (j+1) ≤ a j := by
  have hpos : 0 < a j := Nat.pos_of_ne_zero ha
  have hstep := step j (by omega) hpos
  have hgle : Nat.gcd (a j) (7*j+6) ≤ a j := Nat.gcd_le_left _ hpos
  have hgpos : 1 ≤ Nat.gcd (a j) (7*j+6) := Nat.gcd_pos_of_pos_left _ hpos
  have hle : 7 * (a j - Nat.gcd (a j) (7*j+6)) + 7 * Nat.gcd (a j) (7*j+6) = 7 * (a j) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hgle]
  constructor
  · unfold P
    rw [hstep, Nat.mul_sub_left_distrib]
    omega
  · rw [hstep]
    exact Nat.sub_le _ _

set_option maxHeartbeats 2000000 in
/-- Inside a block `P` and `a` are both non-increasing from the block start. -/
theorem block_mono (m0 m : ℕ) (h : INBLOCK m0 m) : P m ≤ P m0 ∧ a m ≤ a m0 := by
  obtain ⟨hm03, hz0, hm0m, hno⟩ := h
  have key : ∀ k, m0 ≤ k → k ≤ m → P k ≤ P m0 ∧ a k ≤ a m0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ k hk ih =>
      intro hkm
      have hkne : a k ≠ 0 := hno k hk (by omega)
      have hbs := block_step k (by omega) hkne
      have ih' := ih (by omega)
      exact ⟨le_trans hbs.1 ih'.1, le_trans hbs.2 ih'.2⟩
  exact key m hm0m le_rfl

set_option maxHeartbeats 2000000 in
/-- Every `m ≥ 3` lies in the block of the last restart `m0 ≤ m` (`m0 = 3` works for `m = 3`,
where `a 2 = 0`). -/
theorem exists_block (m : ℕ) (hm : 3 ≤ m) : ∃ m0, INBLOCK m0 m := by
  classical
  have h3 : RESTART_START 3 := ⟨le_rfl, rfl⟩
  set m0 := Nat.findGreatest RESTART_START m with hm0def
  have hspec : RESTART_START m0 := Nat.findGreatest_spec (P := RESTART_START) (m := 3) hm h3
  have hle : m0 ≤ m := Nat.findGreatest_le (P := RESTART_START) m
  have hge : 3 ≤ m0 := Nat.le_findGreatest hm h3
  obtain ⟨hm03, hz0⟩ := hspec
  refine ⟨m0, hm03, hz0, hle, ?_⟩
  intro j hj1 hj2 hzero
  have hjs : RESTART_START (j+1) := ⟨by omega, by simpa using hzero⟩
  have hcontra : j + 1 ≤ m0 := Nat.le_findGreatest (by omega) hjs
  omega

/-- **H1** (the open content): at every JUMP LANDING `m` of every block `[m0, …]` (a block starts at
a restart `m0 ≥ 3`, where `a m0 = 7 m0 - 1` and `P m0 = 56 m0 - 1`), if the violator hypothesis
`minFac (P m) ≤ a m` holds then the block loss `L = a m0 - a m` satisfies

    `9*L + 9*Nat.sqrt (56*m0 - 1) + 9 ≤ 7*m0`

(equivalently `9*L + 9*sqrt(P m0) < 7*m0 - 8`).  No `minFac` appears on the right.  Restart run
starts (`a (m-1) = 0`) are excluded because `L = 0` there and `minFac (P m0)` can be much smaller
than `sqrt (P m0)`; they are proved outright in this file (`caseA_inv`). -/
def H1 : Prop :=
  ∀ m0 m : ℕ,
    3 ≤ m0 → a (m0 - 1) = 0 → m0 ≤ m → (∀ j, m0 ≤ j → j < m → a j ≠ 0) →
      a (m - 1) ≠ 0 → 1 < Nat.gcd (a (m - 1)) (7*(m - 1) + 6) →
        Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
          9*(a m0 - a m) + 9*(Nat.sqrt (56*m0 - 1)) + 9 ≤ 7*m0

/-- **H2**: at a run start `m ≥ 3` with a violator `minFac (P m) ≤ a m`, the least prime factor of
`P m` is at most its square root (the violator makes `P m` composite).  Proved below. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → (m = 1 ∨ a (m - 1) = 0 ∨ 1 < Nat.gcd (a (m - 1)) (7*(m - 1) + 6)) →
    Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
      Nat.minFac (7*m + 6 + 7*(a m)) ≤ Nat.sqrt (7*m + 6 + 7*(a m))

/-- `H2` is a theorem: a violator forces `P m` composite, hence `minFac (P m)^2 ≤ P m`. -/
theorem h2_proved : H2 := by
  intro m hm3 _ hmuf
  have hmuf' : Nat.minFac (P m) ≤ a m := hmuf
  have hPpos : 0 < P m := by unfold P; omega
  have hPlt : Nat.minFac (P m) < P m :=
    lt_of_le_of_lt hmuf' (by unfold P; omega)
  have hnp : ¬ (P m).Prime := by
    intro hp
    rw [hp.minFac_eq] at hPlt
    omega
  have hsq : (Nat.minFac (P m))^2 ≤ P m := Nat.minFac_sq_le_self hPpos hnp
  exact (Nat.le_sqrt').2 hsq

/-- The reduction `OeisA261307.conjecture.R1.H1.R3`: the block-loss inequality `H1` at jump landings
and `H2` (`minFac ≤ sqrt P`) give the step. -/
theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1.H1 := by
  intro h1 h2
  classical
  -- (INV) at every run start `m ≥ 3`: restart case unconditional, landing case from `H1` + `H2`.
  have hINVall : ∀ m : ℕ, 3 ≤ m → IsRunStart m → Nat.minFac (P m) ≤ a m →
      2*(a m) > 7*m + 6 + 9*Nat.minFac (P m) := by
    intro m hm3 hs hmuf
    by_cases hz : a (m-1) = 0
    · exact caseA_inv m hm3 hz hmuf
    · have hgcd : 1 < Nat.gcd (a (m-1)) (7*(m-1)+6) := by
        rcases hs with h1m | hzero | hg
        · omega
        · exact absurd hzero hz
        · exact hg
      obtain ⟨m0, hinb⟩ := exists_block m hm3
      have hm03 : 3 ≤ m0 := hinb.1
      have hz0 : a (m0 - 1) = 0 := hinb.2.1
      have hm0m : m0 ≤ m := hinb.2.2.1
      have hno : ∀ j, m0 ≤ j → j < m → a j ≠ 0 := hinb.2.2.2
      obtain ⟨hPle, hale⟩ := block_mono m0 m hinb
      obtain ⟨hy0, hP0⟩ := restart_values m0 hm03 hz0
      have hblock := h1 m0 m hm03 hz0 hm0m hno hz hgcd hmuf
      have hsum : a m + (a m0 - a m) = a m0 := Nat.add_sub_of_le hale
      have hv : 7*m0 ≤ a m + (a m0 - a m) + 1 := by omega
      have hP : P m + 1 ≤ 56*m0 := by omega
      have hmu : Nat.minFac (P m) ≤ Nat.sqrt (P m) := h2 m hm3 hs hmuf
      exact inv_minFac_of_block_loss m0 (a m0 - a m) m (a m) (P m) hv hP rfl hmu hblock
  -- the no-abrupt-jump chain: at the last run start `m ≤ n` the run is free, so (INV) is negated.
  intro n hn ha hd
  have h3start : IsRunStart 3 := Or.inr (Or.inl (rfl : a (3-1) = 0))
  set m := Nat.findGreatest IsRunStart n with hmdef
  have hms : IsRunStart m :=
    Nat.findGreatest_spec (P := IsRunStart) (m := 3) (by omega) h3start
  have hm3 : 3 ≤ m := Nat.le_findGreatest (by omega) h3start
  have hmn : m ≤ n := Nat.findGreatest_le (P := IsRunStart) n
  have hfree : ∀ j, m ≤ j → j < n → Nat.gcd (a j) (7*j+6) = 1 := by
    intro j hj1 hj2
    have hnot : ¬ IsRunStart (j+1) := by
      intro hc
      have h1 : j + 1 ≤ m := Nat.le_findGreatest (by omega : j + 1 ≤ n) hc
      omega
    have haj : a j ≠ 0 := by
      intro h0
      exact hnot (Or.inr (Or.inl h0))
    have hle1 : ¬ (1 < Nat.gcd (a j) (7*j+6)) := by
      intro hc
      exact hnot (Or.inr (Or.inr hc))
    have hpos : 0 < Nat.gcd (a j) (7*j+6) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  exact (no_abrupt hINVall m n hm3 hms hmn hfree ha hd).elim

end OMA.R_OeisA261307_conjecture_R1_H1_R3
