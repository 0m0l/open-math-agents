import OMAReductions.R_OeisA261307_conjecture_R1


/-!
# Reduction `OeisA261307.conjecture.R1.H1.R2` of the step `OeisA261307.conjecture.R1.H1`

The step is `H1 := ∀ n, 2 < n → 1 < a n → a n ∣ 7*n+6 → Nat.Prime (7*(n+1)+6)` for the OEIS A261307
recursion `a 0 = 0, a 1 = 1, a(n+1) = a n - gcd (a n) (7n+6)`.

This file splits that step into two hypotheses about the potential `Pm := 7m+6+7 a(m)`:
`H1` = the inequality at indices that follow a JUMP of the countdown (the open case), `H2` = the
same inequality at indices that follow a ZERO (a restart). `H2` is PROVED outright in this file
(`restart_INV`); `main` proves `H1 → H2 → step`. So the whole remaining difficulty of the step is
`H1`, and the split follows the structure of the countdown, not an arbitrary predicate.

Why the inequality suffices (everything below is proved here, kernel-checked, not assumed):
* a "run" is a maximal stretch of free steps `gcd (a j) (7j+6) = 1`; on a run the potential `P` is
  constant and `a` drops by exactly one per step (`free_step`, `free_iter`).
* `a m < 7m+6` holds for EVERY `m ≥ 1` (`a_lt_b`), so `e := P(m) - 8 a(m) = 7m+6 - a(m) > 0`.
* if the run from a run start `m` ends with `s := a n > 1` and `s ∣ 7n+6` (an abrupt jump: exactly
  the hypothesis of the step), then `s = a(m) - (n-m)`, `s ∣ P(m)`, `q := P(m)/s` satisfies
  `s (q-8) = 8(n-m) + e > 0`, hence `q ≥ 9`; the run length `r := n-m` is `< minFac (P m)`
  (otherwise a multiple of a prime `≤ r` would lie in `(s, a(m)]` and break freeness); and
  `2 a(m) - (7m+6) = s (9-q) + 9 r ≤ 9 r < 9 minFac (P m)`, which negates the inequality.
* `H2` (restarts): `m ≥ 95` from `minFac² ≤ P`, and `m ≤ 94` by kernel evaluation, where the only
  restart run starts are `m = 3` (potential `167`, prime, so no violator) and `m = 24`
  (`minFac (1343) = 17`, and `9·17 < 7·24-8`).
-/



namespace OMA.R_OeisA261307_conjecture_R1_H1_R2

open OeisA261307

/-- The potential `P n = 7n + 6 + 7 a(n) = 7(n + a(n)) + 6`. -/
private def P (n : ℕ) : ℕ := 7*n + 6 + 7*(a n)

set_option maxHeartbeats 2000000 in
/-- The recursion for `n ≥ 1` (gcd ≤ a n, so the natAbs is vacuous). -/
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
/-- One step of the sequence (gcd ≤ a n, so the natAbs is vacuous). -/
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
/-- The potential at a restart index. -/
theorem P_restart (n : ℕ) (hn : 0 < n) (hz : a n = 0) : P (n+1) = 8*(7*n+6) + 7 := by
  unfold P
  rw [restart n hn hz]
  ring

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
/-- The Case A statement in the shape the H1 reduction needs, with `y = a m` and `P m`:
if a restart run start has a violator (`minFac (P m) ≤ a m`) then `2*(a m) > 7m+6 + 9*minFac (P m)`. -/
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

/-- A "run start": `m = 1`, or `m` follows a zero (restart), or `m` follows a jump. -/
private def IsRunStart (m : ℕ) : Prop :=
  m = 1 ∨ a (m-1) = 0 ∨ 1 < Nat.gcd (a (m-1)) (7*(m-1)+6)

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
    have : 2*(a m) > 7*m + 6 + 9*mu := hINVm
    have hyy : a m = y := rfl
    have : (2*(a m) : ℤ) > 7*(m:ℤ) + 6 + 9*(mu:ℤ) := by exact_mod_cast hINVm
    have : (y:ℤ) = a m := rfl
    linarith
  linarith


/-- **(INV) at jump landings** (the open case). -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → a (m-1) ≠ 0 → 1 < Nat.gcd (a (m-1)) (7*(m-1)+6) →
    Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
      2*(a m) > 7*m + 6 + 9*Nat.minFac (7*m + 6 + 7*(a m))

/-- **(INV) at restarts** (proved below as `restart_INV`). -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → a (m-1) = 0 →
    Nat.minFac (7*m + 6 + 7*(a m)) ≤ a m →
      2*(a m) > 7*m + 6 + 9*Nat.minFac (7*m + 6 + 7*(a m))

set_option maxHeartbeats 2000000 in
/-- `H2` holds: `minFac² ≤ P` for `m ≥ 95` and a kernel evaluation for `3 ≤ m ≤ 94`. -/
theorem restart_INV : H2 := by
  intro m hm3 hz hmuf
  exact caseA_inv m hm3 hz hmuf

set_option maxHeartbeats 2000000 in
/-- The chain: the inequality at run starts (jump case `H1`, restart case `H2`) forbids an
abrupt jump, hence proves the step. -/
theorem main_aux
    (hINVland : H1) (hINVrestart : H2) :
    ∀ n : ℕ, 2 < n → 1 < a n → a n ∣ 7*n + 6 → Nat.Prime (7*(n+1)+6) := by
  classical
  intro n hn ha hd
  -- (INV) at every run start
  have hINVall : ∀ m : ℕ, 3 ≤ m → IsRunStart m → Nat.minFac (P m) ≤ a m →
      2*(a m) > 7*m + 6 + 9*Nat.minFac (P m) := by
    intro m hm3 hs hmuf
    rcases hs with h1 | hz | hjg
    · omega
    · exact caseA_inv m hm3 hz hmuf
    · rcases Nat.eq_zero_or_pos (a (m-1)) with hz | hpos
      · exact hINVrestart m hm3 hz hmuf
      · exact hINVland m hm3 (by omega) hjg hmuf
  -- the last run start at or before n
  have h3start : IsRunStart 3 := Or.inr (Or.inl (rfl : a (3-1) = 0))
  set m := Nat.findGreatest IsRunStart n with hmdef
  have hms : IsRunStart m :=
    Nat.findGreatest_spec (P := IsRunStart) (m := 3) (by omega) h3start
  have hm3 : 3 ≤ m := Nat.le_findGreatest (by omega) h3start
  have hmn : m ≤ n := Nat.findGreatest_le (P := IsRunStart) n
  -- the run from m is free (no run start strictly between m and n)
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

set_option maxHeartbeats 2000000 in
/-- The reduction `OeisA261307.conjecture.R1.H1.R2`: the step follows from `H1` and `H2`
(`main_aux`), and `H2` is a theorem of this file (`restart_INV`). -/
theorem main : H1 → H2 → OMA.R_OeisA261307_conjecture_R1.H1 := by
  intro h1 h2
  exact main_aux h1 h2

end OMA.R_OeisA261307_conjecture_R1_H1_R2
