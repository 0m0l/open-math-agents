import OMAReductions.R_oeis_a262922_R3_H1_R3
import Mathlib

/-!
# Reduction `oeis-a262922.R3.H1.R3.H1.R1`

Reduction of step `oeis-a262922.R3.H1.R3.H1` (the `T = 1`, all-even-division regime
for the gcd recurrence of OEIS A262922).

We establish four structural theorems inside the all-even-division regime:

1. **Sharp linear envelope** (`linear_envelope`): once every even step divides,
   the excess `a (2k+1) - (2k + R - 1)` halves at every pair of steps, so there is
   `K` with `a (2k+1) ≤ 2k + R - 1` (and `a (2k+2) ≤ 4k + 2R + 2`) for all `k ≥ K`.
2. **Complete elimination of all odd `R ≥ 5`** (`odd_R_impossible`): for odd `R`,
   any odd `a (2k+1)` traps the sequence in odd values forever and fails at a large
   modulus `2^m`. Hence every `a (2k+1)` is eventually even. Taking `2k + 4 = 2^m`
   sufficiently large forces `a (2k+2) = 2^(m+1)`, then three backward steps force
   `a (2k-2) = 2^(m+1) + 10 - 6R` with `gcd(a (2k-2), 2^m - 4) = 2`, contradicting
   divisibility of both numbers by `4`.
3. **Infinitely many odd additions** (`infinitely_many_odd_add`): from `no_all_div`,
   odd steps cannot eventually always divide.
4. **No eventual halving in pure `D A D A …`** (`infinitely_many_even_div_ge_three`):
   when `R ≥ 4` is even and every odd step eventually adds, `gcd(a (2k+2), 2k+4)`
   cannot eventually stay equal to `2`, since otherwise `2k + R - 1 - a (2k+1)`
   halves to `0`, forcing `a (2k+1) = 2k + R - 1`, which fails at odd step `2k+1`
   for `R = 4` and at multiples of `R - 3` for `R ≥ 6`.

This reduces `oeis-a262922.R3.H1.R3.H1` to the remaining even-`R` regime with the
sharp linear envelope, split cleanly into:

* `H1`: pure alternating `D A D A …` (every even step divides, every odd step adds,
  infinitely many even steps divide by at least `3`);
* `H2`: mixed odd-step regime (every even step divides, odd steps both add and
  divide infinitely often).
-/

-- Credit: @seanyang0813

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1

open OMA.S_oeis_a262922

/-! ## Step inequalities and the sharp linear envelope -/

private theorem even_step_mul {R u N k : ℕ}
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1)
    (hk : N ≤ 2 * k) :
    2 ≤ (sequence R u (2 * k)).gcd (2 * k + 2) ∧
      (sequence R u (2 * k)).gcd (2 * k + 2) * sequence R u (2 * k + 1) =
        sequence R u (2 * k) := by
  have hgne : (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 :=
    hEven (2 * k) hk ⟨k, by omega⟩
  have hgpos : 0 < (sequence R u (2 * k)).gcd (2 * k + 2) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  have hdiv : sequence R u (2 * k + 1) =
      sequence R u (2 * k) / (sequence R u (2 * k)).gcd (2 * k + 2) :=
    OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div hgne
  refine ⟨by omega, ?_⟩
  rw [hdiv]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

private theorem odd_step_le (R u k : ℕ) :
    sequence R u (2 * k + 2) ≤ sequence R u (2 * k + 1) + (2 * k + 3) + R := by
  by_cases hg : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1
  · have hadd : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) + (2 * k + 3) + R := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add (R := R) (u := u) (n := 2 * k + 1) hg)
    omega
  · have hdiv : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) / (sequence R u (2 * k + 1)).gcd (2 * k + 3) := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div (R := R) (u := u) (n := 2 * k + 1) hg)
    have hle : sequence R u (2 * k + 2) ≤ sequence R u (2 * k + 1) := by
      rw [hdiv]
      exact Nat.div_le_self _ _
    omega

private theorem two_mul_next_odd_le {R u N k : ℕ}
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1)
    (hk : N ≤ 2 * k) :
    2 * sequence R u (2 * (k + 1) + 1) ≤ sequence R u (2 * k + 1) + (2 * k + 3) + R := by
  obtain ⟨hd2, hdmul⟩ := even_step_mul hEven (k := k + 1) (by omega)
  have h2le : 2 * sequence R u (2 * (k + 1) + 1) ≤ sequence R u (2 * (k + 1)) := by
    calc 2 * sequence R u (2 * (k + 1) + 1)
        ≤ (sequence R u (2 * (k + 1))).gcd (2 * (k + 1) + 2) *
            sequence R u (2 * (k + 1) + 1) := Nat.mul_le_mul_right _ hd2
      _ = sequence R u (2 * (k + 1)) := hdmul
  have hodd' : sequence R u (2 * (k + 1)) ≤ sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using odd_step_le R u k
  omega

private theorem excess_halves {R u N k : ℕ} (hR : 4 ≤ R)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1)
    (hk : N ≤ 2 * k) :
    2 * (sequence R u (2 * (k + 1) + 1) - (2 * (k + 1) + R - 1)) ≤
      sequence R u (2 * k + 1) - (2 * k + R - 1) := by
  have h := two_mul_next_odd_le hEven hk
  omega

private theorem exists_excess_zero {R u N : ℕ} (hR : 4 ≤ R)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1) :
    ∀ e k0 : ℕ, N ≤ 2 * k0 →
      sequence R u (2 * k0 + 1) - (2 * k0 + R - 1) = e →
      ∃ K, N ≤ 2 * K ∧ sequence R u (2 * K + 1) ≤ 2 * K + R - 1 := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro k0 hk0 he
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · exact ⟨k0, hk0, by omega⟩
    · have hhalf := excess_halves hR hEven hk0
      have hlt : sequence R u (2 * (k0 + 1) + 1) - (2 * (k0 + 1) + R - 1) < e := by omega
      exact ih _ hlt (k0 + 1) (by omega) rfl

/-- **Sharp linear envelope**: once every even step divides, eventually
`sequence R u (2 * k + 1) ≤ 2 * k + R - 1`. -/
theorem linear_envelope {R u N : ℕ} (hR : 4 ≤ R)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1) :
    ∃ K, N ≤ 2 * K ∧ ∀ k ≥ K, sequence R u (2 * k + 1) ≤ 2 * k + R - 1 := by
  obtain ⟨K, hKN, hK0⟩ :=
    exists_excess_zero hR hEven (sequence R u (2 * N + 1) - (2 * N + R - 1)) N (by omega) rfl
  refine ⟨K, hKN, ?_⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = K + j := ⟨k - K, by omega⟩
  induction j with
  | zero => simpa using hK0
  | succ j ih =>
    have hhalf := excess_halves hR hEven (k := K + j) (by omega)
    have hprev : sequence R u (2 * (K + j) + 1) ≤ 2 * (K + j) + R - 1 := ih (by omega)
    have heq : K + (j + 1) = K + j + 1 := by omega
    rw [heq]
    omega

/-! ## Elimination of all odd `R >= 5` -/

private theorem odd_step_preserves_odd {R u k : ℕ} (hRodd : Odd R)
    (hodd : Odd (sequence R u (2 * k + 1))) :
    Odd (sequence R u (2 * k + 2)) := by
  by_cases hg : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1
  · have hadd : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) + (2 * k + 3) + R := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add (R := R) (u := u) (n := 2 * k + 1) hg)
    rw [hadd]
    have h2k3 : Odd (2 * k + 3) := ⟨k + 1, by omega⟩
    exact (hodd.add_odd h2k3).add_odd hRodd
  · have hdiv : sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) / (sequence R u (2 * k + 1)).gcd (2 * k + 3) := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div (R := R) (u := u) (n := 2 * k + 1) hg)
    have hmul : (sequence R u (2 * k + 1)).gcd (2 * k + 3) * sequence R u (2 * k + 2) =
        sequence R u (2 * k + 1) := by
      rw [hdiv]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hprod : Odd ((sequence R u (2 * k + 1)).gcd (2 * k + 3) * sequence R u (2 * k + 2)) := by
      rw [hmul]; exact hodd
    exact (Nat.odd_mul.mp hprod).2

private theorem odd_parity_trap {R u N k0 : ℕ} (hRodd : Odd R)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1)
    (hk0 : N ≤ 2 * k0) (hodd : Odd (sequence R u (2 * k0 + 1))) :
    ∀ j : ℕ, Odd (sequence R u (2 * (k0 + j) + 1)) := by
  intro j
  induction j with
  | zero => simpa using hodd
  | succ j ih =>
    have h2 : Odd (sequence R u (2 * (k0 + j) + 2)) := odd_step_preserves_odd hRodd ih
    obtain ⟨_, hmul⟩ := even_step_mul hEven (k := k0 + j + 1) (by omega)
    have heq : 2 * (k0 + j + 1) = 2 * (k0 + j) + 2 := by omega
    have hprod : Odd ((sequence R u (2 * (k0 + j + 1))).gcd (2 * (k0 + j + 1) + 2) *
        sequence R u (2 * (k0 + j + 1) + 1)) := by
      rw [hmul, heq]
      exact h2
    have hres := (Nat.odd_mul.mp hprod).2
    simpa [show k0 + (j + 1) = k0 + j + 1 by omega] using hres

private theorem even_of_odd_R {R u N k0 : ℕ} (hRodd : Odd R)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1)
    (hk0 : N ≤ 2 * k0) :
    Even (sequence R u (2 * k0 + 1)) := by
  rcases Nat.even_or_odd (sequence R u (2 * k0 + 1)) with he | ho
  · exact he
  · exfalso
    obtain ⟨m, hmdef⟩ : ∃ m, m = 2 * k0 + 4 := ⟨_, rfl⟩
    have hm4 : 4 ≤ m := by omega
    have hpow : m < 2 ^ m := Nat.lt_two_pow_self
    obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ (m - 1) := ⟨_, rfl⟩
    have h2pow : 2 * M = 2 ^ m := by
      rw [hMdef]
      have hm1 : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm1, pow_succ']
    obtain ⟨k, hkdef⟩ : ∃ k, k = M - 2 := ⟨_, rfl⟩
    have hk_ge : k0 ≤ k := by omega
    have h2k4 : 2 * k + 4 = 2 ^ m := by omega
    have hodd_k : Odd (sequence R u (2 * k + 1)) := by
      have := odd_parity_trap hRodd hEven hk0 ho (k - k0)
      simpa [show k0 + (k - k0) = k by omega] using this
    have hodd_next : Odd (sequence R u (2 * k + 2)) :=
      odd_step_preserves_odd hRodd hodd_k
    have hcop2 : Nat.Coprime (sequence R u (2 * k + 2)) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd_next)
    have hcopm : (sequence R u (2 * k + 2)).gcd (2 ^ m) = 1 :=
      hcop2.pow_right m
    have hne := hEven (2 * k + 2) (by omega) ⟨k + 1, by omega⟩
    rw [show 2 * k + 2 + 2 = 2 ^ m by omega] at hne
    exact hne hcopm

private theorem eq_two_pow_succ_of_even_quot {a q m : ℕ}
    (ha_pos : 0 < a) (ha_lt : a < 2 * 2 ^ (m + 1))
    (hq_even : Even q) (hmul : a.gcd (2 ^ m) * q = a) :
    a = 2 ^ (m + 1) := by
  obtain ⟨j, hjle, hdj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right a (2 ^ m))
  obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hq_even
  have h2j1_dvd_a : 2 ^ (j + 1) ∣ a := by
    refine ⟨t, ?_⟩
    rw [← hmul, hdj, pow_succ]
    ring
  have hjm : j = m := by
    by_contra hne
    have hjlt : j + 1 ≤ m := by omega
    have h2j1_dvd_pow : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hjlt
    have h2j1_dvd_gcd : 2 ^ (j + 1) ∣ a.gcd (2 ^ m) := Nat.dvd_gcd h2j1_dvd_a h2j1_dvd_pow
    rw [hdj] at h2j1_dvd_gcd
    have hle := Nat.le_of_dvd (by positivity) h2j1_dvd_gcd
    have hpow_pos : 0 < 2 ^ j := by positivity
    have hpow_lt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
    omega
  subst hjm
  obtain ⟨c, hc⟩ := h2j1_dvd_a
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · simp at hc; omega
    · exact hpos
  have hc_lt : c < 2 := by
    by_contra hge
    have h2le : 2 ≤ c := by omega
    have : 2 * 2 ^ (j + 1) ≤ a := by
      rw [hc]
      calc 2 * 2 ^ (j + 1) = 2 ^ (j + 1) * 2 := mul_comm _ _
        _ ≤ 2 ^ (j + 1) * c := Nat.mul_le_mul_left _ h2le
    omega
  have hc1 : c = 1 := by omega
  rw [hc, hc1, mul_one]

/-- **Odd-`R` impossibility**: no sequence with odd `R >= 5` can satisfy
all-even-division from some point on. -/
theorem odd_R_impossible {R u N : ℕ} (hR : 4 ≤ R) (hRodd : Odd R) (hu : 0 < u)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1) : False := by
  obtain ⟨K, hKN, hEnv⟩ := linear_envelope hR hEven
  have hEnvEven : ∀ k ≥ K, sequence R u (2 * k + 2) ≤ 4 * k + 2 * R + 2 := by
    intro k hk
    have h1 := odd_step_le R u k
    have h2 := hEnv k hk
    omega
  obtain ⟨m, hmdef⟩ : ∃ m, m = 2 * K + 12 * R + 20 := ⟨_, rfl⟩
  have hm_ge : 20 ≤ m := by omega
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ (m - 1) := ⟨_, rfl⟩
  have h2M : 2 * M = 2 ^ m := by
    rw [hMdef]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm1, pow_succ']
  have hpow_gt : m < 2 ^ m := Nat.lt_two_pow_self
  have hM_bound : K + 6 * R + 10 ≤ M := by omega
  have h4M : 4 ∣ 2 * M := by
    have hm2 : 2 ≤ m := by omega
    have hpow2 : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm2
    simpa [h2M] using hpow2
  obtain ⟨k, hkdef⟩ : ∃ k, k = M - 2 := ⟨_, rfl⟩
  have hk2_ge : K ≤ k - 2 := by omega
  have hk1_ge : K ≤ k - 1 := by omega
  have hk_ge : K ≤ k := by omega
  -- Step 1: at modulus 2k + 4 = 2^m, we force a (2k + 2) = 4 * M = 2^(m+1).
  obtain ⟨_, hmul1⟩ := even_step_mul hEven (k := k + 1) (by omega)
  have heven_q1 : Even (sequence R u (2 * (k + 1) + 1)) :=
    even_of_odd_R hRodd hEven (k0 := k + 1) (by omega)
  have hpos1 : 0 < sequence R u (2 * k + 2) :=
    OMA.R_oeis_a262922_R3_H1_R3.AllTrue.pos hu _
  have hpow1 : 2 ^ (m + 1) = 4 * M := by rw [pow_succ, ← h2M]; ring
  have hlt1 : sequence R u (2 * k + 2) < 2 * 2 ^ (m + 1) := by
    have hb := hEnvEven k hk_ge
    omega
  have ha2k2 : sequence R u (2 * k + 2) = 4 * M := by
    have hmul1' : (sequence R u (2 * k + 2)).gcd (2 ^ m) *
        sequence R u (2 * (k + 1) + 1) = sequence R u (2 * k + 2) := by
      have hidx1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have hidx2 : 2 * k + 2 + 2 = 2 ^ m := by omega
      have hidx3 : 2 * k + 2 + 1 = 2 * (k + 1) + 1 := by omega
      rw [hidx1, hidx2, hidx3] at hmul1
      exact hmul1
    have heq := eq_two_pow_succ_of_even_quot hpos1 hlt1 heven_q1 hmul1'
    omega
  -- Step 2: odd step 2k + 1 must add, giving a (2k + 1) = 2 * M + 1 - R.
  have ha2k1 : sequence R u (2 * k + 1) = 2 * M + 1 - R := by
    have hbd := hEnv k hk_ge
    have hg1 : (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 := by
      by_contra hne
      have hdiv : sequence R u (2 * k + 2) =
          sequence R u (2 * k + 1) / (sequence R u (2 * k + 1)).gcd (2 * k + 3) := by
        simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
               show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
          (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div (R := R) (u := u) (n := 2 * k + 1) hne)
      have hle : sequence R u (2 * k + 2) ≤ sequence R u (2 * k + 1) := by
        rw [hdiv]; exact Nat.div_le_self _ _
      omega
    have hadd : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add (R := R) (u := u) (n := 2 * k + 1) hg1)
    omega
  -- Step 3: even step 2k has divisor 2, giving a (2k) = 4 * M + 2 - 2 * R.
  have ha2k : sequence R u (2 * k) = 4 * M + 2 - 2 * R := by
    obtain ⟨hd2, hmul2⟩ := even_step_mul hEven (k := k) (by omega)
    have hbd : sequence R u (2 * k) ≤ 4 * (k - 1) + 2 * R + 2 := by
      simpa [show 2 * (k - 1) + 2 = 2 * k by omega] using hEnvEven (k - 1) hk1_ge
    have hd_lt : (sequence R u (2 * k)).gcd (2 * k + 2) < 3 := by
      by_contra hge
      have h3 : 3 ≤ (sequence R u (2 * k)).gcd (2 * k + 2) := by omega
      have h3mul : 3 * sequence R u (2 * k + 1) ≤ sequence R u (2 * k) := by
        calc 3 * sequence R u (2 * k + 1)
            ≤ (sequence R u (2 * k)).gcd (2 * k + 2) * sequence R u (2 * k + 1) :=
              Nat.mul_le_mul_right _ h3
          _ = sequence R u (2 * k) := hmul2
      omega
    have hd_eq : (sequence R u (2 * k)).gcd (2 * k + 2) = 2 := by omega
    rw [hd_eq, ha2k1] at hmul2
    omega
  -- Step 4: odd step 2(k-1) + 1 must add, giving a (2(k-1) + 1) = 2 * M + 5 - 3 * R.
  have ha2km1 : sequence R u (2 * (k - 1) + 1) = 2 * M + 5 - 3 * R := by
    have hbd := hEnv (k - 1) hk1_ge
    have hg2 : (sequence R u (2 * (k - 1) + 1)).gcd (2 * (k - 1) + 3) = 1 := by
      by_contra hne
      have hdiv : sequence R u (2 * k) =
          sequence R u (2 * (k - 1) + 1) /
            (sequence R u (2 * (k - 1) + 1)).gcd (2 * (k - 1) + 3) := by
        simpa [show 2 * (k - 1) + 1 + 1 = 2 * k by omega,
               show 2 * (k - 1) + 1 + 2 = 2 * (k - 1) + 3 by omega] using
          (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div
            (R := R) (u := u) (n := 2 * (k - 1) + 1) hne)
      have hle : sequence R u (2 * k) ≤ sequence R u (2 * (k - 1) + 1) := by
        rw [hdiv]; exact Nat.div_le_self _ _
      omega
    have hadd : sequence R u (2 * k) =
        sequence R u (2 * (k - 1) + 1) + (2 * (k - 1) + 3) + R := by
      simpa [show 2 * (k - 1) + 1 + 1 = 2 * k by omega,
             show 2 * (k - 1) + 1 + 2 = 2 * (k - 1) + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add
          (R := R) (u := u) (n := 2 * (k - 1) + 1) hg2)
    omega
  -- Step 5: even step 2(k-1) has divisor 2, giving a (2(k-1)) = 4 * M + 10 - 6 * R.
  obtain ⟨hd3, hmul3⟩ := even_step_mul hEven (k := k - 1) (by omega)
  have hbd3 : sequence R u (2 * (k - 1)) ≤ 4 * (k - 2) + 2 * R + 2 := by
    simpa [show 2 * (k - 2) + 2 = 2 * (k - 1) by omega] using hEnvEven (k - 2) hk2_ge
  have hd3_lt : (sequence R u (2 * (k - 1))).gcd (2 * (k - 1) + 2) < 3 := by
    by_contra hge
    have h3 : 3 ≤ (sequence R u (2 * (k - 1))).gcd (2 * (k - 1) + 2) := by omega
    have h3mul : 3 * sequence R u (2 * (k - 1) + 1) ≤ sequence R u (2 * (k - 1)) := by
      calc 3 * sequence R u (2 * (k - 1) + 1)
          ≤ (sequence R u (2 * (k - 1))).gcd (2 * (k - 1) + 2) *
              sequence R u (2 * (k - 1) + 1) := Nat.mul_le_mul_right _ h3
        _ = sequence R u (2 * (k - 1)) := hmul3
    omega
  have hd3_eq : (sequence R u (2 * (k - 1))).gcd (2 * (k - 1) + 2) = 2 := by omega
  have ha2km2 : sequence R u (2 * (k - 1)) = 4 * M + 10 - 6 * R := by
    rw [hd3_eq, ha2km1] at hmul3
    omega
  -- Step 6: mod 4 contradiction: both a (2(k-1)) and 2(k-1) + 2 = 2M - 4 are divisible by 4.
  obtain ⟨t, ht⟩ := hRodd
  have h4_val : 4 ∣ sequence R u (2 * (k - 1)) := by
    refine ⟨M + 1 - 3 * t, ?_⟩
    omega
  have h4_mod : 4 ∣ 2 * (k - 1) + 2 := by
    obtain ⟨q, hq⟩ := h4M
    refine ⟨q - 1, ?_⟩
    omega
  have h4_gcd : 4 ∣ (sequence R u (2 * (k - 1))).gcd (2 * (k - 1) + 2) :=
    Nat.dvd_gcd h4_val h4_mod
  rw [hd3_eq] at h4_gcd
  omega

/-! ## Structural lemmas for the remaining even-`R` regime -/

/-- Under all-even-division, infinitely many odd steps must add. -/
theorem infinitely_many_odd_add {R u N : ℕ} (hu : 0 < u)
    (hEven : ∀ n ≥ N, Even n → (sequence R u n).gcd (n + 2) ≠ 1) :
    ∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 := by
  intro M
  by_contra h
  push Not at h
  have hall : ∀ n ≥ max N (2 * M), (sequence R u n).gcd (n + 2) ≠ 1 := by
    intro n hn
    rcases Nat.even_or_odd n with he | ho
    · exact hEven n (le_trans (le_max_left _ _) hn) he
    · obtain ⟨k, rfl⟩ := ho
      have hk : M ≤ k := by
        have := le_trans (le_max_right N (2 * M)) hn
        omega
      simpa [show 2 * k + 1 + 2 = 2 * k + 3 by omega] using h k hk
  exact OMA.R_oeis_a262922_R3_H1_R3.AllTrue.no_all_div hu hall

private theorem exists_gap_zero {R u K2 : ℕ}
    (hEnv : ∀ k ≥ K2, sequence R u (2 * k + 1) ≤ 2 * k + R - 1)
    (hStep : ∀ k ≥ K2,
      2 * sequence R u (2 * (k + 1) + 1) = sequence R u (2 * k + 1) + (2 * k + 3) + R) :
    ∀ g k0 : ℕ, K2 ≤ k0 →
      (2 * k0 + R - 1) - sequence R u (2 * k0 + 1) = g →
      ∃ K3, K2 ≤ K3 ∧ sequence R u (2 * K3 + 1) = 2 * K3 + R - 1 := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro k0 hk0 hg
    rcases Nat.eq_zero_or_pos g with rfl | hpos
    · have hle := hEnv k0 hk0
      exact ⟨k0, hk0, by omega⟩
    · have hs := hStep k0 hk0
      have hle1 := hEnv (k0 + 1) (by omega)
      have hlt : (2 * (k0 + 1) + R - 1) - sequence R u (2 * (k0 + 1) + 1) < g := by omega
      exact ih _ hlt (k0 + 1) (by omega) rfl

/-- In the pure alternating `D A D A …` regime for `R >= 4`, the even-step divisor
cannot eventually stay equal to `2`: infinitely many even steps divide by at least `3`. -/
theorem infinitely_many_even_div_ge_three {R u K : ℕ} (hR : 4 ≤ R)
    (hEnv : ∀ k ≥ K, sequence R u (2 * k + 1) ≤ 2 * k + R - 1)
    (hEven : ∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1)
    (hOddAdd : ∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    ∀ M, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 2)).gcd (2 * k + 4) := by
  intro M
  by_contra h
  push Not at h
  set K2 : ℕ := max K M
  have hStep : ∀ k ≥ K2,
      2 * sequence R u (2 * (k + 1) + 1) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
    intro k hk
    have hkK : K ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M ≤ k := le_trans (le_max_right _ _) hk
    have hadd : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add
          (R := R) (u := u) (n := 2 * k + 1) (hOddAdd k hkK))
    have hgne : (sequence R u (2 * k + 2)).gcd (2 * k + 4) ≠ 1 := by
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega,
             show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using hEven (k + 1) (by omega)
    have hgpos : 0 < (sequence R u (2 * k + 2)).gcd (2 * k + 4) :=
      Nat.gcd_pos_of_pos_right _ (by omega)
    have hglt : (sequence R u (2 * k + 2)).gcd (2 * k + 4) < 3 := h k hkM
    have hgeq : (sequence R u (2 * k + 2)).gcd (2 * k + 4) = 2 := by omega
    have hdiv : sequence R u (2 * (k + 1) + 1) =
        sequence R u (2 * k + 2) / (sequence R u (2 * k + 2)).gcd (2 * k + 4) := by
      simpa [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega,
             show 2 * k + 2 + 2 = 2 * k + 4 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_div
          (R := R) (u := u) (n := 2 * k + 2) hgne)
    have hmul : (sequence R u (2 * k + 2)).gcd (2 * k + 4) *
        sequence R u (2 * (k + 1) + 1) = sequence R u (2 * k + 2) := by
      rw [hdiv]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [hgeq, hadd] at hmul
    exact hmul
  have hEnv2 : ∀ k ≥ K2, sequence R u (2 * k + 1) ≤ 2 * k + R - 1 :=
    fun k hk => hEnv k (le_trans (le_max_left _ _) hk)
  obtain ⟨K3, hK3, hEq3⟩ :=
    exists_gap_zero hEnv2 hStep ((2 * K2 + R - 1) - sequence R u (2 * K2 + 1)) K2 le_rfl rfl
  have hLock : ∀ k ≥ K3, sequence R u (2 * k + 1) = 2 * k + R - 1 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = K3 + j := ⟨k - K3, by omega⟩
    induction j with
    | zero => simpa using hEq3
    | succ j ih =>
      have hs := hStep (K3 + j) (by omega)
      have hp := ih (by omega)
      have heq : K3 + (j + 1) = K3 + j + 1 := by omega
      rw [heq]
      omega
  by_cases hR4 : R = 4
  · subst hR4
    have hval := hLock K3 le_rfl
    have hg1 := hOddAdd K3 (le_trans (le_max_left _ _) hK3)
    rw [hval, show 2 * K3 + 4 - 1 = 2 * K3 + 3 by omega, Nat.gcd_self] at hg1
    omega
  · have hR5 : 5 ≤ R := by omega
    obtain ⟨k, hkdef⟩ : ∃ k, k = (K3 + 2) * (R - 3) - 2 := ⟨_, rfl⟩
    have hsub : 2 * (K3 + 2) ≤ (K3 + 2) * (R - 3) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (K3 + 2) (by omega : 2 ≤ R - 3)
    have hk_ge : K3 ≤ k := by omega
    have hkM : M ≤ k := le_trans (le_max_right K M) (le_trans hK3 hk_ge)
    have hkK : K ≤ k := le_trans (le_max_left K M) (le_trans hK3 hk_ge)
    have hval := hLock k hk_ge
    have hadd : sequence R u (2 * k + 2) = sequence R u (2 * k + 1) + (2 * k + 3) + R := by
      simpa [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
             show 2 * k + 1 + 2 = 2 * k + 3 by omega] using
        (OMA.R_oeis_a262922_R3_H1_R3.AllTrue.step_add
          (R := R) (u := u) (n := 2 * k + 1) (hOddAdd k hkK))
    have h2k4 : 2 * k + 4 = 2 * (R - 3) * (K3 + 2) := by
      have hge2 : 2 ≤ (K3 + 2) * (R - 3) := by omega
      rw [hkdef]
      zify [hge2, show 3 ≤ R by omega]
      ring
    have hdv_mod : 2 * (R - 3) ∣ 2 * k + 4 := ⟨K3 + 2, h2k4⟩
    have hdv_val : 2 * (R - 3) ∣ sequence R u (2 * k + 2) := by
      refine ⟨2 * (K3 + 2) + 1, ?_⟩
      rw [hadd, hval]
      calc (2 * k + R - 1) + (2 * k + 3) + R
          = 2 * (2 * k + 4) + 2 * (R - 3) := by omega
        _ = 2 * (2 * (R - 3) * (K3 + 2)) + 2 * (R - 3) := by rw [h2k4]
        _ = 2 * (R - 3) * (2 * (K3 + 2) + 1) := by ring
    have hdv_gcd : 2 * (R - 3) ∣ (sequence R u (2 * k + 2)).gcd (2 * k + 4) :=
      Nat.dvd_gcd hdv_val hdv_mod
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hdv_gcd
    have hlt := h k hkM
    omega

/-! ## The reduction -/

/-- Even `R >= 4`, sharp linear envelope `a (2k+1) <= 2k + R - 1`, every even step divides,
every odd step adds (pure alternating `D A D A ...`), and infinitely many even steps divide
by at least `3`. -/
def H1 : Prop :=
  ∀ (R u K : ℕ), 4 ≤ R → Even R → 0 < u →
    (∀ k ≥ K, sequence R u (2 * k + 1) ≤ 2 * k + R - 1) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ k ≥ K, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M, ∃ k ≥ M, 3 ≤ (sequence R u (2 * k + 2)).gcd (2 * k + 4)) →
    False

/-- Even `R >= 4`, sharp linear envelope `a (2k+1) <= 2k + R - 1`, every even step divides,
and odd steps both add and divide infinitely often. -/
def H2 : Prop :=
  ∀ (R u K : ℕ), 4 ≤ R → Even R → 0 < u →
    (∀ k ≥ K, sequence R u (2 * k + 1) ≤ 2 * k + R - 1) →
    (∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) →
    (∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1) →
    False

/-- **The reduction**. -/
theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3.H1 := by
  intro h1 h2 R u N hR hu _hA hEven
  rcases Nat.even_or_odd R with hReven | hRodd
  · obtain ⟨K, hKN, hEnv⟩ := linear_envelope hR hEven
    have hEvenK : ∀ k ≥ K, (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 :=
      fun k hk => hEven (2 * k) (by omega) ⟨k, by omega⟩
    have hInfAdd : ∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 :=
      infinitely_many_odd_add hu hEven
    by_cases hInfDiv : ∀ M, ∃ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) ≠ 1
    · exact h2 R u K hR hReven hu hEnv hEvenK hInfAdd hInfDiv
    · push Not at hInfDiv
      obtain ⟨M, hAllAddM⟩ := hInfDiv
      set K' : ℕ := max K M
      have hEnv' : ∀ k ≥ K', sequence R u (2 * k + 1) ≤ 2 * k + R - 1 :=
        fun k hk => hEnv k (le_trans (le_max_left _ _) hk)
      have hEven' : ∀ k ≥ K', (sequence R u (2 * k)).gcd (2 * k + 2) ≠ 1 :=
        fun k hk => hEvenK k (le_trans (le_max_left _ _) hk)
      have hOddAdd' : ∀ k ≥ K', (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1 :=
        fun k hk => hAllAddM k (le_trans (le_max_right _ _) hk)
      have hGe3 := infinitely_many_even_div_ge_three hR hEnv' hEven' hOddAdd'
      exact h1 R u K' hR hReven hu hEnv' hEven' hOddAdd' hGe3
  · exact odd_R_impossible hR hRodd hu hEven

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1
