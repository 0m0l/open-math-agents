import OMAReductions.R_Erdos396_erdos_396_R37
import Mathlib

/-! For `n < p * p`, Legendre gives `v_p(n!) = n / p`, so `v_p(n (n-1) ... (n-k)) = n / p - (n-k-1) / p`,
which is at most 1 when `k < p`; and Kummer (`Nat.factorization_choose'` with bound 2) gives
`v_p(centralBinom n) = [p ≤ 2 (n % p)]`, which for `m p ≤ n < (m+1) p` is `[(2m+1) p ≤ 2n]`.
The divisibility equivalence then follows from `Nat.factorization_le_iff_dvd`, sorting each prime
above the cutoff into the band `m = n / p ≤ M`. -/

namespace E396R37H1

theorem fact_small {n p : ℕ} (hp : p.Prime) (hn : n < p * p) :
    (n.factorial).factorization p = n / p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by norm_num) (by rw [pow_two]; exact hn)
  rw [Nat.factorization_factorial hp hlog, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton, pow_one]

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem vdf {k n p : ℕ} (hp : p.Prime) (hkn : k < n) (hn : n < p * p) :
    (n.descFactorial (k + 1)).factorization p = n / p - (n - (k + 1)) / p := by
  have h := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have h2 := congrArg (fun x => x.factorization p) h
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (dfne hkn), Finsupp.add_apply,
    fact_small hp hn, fact_small hp (by omega)] at h2
  omega

theorem vdf_le {k n p : ℕ} (hp : p.Prime) (hkn : k < n) (hkp : k < p) (hn : n < p * p) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rw [vdf hp hkn hn]
  have hp0 : 0 < p := hp.pos
  have h1 : n / p * p ≤ n := Nat.div_mul_le_self n p
  have h2 : (n / p - 1) * p ≤ n - (k + 1) := by
    rw [Nat.sub_one_mul]; omega
  have h3 : n / p - 1 ≤ (n - (k + 1)) / p := (Nat.le_div_iff_mul_le hp0).mpr h2
  omega

theorem cb2 {n p : ℕ} (hp : p.Prime) (h : 2 * n < p * p) :
    (n.centralBinom).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  have hlog : Nat.log p (n + n) < 2 :=
    Nat.log_lt_of_lt_pow' (by norm_num) (by rw [pow_two]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog,
    show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton, pow_one, ← two_mul]
  split_ifs <;> simp

theorem part1 (m k n p : ℕ) (hm : 1 ≤ m) (hkn : k < n) (hp : p.Prime) (hmp : 2 * (m + 1) ≤ p)
    (hkp : k < p) (hlo : m * p ≤ n) (hhi : n < (m + 1) * p) :
    (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have e1 : 2 * (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p hmp
  have e2 : 2 * (m + 1) * p = 2 * ((m + 1) * p) := mul_assoc _ _ _
  have e4 : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hq : n / p = m := Nat.div_eq_of_lt_le hlo hhi
  have hr : p * m + n % p = n := by have := Nat.div_add_mod n p; rwa [hq] at this
  have e3 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
  have e5 : p * m = m * p := mul_comm _ _
  constructor
  · rw [cb2 hp (by omega), e3]
    split_ifs <;> omega
  · exact vdf_le hp hkn hkp (by omega)

end E396R37H1

open E396R37H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R37.H1 := by
  refine ⟨part1, ?_⟩
  intro M k n hM hkn B
  have hBdef : B = max (max k (2 * (M + 1))) (n / (M + 1)) := rfl
  have hne := dfne hkn
  rw [← Nat.factorization_le_iff_dvd hne (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun m hm1 hmM p hp hB hlo hhi hdvd => ?_, fun p hp _ => h p⟩
    rw [hBdef, max_lt_iff, max_lt_iff] at hB
    obtain ⟨⟨hkp, hMp⟩, -⟩ := hB
    have e3 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
    have e6 : (m + 1) * p = m * p + p := by ring
    have hn : n < (m + 1) * p := by omega
    have hmM' : 2 * (m + 1) ≤ p := by omega
    obtain ⟨hc, -⟩ := part1 m k n p hm1 hkn hp hmM' hkp hlo hn
    rw [if_neg (by omega)] at hc
    have h0 := h p
    rw [hc] at h0
    have h1 := (hp.pow_dvd_iff_le_factorization hne).mp (by rw [pow_one]; exact hdvd)
    omega
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hpB : p ≤ B
      · exact h2 p hp hpB
      · push_neg at hpB
        have hpB' := hpB
        rw [hBdef, max_lt_iff, max_lt_iff] at hpB'
        obtain ⟨⟨hkp, hMp⟩, hnp⟩ := hpB'
        have hp0 : 0 < p := hp.pos
        have hn1 : n < p * (M + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp hnp
        have e7 : p * (M + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
        have hpp : n < p * p := by omega
        obtain ⟨m, hmdef⟩ : ∃ m, m = n / p := ⟨_, rfl⟩
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · rw [vdf hp hkn hpp, ← hmdef, hm0, Nat.zero_sub]
          exact Nat.zero_le _
        · have hlo : m * p ≤ n := hmdef ▸ Nat.div_mul_le_self n p
          have hhi : n < (m + 1) * p := by
            have := (Nat.div_lt_iff_lt_mul hp0).mp (show n / p < m + 1 by omega)
            exact this
          have hmM : m ≤ M := by
            have := (Nat.div_lt_iff_lt_mul hp0).mpr (show n < (M + 1) * p by rw [mul_comm]; exact hn1)
            omega
          by_cases hc : 2 * n < (2 * m + 1) * p
          · have hnd := h1 m hm0 hmM p hp hpB hlo hc
            rw [Nat.factorization_eq_zero_of_not_dvd hnd]
            exact Nat.zero_le _
          · obtain ⟨hcb, hdf⟩ := part1 m k n p hm0 hkn hp (by omega) hkp hlo hhi
            rw [hcb, if_pos (by omega)]
            exact hdf
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
