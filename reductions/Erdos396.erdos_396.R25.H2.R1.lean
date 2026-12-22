import OMAReductions.R_Erdos396_erdos_396_R25

namespace OMA.R_Erdos396_erdos_396_R25_H2_R1

open Finset

/-- A block of m trailing maximal digits pays for the entire small-prime loss. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → p ^ m ∣ n + 1 →
    3 * n.factorial.factorization p ≤
      (2 * n).factorial.factorization p + (n - m).factorial.factorization p

/-- Find an interval ending just before a common multiple of small prime powers.
For each larger prime hitting the interval, require a carry at its square. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → p ≤ n → n % p < m →
      p ^ 2 ≤ 2 * (n % (p ^ 2)))

lemma level {n m d c l : ℕ} (hd : 0 < d) (hc : c * d ≤ 2 * (n % d))
    (hl : m ≤ l * d + n % d) :
    3 * (n / d) + c ≤ 2 * n / d + (n - m) / d + l := by
  have e := Nat.div_add_mod n d
  rw [Nat.mul_comm d] at e
  have a : 2 * (n / d) + c ≤ 2 * n / d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.add_mul, Nat.mul_assoc]
    omega
  have b : n / d - l ≤ (n - m) / d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.sub_mul]
    omega
  omega

lemma extend {n m p b : ℕ} (hp : p.Prime) (hr : m ≤ n % (p ^ b))
    (hs : 3 * (∑ i ∈ Ico 1 (b + 1), n / p ^ i) ≤
      (∑ i ∈ Ico 1 (b + 1), 2 * n / p ^ i) +
      ∑ i ∈ Ico 1 (b + 1), (n - m) / p ^ i) :
    3 * n.factorial.factorization p ≤
      (2 * n).factorial.factorization p + (n - m).factorial.factorization p := by
  let t := b + 1 + Nat.log p (2 * n) + 1
  have ht : b + 1 ≤ t := by unfold t; omega
  have hlog : Nat.log p (2 * n) < t := by unfold t; omega
  have hn : Nat.log p n < t := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog
  have hm : Nat.log p (n - m) < t := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hn
  have tail : 3 * (∑ i ∈ Ico (b + 1) t, n / p ^ i) ≤
      (∑ i ∈ Ico (b + 1) t, 2 * n / p ^ i) +
      ∑ i ∈ Ico (b + 1) t, (n - m) / p ^ i := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hbi : b ≤ i := by have := (mem_Ico.mp hi).1; omega
    have r : m ≤ n % (p ^ i) := by
      rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hbi)] at hr
      exact hr.trans (Nat.mod_le _ _)
    simpa using level (n := n) (m := m) (d := p ^ i) (c := 0) (l := 0)
      (pow_pos hp.pos _) (by simp) (by simpa using r)
  rw [Nat.factorization_factorial hp hn, Nat.factorization_factorial hp hlog,
    Nat.factorization_factorial hp hm, ← sum_Ico_consecutive _ (Nat.le_add_left 1 b) ht,
    ← sum_Ico_consecutive (fun i => 2 * n / p ^ i) (Nat.le_add_left 1 b) ht,
    ← sum_Ico_consecutive (fun i => (n - m) / p ^ i) (Nat.le_add_left 1 b) ht]
  omega

lemma small : H1 := by
  intro m n p _ hp h
  have digit (i : ℕ) (hi : i ≤ m) : n % (p ^ i) + 1 = p ^ i := by
    have hd := dvd_trans (pow_dvd_pow p hi) h
    have he := Nat.mod_eq_zero_of_dvd hd
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero i hp.ne_zero)
    rw [hj] at he ⊢
    exact congrArg Nat.succ (Nat.succ_mod_succ_eq_zero_iff.mp he)
  apply extend (b := m) hp
  · have := digit m le_rfl
    have : m < p ^ m := Nat.lt_pow_self hp.one_lt
    omega
  have hsum := sum_le_sum (s := Ico 1 (m + 1)) (fun i hi =>
    level (n := n) (m := m) (d := p ^ i) (c := 1) (l := m / p ^ i)
      (pow_pos hp.pos _) (by
        have hi' := mem_Ico.mp hi
        have := digit i (by omega)
        have hpi : 2 ≤ p ^ i := hp.two_le.trans (Nat.le_self_pow (by omega) _)
        rw [one_mul]; omega) (by
        have hi' := mem_Ico.mp hi
        have := digit i (by omega)
        have e := Nat.div_add_mod m (p ^ i)
        rw [Nat.mul_comm (p ^ i)] at e
        have := Nat.mod_lt m (pow_pos hp.pos i)
        omega))
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, Nat.add_sub_cancel,
    smul_eq_mul, mul_one] at hsum
  have bound := (Nat.geom_sum_Ico_le hp.two_le m (m + 1)).trans (Nat.div_le_self _ _)
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R25.H2 := by
  intro hs he k
  obtain ⟨n, hn, ha, hb⟩ := he (k + 1) (by omega)
  refine ⟨n, hn, ?_⟩
  intro p hp hpn
  by_cases h : p ≤ 2 * (k + 1)
  · exact hs _ _ _ hn hp (ha p hp h)
  by_cases hr : n % p < k + 1
  · have hc := hb p hp (by omega) hpn hr
    have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
    have r : k + 1 ≤ n % (p ^ 2) := by omega
    apply extend hp r
    have a := level (n := n) (m := k + 1) (d := p) (c := 0) (l := 1)
      hp.pos (by simp) (by rw [one_mul]; omega)
    have b := level (n := n) (m := k + 1) (d := p ^ 2) (c := 1) (l := 0)
      (pow_pos hp.pos _) (by simpa using hc) (by simpa using r)
    simp only [sum_Ico_succ_top (show 1 ≤ 2 by decide), sum_Ico_succ_top (show 1 ≤ 1 by decide),
      Ico_self, sum_empty, zero_add, pow_one]
    omega
  · apply extend (b := 1) hp (by simpa using le_of_not_gt hr)
    simpa [sum_Ico_succ_top] using level (n := n) (m := k + 1) (d := p) (c := 0) (l := 0)
      hp.pos (by simp) (by simpa using le_of_not_gt hr)

end OMA.R_Erdos396_erdos_396_R25_H2_R1
