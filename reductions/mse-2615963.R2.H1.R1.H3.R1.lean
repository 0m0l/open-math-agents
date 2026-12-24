import OMAReductions.R_mse_2615963_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R2_H1_R1_H3_R1

def H1 : Prop := ∀ n k : ℕ, Squarefree n →
    n.primeFactors.card % 4 = 1 →
    (∀ p ∈ n.primeFactors, p % 4 = 3) →
    4 ∣ k →
    ∑ p ∈ n.primeFactors, n / p = k * n + 1 →
    (n.primeFactors.card + k) % 16 = 1 ∧
      (∑ p ∈ n.primeFactors, p) % 16 = (n + k) % 16 ∧
      (¬ (3 ∣ n) → (∑ p ∈ n.primeFactors, p) % 48 = (n + k) % 48)

def H2 : Prop := ∀ n : ℕ, 0 < n →
    ((∀ p ∈ n.primeFactors, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
      (4 * n < ∑ p ∈ n.primeFactors, n / p → 10 ^ 22 ≤ n.primeFactors.card) ∧
      (8 * n < ∑ p ∈ n.primeFactors, n / p → 10 ^ 48 ≤ n.primeFactors.card)) ∧
    ((∀ p ∈ n.primeFactors, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
      4 * n < ∑ p ∈ n.primeFactors, n / p → 10 ^ 24 ≤ n.primeFactors.card) ∧
    ((∀ p ∈ n.primeFactors,
        p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
          p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59) →
      (4 * n < ∑ p ∈ n.primeFactors, n / p → 10 ^ 11 ≤ n.primeFactors.card) ∧
      (8 * n < ∑ p ∈ n.primeFactors, n / p → 10 ^ 24 ≤ n.primeFactors.card))

def H3 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → Squarefree n →
    3 ∣ n → ¬ (5 ∣ n) → n % 36 = 3 →
    ((∃ p ∈ n.primeFactors, p % 60 = 11) → n % 180 = 111) →
    10 ^ 22 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
    (∀ p ∈ n.primeFactors, 2 * p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∀ p ∈ n.primeFactors, ¬ ((p + 1) ∣ (n - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧
      (n.primeFactors.card + k) % 16 = 1 ∧
      (∑ p ∈ n.primeFactors, p) % 16 = (n + k) % 16 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      (8 ≤ k → 10 ^ 48 ≤ n.primeFactors.card) ∧
      ∑ p ∈ n.primeFactors, n / p = k * n + 1) →
    (∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q) ∧ (∀ r ∈ n.primeFactors.erase q, r ≤ p) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A * (p * q) + 1 = (n / (p * q)) * (p + q) ∧
        n / (p * q) < A * p ∧ A * p < 2 * (n / (p * q)) ∧
        (A * p - n / (p * q)) * (A * q - n / (p * q)) = (n / (p * q)) ^ 2 - A) →
    False

def H4 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → Squarefree n →
    ¬ (3 ∣ n) → ¬ (5 ∣ n) → (n % 12 = 7 ∨ n % 12 = 11) →
    10 ^ 11 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 7 ≤ p ∧
      (p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
        p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59)) →
    (n % 12 = 7 → ∃ p ∈ n.primeFactors, p % 12 = 7) →
    (n % 12 = 11 →
      (∀ p ∈ n.primeFactors, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) ∧
      10 ^ 24 ≤ n.primeFactors.card) →
    (∀ p ∈ n.primeFactors, 2 * p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∀ p ∈ n.primeFactors, ¬ ((p + 1) ∣ (n - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧
      (n.primeFactors.card + k) % 16 = 1 ∧
      (∑ p ∈ n.primeFactors, p) % 48 = (n + k) % 48 ∧
      (n % 12 = 11 → (n.primeFactors.card + k) % 48 = 1) ∧
      (8 ≤ k → 10 ^ 24 ≤ n.primeFactors.card) ∧
      ∑ p ∈ n.primeFactors, n / p = k * n + 1) →
    (∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q) ∧ (∀ r ∈ n.primeFactors.erase q, r ≤ p) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A * (p * q) + 1 = (n / (p * q)) * (p + q) ∧
        n / (p * q) < A * p ∧ A * p < 2 * (n / (p * q)) ∧
        (A * p - n / (p * q)) * (A * q - n / (p * q)) = (n / (p * q)) ^ 2 - A) →
    False

lemma sum_mod_nine_of_six (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x % 9 = 6) :
    (∑ x ∈ s, f x) % 9 = (6 * s.card) % 9 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    have ha6 := hf a (Finset.mem_cons_self a s)
    have hih := ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    omega

lemma prod_mod_three_of_two (s : Finset ℕ) (h2 : ∀ p ∈ s, p % 3 = 2) :
    (∏ p ∈ s, p) % 3 = if s.card % 2 = 0 then 1 else 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha2 := h2 a (Finset.mem_cons_self a s)
    have hih := ih fun p hp => h2 p (Finset.mem_cons_of_mem hp)
    rw [Finset.prod_cons, Nat.mul_mod, hih, Finset.card_cons, ha2]
    split_ifs <;> omega

lemma sum_mod_three_of_two (s : Finset ℕ) (h2 : ∀ p ∈ s, p % 3 = 2) :
    (∑ p ∈ s, p) % 3 = (2 * s.card) % 3 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha2 := h2 a (Finset.mem_cons_self a s)
    have hih := ih fun p hp => h2 p (Finset.mem_cons_of_mem hp)
    rw [Finset.sum_cons, Finset.card_cons]
    omega

lemma mod_36_and_27_of_three_dvd {n k : ℕ} (hn : 1 < n) (h3 : 3 ∣ n)
    (hmod12 : ∀ p ∈ n.primeFactors, p = 3 ∨ p % 12 = 11)
    (hdouble : ∀ p ∈ n.primeFactors, 2 * p * (p - 1) ∣ (n / p - 1))
    (hsum : ∑ p ∈ n.primeFactors, n / p = k * n + 1) :
    n % 36 = 3 ∧ n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 := by
  have hn0 : n ≠ 0 := by omega
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  have h12 : 12 ∣ (n / 3 - 1) := by simpa using hdouble 3 h3_mem
  have hdiv3_pos : 1 ≤ n / 3 := Nat.div_pos (Nat.le_of_dvd (by omega) h3) (by decide)
  have hmul3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3
  have hn36 : n % 36 = 3 := by
    obtain ⟨c, hc⟩ := h12
    omega
  have hcard_pos : 1 ≤ n.primeFactors.card := Finset.one_le_card.mpr ⟨3, h3_mem⟩
  have hM3 : (n / 3) % 3 = 1 := by omega
  have hterm9 : ∀ p ∈ n.primeFactors.erase 3, (n / p) % 9 = 6 := by
    intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hp_ne3, hp_mem⟩
    have hp12 : p % 12 = 11 := (hmod12 p hp_mem).resolve_left hp_ne3
    have hp_mod3 : p % 3 = 2 := by omega
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_cop3 : Nat.Coprime p 3 := (Nat.coprime_primes hp_prime (by decide)).mpr hp_ne3
    have hp_dvd_M : p ∣ n / 3 :=
      hp_cop3.dvd_of_dvd_mul_left (hmul3.symm ▸ Nat.dvd_of_mem_primeFactors hp_mem)
    have hnp_eq : n / p = 3 * ((n / 3) / p) := by
      conv_lhs => rw [← hmul3]
      exact Nat.mul_div_assoc 3 hp_dvd_M
    have hMdiv_mul : ((n / 3) / p) * p = n / 3 := Nat.div_mul_cancel hp_dvd_M
    have hMdiv_mod3 : ((n / 3) / p) % 3 = 2 := by
      have h1 : (((n / 3) / p) * p) % 3 = 1 := hMdiv_mul.symm ▸ hM3
      rw [Nat.mul_mod, hp_mod3] at h1
      omega
    rw [hnp_eq]
    omega
  have hsum_erase : (∑ p ∈ n.primeFactors.erase 3, n / p) % 9 =
      (6 * (n.primeFactors.erase 3).card) % 9 :=
    sum_mod_nine_of_six (n.primeFactors.erase 3) (fun p => n / p) hterm9
  have hcard_erase : (n.primeFactors.erase 3).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem h3_mem
  rw [hcard_erase] at hsum_erase
  have hsplit : n / 3 + ∑ p ∈ n.primeFactors.erase 3, n / p = k * n + 1 := by
    rw [Finset.add_sum_erase n.primeFactors (fun p => n / p) h3_mem, hsum]
  have hn9 : n % 9 = 3 := by omega
  have hrhs9 : (k * n + 1) % 9 = (3 * k + 1) % 9 := by
    rw [Nat.add_mod, Nat.mul_mod, hn9]
    omega
  have hmod9 : (n / 3 + ∑ p ∈ n.primeFactors.erase 3, n / p) % 9 = (3 * k + 1) % 9 := by
    rw [hsplit, hrhs9]
  exact ⟨hn36, by omega⟩

lemma mod_180_of_p60_eq_11 {n p : ℕ} (hn : 1 < n) (hn36 : n % 36 = 3)
    (hp : p ∈ n.primeFactors) (hp11 : p % 60 = 11)
    (hdouble : 2 * p * (p - 1) ∣ (n / p - 1)) : n % 180 = 111 := by
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have h5_pred : 5 ∣ p - 1 := by omega
  have hpred_dvd : p - 1 ∣ 2 * p * (p - 1) := ⟨2 * p, by ring⟩
  have h5_np : 5 ∣ n / p - 1 := h5_pred.trans (hpred_dvd.trans hdouble)
  have hnp_pos : 1 ≤ n / p :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) (Nat.prime_of_mem_primeFactors hp).pos
  have hnp5 : (n / p) % 5 = 1 := by
    obtain ⟨c, hc⟩ := h5_np
    omega
  have hmul : n / p * p = n := Nat.div_mul_cancel hp_dvd
  have hn5 : n % 5 = 1 := by
    rw [← hmul, Nat.mul_mod, hnp5]
    omega
  omega

lemma two_largest_cofactor_quad {n k : ℕ} (hn : 1 < n)
    (hcard : 3 ≤ n.primeFactors.card)
    (hsum : ∑ r ∈ n.primeFactors, n / r = k * n + 1) :
    ∃ p q : ℕ, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q) ∧ (∀ r ∈ n.primeFactors.erase q, r ≤ p) ∧
      ∃ A : ℕ, 1 ≤ A ∧ A * (p * q) + 1 = (n / (p * q)) * (p + q) ∧
        n / (p * q) < A * p ∧ A * p < 2 * (n / (p * q)) ∧
        (A * p - n / (p * q)) * (A * q - n / (p * q)) = (n / (p * q)) ^ 2 - A := by
  have hne1 : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hne1
  have hq : q ∈ n.primeFactors := Finset.max'_mem n.primeFactors hne1
  have hq_max : ∀ r ∈ n.primeFactors, r ≤ q := fun r hr => Finset.le_max' n.primeFactors r hr
  have hcard_er1 : (n.primeFactors.erase q).card = n.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hq
  have hne2 : (n.primeFactors.erase q).Nonempty := Finset.card_pos.mp (by omega)
  let p := (n.primeFactors.erase q).max' hne2
  have hp_er : p ∈ n.primeFactors.erase q := Finset.max'_mem (n.primeFactors.erase q) hne2
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_er).1
  have hp : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_er).2
  have hp_max : ∀ r ∈ n.primeFactors.erase q, r ≤ p :=
    fun r hr => Finset.le_max' (n.primeFactors.erase q) r hr
  have hpq : p < q := lt_of_le_of_ne (hq_max p hp) hp_ne_q
  let S0 := (n.primeFactors.erase q).erase p
  have hcard_S0 : S0.card = (n.primeFactors.erase q).card - 1 :=
    Finset.card_erase_of_mem hp_er
  have hne3 : S0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r0, hr0⟩ := hne3
  have hr0_ne_p : r0 ≠ p := (Finset.mem_erase.mp hr0).1
  have hr0_erq : r0 ∈ n.primeFactors.erase q := (Finset.mem_erase.mp hr0).2
  have hr0_ne_q : r0 ≠ q := (Finset.mem_erase.mp hr0_erq).1
  have hr0_mem : r0 ∈ n.primeFactors := (Finset.mem_erase.mp hr0_erq).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hp_ne_q
  have hpq_dvd : p * q ∣ n :=
    hpq_cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  let m := n / (p * q)
  have hm_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hS0_dvd_m : ∀ r ∈ S0, r ∣ m := by
    intro r hr
    have hr_ne_p : r ≠ p := (Finset.mem_erase.mp hr).1
    have hr_erq : r ∈ n.primeFactors.erase q := (Finset.mem_erase.mp hr).2
    have hr_ne_q : r ≠ q := (Finset.mem_erase.mp hr_erq).1
    have hr_mem : r ∈ n.primeFactors := (Finset.mem_erase.mp hr_erq).2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hcop_rpq : Nat.Coprime r (p * q) :=
      ((Nat.coprime_primes hr_pr hp_pr).mpr hr_ne_p).mul_right
        ((Nat.coprime_primes hr_pr hq_pr).mpr hr_ne_q)
    have hr_dvd_n : r ∣ m * (p * q) := hm_eq.symm ▸ Nat.dvd_of_mem_primeFactors hr_mem
    exact hcop_rpq.dvd_of_dvd_mul_right hr_dvd_n
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpq_dvd) (Nat.mul_pos hp_pr.pos hq_pr.pos)
  have hm_ge2 : 2 ≤ m :=
    le_trans (Nat.prime_of_mem_primeFactors hr0_mem).two_le
      (Nat.le_of_dvd hm_pos (hS0_dvd_m r0 hr0))
  have hp_ge2 : 2 ≤ p := hp_pr.two_le
  have hnq : n / q = m * p := by
    symm
    apply Nat.eq_div_of_mul_eq_left hq_pr.ne_zero
    calc (m * p) * q = m * (p * q) := by ring
      _ = n := hm_eq
  have hnp : n / p = m * q := by
    symm
    apply Nat.eq_div_of_mul_eq_left hp_pr.ne_zero
    calc (m * q) * p = m * (p * q) := by ring
      _ = n := hm_eq
  have hS0_term : ∀ r ∈ S0, n / r = (m / r) * (p * q) := by
    intro r hr
    have hr_mem : r ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hmr : (m / r) * r = m := Nat.div_mul_cancel (hS0_dvd_m r hr)
    symm
    apply Nat.eq_div_of_mul_eq_left hr_pr.ne_zero
    calc ((m / r) * (p * q)) * r = ((m / r) * r) * (p * q) := by ring
      _ = m * (p * q) := by rw [hmr]
      _ = n := hm_eq
  have hsum_split : ∑ r ∈ n.primeFactors, n / r =
      m * p + m * q + (∑ r ∈ S0, m / r) * (p * q) := by
    have h1 := (Finset.add_sum_erase n.primeFactors (fun r => n / r) hq).symm
    have h2 := (Finset.add_sum_erase (n.primeFactors.erase q) (fun r => n / r) hp_er).symm
    rw [h1, h2, hnq, hnp, Finset.sum_congr rfl hS0_term, ← Finset.sum_mul]
    ring
  set D := ∑ r ∈ S0, m / r
  have heq_D : m * (p + q) + D * (p * q) = (k * m) * (p * q) + 1 := by
    have hsum' := hsum
    rw [hsum_split, ← hm_eq] at hsum'
    linarith
  have hD_lt : D < k * m := by
    have hpq4 : 4 ≤ p + q := by omega
    have hmpq_ge : 2 * 4 ≤ m * (p + q) := Nat.mul_le_mul hm_ge2 hpq4
    by_contra hge
    have hle : k * m ≤ D := Nat.le_of_not_lt hge
    have hmul_le : (k * m) * (p * q) ≤ D * (p * q) := Nat.mul_le_mul_right (p * q) hle
    linarith only [heq_D, hmul_le, hmpq_ge]
  let A := k * m - D
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hApq : A * (p * q) + 1 = m * (p + q) := by
    have hAD : A + D = k * m := Nat.sub_add_cancel (le_of_lt hD_lt)
    have hexp : (A + D) * (p * q) + 1 = (k * m) * (p * q) + 1 := by rw [hAD]
    rw [add_mul] at hexp
    linarith only [heq_D, hexp]
  have hApq_exp : (A * p) * q + 1 = m * p + m * q := by
    calc (A * p) * q + 1 = A * (p * q) + 1 := by ring
      _ = m * (p + q) := hApq
      _ = m * p + m * q := by ring
  have hm_lt_Ap : m < A * p := by
    have hmp_ge4 : 2 * 2 ≤ m * p := Nat.mul_le_mul hm_ge2 hp_ge2
    by_contra hle
    have hAp_le : A * p ≤ m := Nat.le_of_not_lt hle
    have hmul_q : (A * p) * q ≤ m * q := Nat.mul_le_mul_right q hAp_le
    linarith only [hApq_exp, hmul_q, hmp_ge4]
  have hAp_lt_2m : A * p < 2 * m := by
    by_contra hge
    have h2m_le : 2 * m ≤ A * p := Nat.le_of_not_lt hge
    have hmul_q : (2 * m) * q ≤ (A * p) * q := Nat.mul_le_mul_right q h2m_le
    have hmp_lt_mq : m * p < m * q := Nat.mul_lt_mul_of_pos_left hpq hm_pos
    have h2mq : (2 * m) * q = m * q + m * q := by ring
    linarith only [hApq_exp, hmul_q, hmp_lt_mq, h2mq]
  have hm_lt_Aq : m < A * q := by
    have hA_pos : 0 < A := by omega
    have hAp_lt_Aq : A * p < A * q := Nat.mul_lt_mul_of_pos_left hpq hA_pos
    omega
  have hquadZ : ((A : ℤ) * p - m) * ((A : ℤ) * q - m) = (m : ℤ) ^ 2 - A := by
    have hApqZ : (A : ℤ) * ((p : ℤ) * q) + 1 = (m : ℤ) * ((p : ℤ) + q) := by exact_mod_cast hApq
    linear_combination (A : ℤ) * hApqZ
  have hA_le_m2 : A ≤ m ^ 2 := by
    have hpos1 : (1 : ℤ) ≤ (A : ℤ) * p - m := by
      have h1 : (m : ℤ) < (A : ℤ) * p := by exact_mod_cast hm_lt_Ap
      linarith only [h1]
    have hpos2 : (1 : ℤ) ≤ (A : ℤ) * q - m := by
      have h2 : (m : ℤ) < (A : ℤ) * q := by exact_mod_cast hm_lt_Aq
      linarith only [h2]
    have hprod_pos : (1 : ℤ) ≤ ((A : ℤ) * p - m) * ((A : ℤ) * q - m) := by
      simpa using mul_le_mul hpos1 hpos2 (by norm_num) (le_trans (by norm_num) hpos1)
    rw [hquadZ] at hprod_pos
    have hltZ : (A : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by
      push_cast
      linarith only [hprod_pos]
    exact_mod_cast hltZ
  have hquad : (A * p - m) * (A * q - m) = m ^ 2 - A := by
    zify [le_of_lt hm_lt_Ap, le_of_lt hm_lt_Aq, hA_le_m2]
    exact hquadZ
  exact ⟨p, q, hp, hq, hpq, hq_max, hp_max, A, hA1, hApq, hm_lt_Ap, hAp_lt_2m, hquad⟩

lemma mod60_four_of_mod12_11 {p : ℕ} (h12 : p % 12 = 11) (h5 : p % 5 ≠ 0) :
    p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59 := by
  have h5c : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases h5c with h | h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

lemma mod60_eight_of_mod4_3 {p : ℕ} (hp2 : 2 ≤ p) (h4 : p % 4 = 3)
    (h3 : p % 3 ≠ 0) (h5 : p % 5 ≠ 0) :
    7 ≤ p ∧
      (p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
        p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59) := by
  have hp7 : 7 ≤ p := by omega
  refine ⟨hp7, ?_⟩
  have h12 : p % 12 = 7 ∨ p % 12 = 11 := by omega
  have h5c : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rcases h12 with h12 | h12
  · rcases h5c with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · rcases mod60_four_of_mod12_11 h12 h5 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

lemma card_add_k_mod48_of_mod11 {c s n k : ℕ} (hn12 : n % 12 = 11)
    (hs48 : s % 48 = (n + k) % 48) (hs3 : s % 3 = (2 * c) % 3) (h16 : (c + k) % 16 = 1) :
    (c + k) % 48 = 1 := by
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_2615963_R2_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hn hodd hnp hsqf hn4 hn5 hcard_mod4 hcard_28856 hall3
    hmod12 hdouble hnorm hno_plus ⟨k, hk_ge4, hk_dvd4, hsum⟩
  have hn_pos : 0 < n := by omega
  have h16_pkg := h1 n k hsqf hcard_mod4 hall3 hk_dvd4 hsum
  have hquad_pkg := two_largest_cofactor_quad hn (by omega : 3 ≤ n.primeFactors.card) hsum
  have hsum_gt4 : 4 * n < ∑ p ∈ n.primeFactors, n / p := by
    rw [hsum]
    have hle : 4 * n ≤ k * n := Nat.mul_le_mul_right n hk_ge4
    omega
  have hsum_gt8_of : 8 ≤ k → 8 * n < ∑ p ∈ n.primeFactors, n / p := by
    intro hk8
    rw [hsum]
    have hle : 8 * n ≤ k * n := Nat.mul_le_mul_right n hk8
    omega
  by_cases h3n : 3 ∣ n
  · obtain ⟨hn36, hn27⟩ := mod_36_and_27_of_three_dvd hn h3n (hmod12 h3n) hdouble hsum
    have hres60 : ∀ p ∈ n.primeFactors,
        p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59 := by
      intro p hp
      rcases hmod12 h3n p hp with rfl | hp12
      · exact Or.inl rfl
      · right
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hp5 : p % 5 ≠ 0 := fun h0 => hn5 ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
        exact mod60_four_of_mod12_11 hp12 hp5
    have h180_imp : (∃ p ∈ n.primeFactors, p % 60 = 11) → n % 180 = 111 := by
      rintro ⟨p, hp, hp11⟩
      exact mod_180_of_p60_eq_11 hn hn36 hp hp11 (hdouble p hp)
    have hcard_22 : 10 ^ 22 ≤ n.primeFactors.card :=
      ((h2 n hn_pos).1 hres60).1 hsum_gt4
    have hcard_48_of : 8 ≤ k → 10 ^ 48 ≤ n.primeFactors.card := fun hk8 =>
      ((h2 n hn_pos).1 hres60).2 (hsum_gt8_of hk8)
    exact h3 n hn hodd hnp hsqf h3n hn5 hn36 h180_imp hcard_22 hres60 hdouble hnorm hno_plus
      ⟨k, hk_ge4, hk_dvd4, h16_pkg.1, h16_pkg.2.1, hn27, hcard_48_of, hsum⟩ hquad_pkg
  · have hn12 : n % 12 = 7 ∨ n % 12 = 11 := by omega
    have hres60_8 : ∀ p ∈ n.primeFactors, 7 ≤ p ∧
        (p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
          p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp4 : p % 4 = 3 := hall3 p hp
      have hp3 : p % 3 ≠ 0 := fun h0 => h3n ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
      have hp5 : p % 5 ≠ 0 := fun h0 => hn5 ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
      exact mod60_eight_of_mod4_3 hp_pr.two_le hp4 hp3 hp5
    have hres60_8_only : ∀ p ∈ n.primeFactors,
        p % 60 = 7 ∨ p % 60 = 11 ∨ p % 60 = 19 ∨ p % 60 = 23 ∨
          p % 60 = 31 ∨ p % 60 = 43 ∨ p % 60 = 47 ∨ p % 60 = 59 :=
      fun p hp => (hres60_8 p hp).2
    have hcard_11 : 10 ^ 11 ≤ n.primeFactors.card :=
      ((h2 n hn_pos).2.2 hres60_8_only).1 hsum_gt4
    have hcard_24_of8 : 8 ≤ k → 10 ^ 24 ≤ n.primeFactors.card := fun hk8 =>
      ((h2 n hn_pos).2.2 hres60_8_only).2 (hsum_gt8_of hk8)
    have hp7_forces_n7 : ∀ p ∈ n.primeFactors, p % 12 = 7 → n % 12 = 7 := by
      intro p hp hp12
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have h3_pred : 3 ∣ p - 1 := by omega
      have hpred_dvd : p - 1 ∣ 2 * p * (p - 1) := ⟨2 * p, by ring⟩
      have h3_np : 3 ∣ n / p - 1 := h3_pred.trans (hpred_dvd.trans (hdouble p hp))
      have hnp_pos : 1 ≤ n / p :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) (Nat.prime_of_mem_primeFactors hp).pos
      have hnp3 : (n / p) % 3 = 1 := by
        obtain ⟨c, hc⟩ := h3_np
        omega
      have hmul : n / p * p = n := Nat.div_mul_cancel hp_dvd
      have hn3_eq1 : n % 3 = 1 := by
        rw [← hmul, Nat.mul_mod, hnp3]
        omega
      omega
    have hn7_imp : n % 12 = 7 → ∃ p ∈ n.primeFactors, p % 12 = 7 := by
      intro hn12_7
      by_contra hno7
      push Not at hno7
      have hall_mod3_2 : ∀ p ∈ n.primeFactors, p % 3 = 2 := by
        intro p hp
        have hp4 : p % 4 = 3 := hall3 p hp
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hp3 : p % 3 ≠ 0 := fun h0 => h3n ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
        have hne7 : p % 12 ≠ 7 := hno7 p hp
        omega
      have hprod_n : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
      have hprod3 := prod_mod_three_of_two n.primeFactors hall_mod3_2
      rw [hprod_n, if_neg (by omega : ¬ (n.primeFactors.card % 2 = 0))] at hprod3
      omega
    have hn11_res4 : n % 12 = 11 →
        ∀ p ∈ n.primeFactors, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59 := by
      intro hn12_11 p hp
      have hp4 : p % 4 = 3 := hall3 p hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp3 : p % 3 ≠ 0 := fun h0 => h3n ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
      have hp5 : p % 5 ≠ 0 := fun h0 => hn5 ((Nat.dvd_of_mod_eq_zero h0).trans hp_dvd)
      have hne7 : p % 12 ≠ 7 := fun hp7 => by
        have := hp7_forces_n7 p hp hp7
        omega
      have hp12 : p % 12 = 11 := by omega
      exact mod60_four_of_mod12_11 hp12 hp5
    have hn11_imp : n % 12 = 11 →
        (∀ p ∈ n.primeFactors, p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) ∧
        10 ^ 24 ≤ n.primeFactors.card := by
      intro hn12_11
      have hr4 := hn11_res4 hn12_11
      exact ⟨hr4, (h2 n hn_pos).2.1 hr4 hsum_gt4⟩
    have hsum48 : (∑ p ∈ n.primeFactors, p) % 48 = (n + k) % 48 := h16_pkg.2.2 h3n
    have hn11_card48 : n % 12 = 11 → (n.primeFactors.card + k) % 48 = 1 := by
      intro hn12_11
      have hr4 := hn11_res4 hn12_11
      have hall_mod3_2 : ∀ p ∈ n.primeFactors, p % 3 = 2 := by
        intro p hp
        rcases hr4 p hp with h | h | h | h <;> omega
      have hsum3 := sum_mod_three_of_two n.primeFactors hall_mod3_2
      exact card_add_k_mod48_of_mod11 hn12_11 hsum48 hsum3 h16_pkg.1
    exact h4 n hn hodd hnp hsqf h3n hn5 hn12 hcard_11 hres60_8 hn7_imp hn11_imp
      hdouble hnorm hno_plus
      ⟨k, hk_ge4, hk_dvd4, h16_pkg.1, hsum48, hn11_card48, hcard_24_of8, hsum⟩ hquad_pkg

end OMA.R_mse_2615963_R2_H1_R1_H3_R1
