import OMAReductions.R_mse_2615963_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2615963_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → Squarefree n →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) →
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
      (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1

def H2 : Prop := ∀ n : ℕ, 0 < n →
    ((∀ p ∈ n.primeFactors, p = 7 ∨ 13 ≤ p) →
      n < ∑ p ∈ n.primeFactors, n / p → 107 ≤ n.primeFactors.card) ∧
    ((∀ p ∈ n.primeFactors, 5 ≤ p) →
      2 * n < ∑ p ∈ n.primeFactors, n / p → 2318 ≤ n.primeFactors.card) ∧
    ((∀ p ∈ n.primeFactors, p % 4 = 3) →
      4 * n < ∑ p ∈ n.primeFactors, n / p → 28856 ≤ n.primeFactors.card)

def H3 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → Squarefree n →
    n % 4 = 3 → ¬ (5 ∣ n) →
    n.primeFactors.card % 4 = 1 →
    28856 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 4 = 3) →
    (3 ∣ n → ∀ p ∈ n.primeFactors, p = 3 ∨ p % 12 = 11) →
    (∀ p ∈ n.primeFactors, 2 * p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∀ p ∈ n.primeFactors, ¬ ((p + 1) ∣ (n - 1))) →
    (∃ k : ℕ, 4 ≤ k ∧ 4 ∣ k ∧ ∑ p ∈ n.primeFactors, n / p = k * n + 1) →
    False

def H4 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime → Squarefree n →
    n % 4 = 1 → ¬ (3 ∣ n) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, 5 ≤ p) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∀ p ∈ n.primeFactors, ¬ ((p + 1) ∣ (n - 1))) →
    ((12 ∣ (n - 1) ∧ ¬ (5 ∣ n) ∧ ¬ (11 ∣ n) ∧
      (∃ p ∈ n.primeFactors, p % 4 = 1) ∧
      n.primeFactors.card % 4 = 2 ∧ 110 ≤ n.primeFactors.card ∧
      (∀ p ∈ n.primeFactors, p = 7 ∨ 13 ≤ p) ∧
      ∑ p ∈ n.primeFactors, n / p = n + 1) ∨
     (2318 ≤ n.primeFactors.card ∧
      ∃ k : ℕ, 2 ≤ k ∧ n.primeFactors.card % 4 = (k + 1) % 4 ∧
        ∑ p ∈ n.primeFactors, n / p = k * n + 1)) →
    False

lemma nat_cofactor_dvd {n : ℕ} (hn : 1 < n)
    (hallZ : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) * ((p : ℤ) - 1) ∣ ((n / p : ℕ) : ℤ) - 1) :
    ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hz := hallZ p hp_prime hp_dvd
  have hlhs : ((p * (p - 1) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  have hrhs : ((n / p - 1 : ℕ) : ℤ) = ((n / p : ℕ) : ℤ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [← hlhs, ← hrhs] at hz
  exact Int.ofNat_dvd.mp hz

lemma korselt_and_giuga {n : ℕ} (hn : 1 < n)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) :
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) ∧
      (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) := by
  refine ⟨fun p hp => ?_, fun p hp => dvd_trans (dvd_mul_right p (p - 1)) (hdvd p hp)⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
  have hpred : (p - 1) ∣ (n / p - 1) := dvd_trans (dvd_mul_left (p - 1) p) (hdvd p hp)
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
  have hident : n - 1 = p * (n / p - 1) + (p - 1) := by
    zify [hp1, hq1, show 1 ≤ n by omega]
    have hmulZ : (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hmul
    linarith
  rw [hident]
  exact dvd_add (dvd_mul_of_dvd_right hpred p) (dvd_refl (p - 1))

lemma squarefree_of_giuga {n : ℕ} (hn : 1 < n)
    (hgiuga : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  have hd1 : p ∣ (n / p - 1) := hgiuga p hmem
  rcases hpp with ⟨m, hm⟩
  have hd2 : p ∣ n / p := ⟨m, by rw [hm, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hadd : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hq1
  exact hp.not_dvd_one ((Nat.dvd_add_right hd1).mp (hadd.symm ▸ hd2))

lemma dvd_of_squarefree_primeFactors {n m : ℕ} (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ m) → ∏ p ∈ s, p ∣ m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_p : a.Prime := (hs a (Finset.mem_insert_self a s)).1
      have ha_d : a ∣ m := (hs a (Finset.mem_insert_self a s)).2
      have hs_d : ∏ p ∈ s, p ∣ m := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun hEq => ha (hEq ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d
  exact haux n.primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩

lemma two_le_card_of_composite_sqf {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hsq : Squarefree n) : 2 ≤ n.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  by_contra hlt
  have hle : n.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    omega
  · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
    have hmem : p ∈ n.primeFactors := by rw [hp]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [hp, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ hp_prime)

lemma normal_set_of_cofactor_dvd {n : ℕ} (hn : 1 < n)
    (hdvd : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) :
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1)) := by
  intro p hp q hq hd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hpq_ne : p ≠ q := by
    intro heq
    subst heq
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
  rcases hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd with ⟨m, hm⟩
  have hp_div : p ∣ n / q := ⟨m, by rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]⟩
  have hp_sub : p ∣ (n / q - 1) :=
    dvd_trans hd (dvd_trans (dvd_mul_left (q - 1) q) (hdvd q hq))
  have hq1 : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_prime.pos
  have hadd : n / q - 1 + 1 = n / q := Nat.sub_add_cancel hq1
  exact hp_prime.not_dvd_one ((Nat.dvd_add_right hp_sub).mp (hadd.symm ▸ hp_div))

lemma giuga_sum_eq {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hgiuga : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∑ p ∈ n.primeFactors, n / p = k * n + 1 := by
  have hcard := two_le_card_of_composite_sqf hn hnp hsq
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS_ge2 : 2 ≤ S := by
    have h1 : ∀ p ∈ n.primeFactors, 1 ≤ n / p := fun p hp =>
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    have hsum_ge : n.primeFactors.card ≤ S := by simpa using Finset.sum_le_sum h1
    omega
  have hn_dvd : n ∣ S - 1 := by
    refine dvd_of_squarefree_primeFactors hsq fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (Finset.add_sum_erase _ _ hp).symm
    have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
    have hsub_eq : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by omega
    rw [hsub_eq]
    refine dvd_add (hgiuga p hp) (Finset.dvd_sum fun q hq => ?_)
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hq_ne)
    rcases hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd with ⟨m, hm⟩
    exact ⟨m, by rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]⟩
  rcases hn_dvd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  refine ⟨k, hk1, ?_⟩
  have hnat : S = n * k + 1 := by omega
  rw [hnat, mul_comm]

lemma prod_mod_four_of_odd (s : Finset ℕ) (hodd : ∀ p ∈ s, Odd p) :
    (∏ p ∈ s, p) % 4 = if (s.filter (fun p => p % 4 = 3)).card % 2 = 0 then 1 else 3 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha_odd := hodd a (Finset.mem_cons_self a s)
    have hs_odd : ∀ p ∈ s, Odd p := fun p hp => hodd p (Finset.mem_cons_of_mem hp)
    have hih := ih hs_odd
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
    rw [Finset.prod_cons, Nat.mul_mod, hih, Finset.filter_cons]
    by_cases ha3 : a % 4 = 3
    · rw [if_pos ha3, Finset.card_cons, ha3]
      split_ifs <;> omega
    · rw [if_neg ha3]
      have ha1 : a % 4 = 1 := by omega
      rw [ha1]
      split_ifs <;> omega

lemma prod_mod_three_of_two (s : Finset ℕ) (h2 : ∀ p ∈ s, p % 3 = 2) :
    (∏ p ∈ s, p) % 3 = if s.card % 2 = 0 then 1 else 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha2 := h2 a (Finset.mem_cons_self a s)
    have hih := ih fun p hp => h2 p (Finset.mem_cons_of_mem hp)
    rw [Finset.prod_cons, Nat.mul_mod, hih, Finset.card_cons, ha2]
    split_ifs <;> omega

lemma mod3_two_of_not_dvd {p : ℕ} (hp2 : 2 ≤ p) (h0 : ¬ (3 ∣ p)) (h1 : ¬ (3 ∣ (p - 1))) :
    p % 3 = 2 := by
  omega

lemma mod12_eleven_of_mod3_mod4 {p : ℕ} (h3 : p % 3 = 2) (h4 : p % 4 = 3) :
    p % 12 = 11 := by
  omega

lemma sum_mod_four_const_one (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p % 4 = 1) :
    (∑ p ∈ s, f p) % 4 = s.card % 4 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    have ha1 := hf a (Finset.mem_cons_self a s)
    have hih := ih fun p hp => hf p (Finset.mem_cons_of_mem hp)
    omega

lemma sum_mod_four_split (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ s, (p % 4 = 1 → f p % 4 = 1) ∧ (p % 4 = 3 → f p % 4 = 3))
    (hodd : ∀ p ∈ s, Odd p) :
    (∑ p ∈ s, f p) % 4 =
      ((s.filter (fun p => p % 4 = 1)).card + 3 * (s.filter (fun p => p % 4 = 3)).card) % 4 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp (hodd a (Finset.mem_cons_self a s))
    have hs_odd : ∀ p ∈ s, Odd p := fun p hp => hodd p (Finset.mem_cons_of_mem hp)
    have hih := ih (fun p hp => hf p (Finset.mem_cons_of_mem hp)) hs_odd
    have hfa := hf a (Finset.mem_cons_self a s)
    rw [Finset.sum_cons, Finset.filter_cons, Finset.filter_cons]
    by_cases ha1 : a % 4 = 1
    · have ha3 : ¬ (a % 4 = 3) := by omega
      rw [if_pos ha1, if_neg ha3, Finset.card_cons]
      have := hfa.1 ha1
      omega
    · have ha3 : a % 4 = 3 := by omega
      rw [if_neg ha1, if_pos ha3, Finset.card_cons]
      have := hfa.2 ha3
      omega

lemma card_eq_r1_add_r3 (s : Finset ℕ) (hodd : ∀ p ∈ s, Odd p) :
    s.card = (s.filter (fun p => p % 4 = 1)).card + (s.filter (fun p => p % 4 = 3)).card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp (hodd a (Finset.mem_cons_self a s))
    have hih := ih fun p hp => hodd p (Finset.mem_cons_of_mem hp)
    rw [Finset.card_cons, Finset.filter_cons, Finset.filter_cons]
    by_cases ha1 : a % 4 = 1
    · have ha3 : ¬ (a % 4 = 3) := by omega
      rw [if_pos ha1, if_neg ha3, Finset.card_cons]
      omega
    · have ha3 : a % 4 = 3 := by omega
      rw [if_neg ha1, if_pos ha3, Finset.card_cons]
      omega

lemma double_period_cofactor {n p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hq4 : (n / p) % 4 = 1) (hq1 : 1 ≤ n / p)
    (hdvd : p * (p - 1) ∣ (n / p - 1)) :
    2 * p * (p - 1) ∣ (n / p - 1) := by
  set u : ℕ := (p - 1) / 2
  have hu_odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hc4 : Nat.Coprime (2 ^ 2) u := hu_odd.coprime_two_right.symm.pow_left 2
  have h4_sub : 4 ∣ (n / p - 1) := by omega
  have hpred : (p - 1) ∣ (n / p - 1) := dvd_trans (dvd_mul_left (p - 1) p) hdvd
  have hu_dvd : u ∣ (n / p - 1) := dvd_trans ⟨2, by dsimp [u]; omega⟩ hpred
  have h2pred : 2 * (p - 1) ∣ (n / p - 1) := by
    have hd := hc4.mul_dvd_of_dvd_of_dvd (by simpa using h4_sub) hu_dvd
    have heq : 2 ^ 2 * u = 2 * (p - 1) := by dsimp [u]; omega
    rwa [heq] at hd
  have hp_sub : p ∣ (n / p - 1) := dvd_trans (dvd_mul_right p (p - 1)) hdvd
  have hcop_p : Nat.Coprime p (2 * (p - 1)) := by
    refine hp.coprime_iff_not_dvd.mpr fun h => ?_
    rcases hp.dvd_mul.mp h with h2 | hp1
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by omega : 0 < p - 1) hp1
      omega
  have hcomb := hcop_p.mul_dvd_of_dvd_of_dvd hp_sub h2pred
  have hring : p * (2 * (p - 1)) = 2 * p * (p - 1) := by ring
  rwa [hring] at hcomb

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_2615963_R2.H1 := by
  intro h1 h2 h3 h4 n hn hodd hnp hallZ
  by_contra hnowit
  have hdvd := nat_cofactor_dvd hn hallZ
  obtain ⟨hkorselt, hgiuga⟩ := korselt_and_giuga hn hdvd
  have hno_plus : ∀ p ∈ n.primeFactors, ¬ ((p + 1) ∣ (n - 1)) := by
    intro p hp hplus
    exact hnowit ⟨p, Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp, hkorselt p hp, hplus⟩
  have hsqf : Squarefree n := squarefree_of_giuga hn hgiuga
  have hnorm := normal_set_of_cofactor_dvd hn hdvd
  obtain ⟨k, hk1, hsum⟩ := giuga_sum_eq hn hnp hsqf hgiuga
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hodd_pf : ∀ p ∈ n.primeFactors, Odd p := by
    intro p hp
    have hmul : n / p * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    have : (n / p * p) % 2 = 1 := hmul.symm ▸ hn2
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1'
    · rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod] at this
      omega
    · exact Nat.odd_iff.mpr h1'
  have hqr := h1 n hn hodd hsqf hgiuga
  have hprod_n : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
  have hn_mod4 : n % 4 =
      if (n.primeFactors.filter (fun p => p % 4 = 3)).card % 2 = 0 then 1 else 3 := by
    conv_lhs => rw [← hprod_n]
    exact prod_mod_four_of_odd n.primeFactors hodd_pf
  rcases (by omega : n % 4 = 3 ∨ n % 4 = 1) with hn4 | hn4
  · have hn4_not : ¬ (4 ∣ (n - 1)) := by omega
    have hall3 : ∀ p ∈ n.primeFactors, p % 4 = 3 := by
      intro p hp
      have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hodd_pf p hp)
      by_contra hne3
      have hp1 : p % 4 = 1 := by omega
      have h4p : 4 ∣ (p - 1) := by omega
      exact hn4_not (dvd_trans h4p (hkorselt p hp))
    have hn5 : ¬ (5 ∣ n) := by
      intro h5
      have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, by omega⟩
      have := hall3 5 h5mem
      omega
    have hfilt_eq : n.primeFactors.filter (fun p => p % 4 = 3) = n.primeFactors :=
      Finset.filter_true_of_mem hall3
    rw [hfilt_eq] at hqr hn_mod4
    have hcard_odd : n.primeFactors.card % 2 ≠ 0 := by
      intro hev
      rw [if_pos hev] at hn_mod4
      omega
    have hcard_mod4 : n.primeFactors.card % 4 = 1 := by
      rcases hqr with h0 | h1'
      · omega
      · exact h1'
    have hq_mod4 : ∀ p ∈ n.primeFactors, (n / p) % 4 = 1 := by
      intro p hp
      have hmul : n / p * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
      have hprod4 : (n / p * p) % 4 = 3 := hmul.symm ▸ hn4
      rw [Nat.mul_mod, hall3 p hp] at hprod4
      omega
    have hsum4 := sum_mod_four_const_one n.primeFactors (fun p => n / p) hq_mod4
    rw [hsum, hcard_mod4] at hsum4
    have hk_mod4 : k % 4 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hn4] at hsum4
      omega
    have hk_dvd4 : 4 ∣ k := Nat.dvd_of_mod_eq_zero hk_mod4
    have hk_ge4 : 4 ≤ k := by omega
    have hsum_gt4 : 4 * n < ∑ p ∈ n.primeFactors, n / p := by
      rw [hsum]
      have hle : 4 * n ≤ k * n := Nat.mul_le_mul_right n hk_ge4
      omega
    have hcard_28856 : 28856 ≤ n.primeFactors.card :=
      (h2 n (by omega)).2.2 hall3 hsum_gt4
    have hmod12 : 3 ∣ n → ∀ p ∈ n.primeFactors, p = 3 ∨ p % 12 = 11 := by
      intro h3n p hp
      by_cases hp3 : p = 3
      · exact Or.inl hp3
      · right
        have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3n, by omega⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot3p : ¬ (3 ∣ p) := by
          intro hd
          rcases hp_prime.eq_one_or_self_of_dvd 3 hd with h1' | h2'
          · omega
          · exact hp3 h2'.symm
        have hnot3_sub : ¬ (3 ∣ (p - 1)) := hnorm 3 h3mem p hp
        exact mod12_eleven_of_mod3_mod4
          (mod3_two_of_not_dvd hp_prime.two_le hnot3p hnot3_sub) (hall3 p hp)
    have hdouble : ∀ p ∈ n.primeFactors, 2 * p * (p - 1) ∣ (n / p - 1) := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
      exact double_period_cofactor hp_prime (hall3 p hp) (hq_mod4 p hp) hq1 (hdvd p hp)
    exact h3 n hn hodd hnp hsqf hn4 hn5 hcard_mod4 hcard_28856 hall3 hmod12 hdouble
      hnorm hno_plus ⟨k, hk_ge4, hk_dvd4, hsum⟩
  · have h4_n1 : 4 ∣ (n - 1) := by omega
    have hn3 : ¬ (3 ∣ n) := by
      intro h3n
      have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3n, by omega⟩
      exact hno_plus 3 h3mem h4_n1
    have hge5 : ∀ p ∈ n.primeFactors, 5 ≤ p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hodd_pf p hp)
      have hp_ne3 : p ≠ 3 := fun h => hn3 (h ▸ hp_dvd)
      have := hp_prime.two_le
      omega
    have hr3_even : (n.primeFactors.filter (fun p => p % 4 = 3)).card % 2 = 0 := by
      by_contra hne
      rw [if_neg hne] at hn_mod4
      omega
    have hr3_dvd4 : 4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card := by
      rcases hqr with h0 | h1'
      · exact Nat.dvd_of_mod_eq_zero h0
      · omega
    have hr3_mod4 : (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd hr3_dvd4
    have hterms4 : ∀ p ∈ n.primeFactors,
        (p % 4 = 1 → (n / p) % 4 = 1) ∧ (p % 4 = 3 → (n / p) % 4 = 3) := by
      intro p hp
      have hmul : n / p * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
      have hprod4 : (n / p * p) % 4 = 1 := hmul.symm ▸ hn4
      rw [Nat.mul_mod] at hprod4
      constructor
      · intro hp1; rw [hp1] at hprod4; omega
      · intro hp3; rw [hp3] at hprod4; omega
    have hsum4 := sum_mod_four_split n.primeFactors (fun p => n / p) hterms4 hodd_pf
    have hcard_split := card_eq_r1_add_r3 n.primeFactors hodd_pf
    rw [hsum] at hsum4
    have hr1_mod4 : (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 := by
      rw [Nat.add_mod, Nat.mul_mod, hn4, mul_one, ← Nat.add_mod] at hsum4
      omega
    have hcard_mod4 : n.primeFactors.card % 4 = (k + 1) % 4 := by
      omega
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [one_mul] at hsum
      have hcard_mod4_2 : n.primeFactors.card % 4 = 2 := by omega
      have hr1_pos : 0 < (n.primeFactors.filter (fun p => p % 4 = 1)).card := by omega
      obtain ⟨p0, hp0_filt⟩ := Finset.card_pos.mp hr1_pos
      have hex1 : ∃ p ∈ n.primeFactors, p % 4 = 1 :=
        ⟨p0, (Finset.mem_filter.mp hp0_filt).1, (Finset.mem_filter.mp hp0_filt).2⟩
      have h3_n1 : 3 ∣ (n - 1) := by
        by_contra hn3_n1
        have hn_mod3 : n % 3 = 2 := by omega
        have hall_mod3 : ∀ p ∈ n.primeFactors, p % 3 = 2 := by
          intro p hp
          have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
          have hnot3p : ¬ (3 ∣ p) := fun hd => hn3 (dvd_trans hd hp_dvd)
          have hnot3_sub : ¬ (3 ∣ (p - 1)) := fun hd => hn3_n1 (dvd_trans hd (hkorselt p hp))
          have := hge5 p hp
          omega
        have hprod3 := prod_mod_three_of_two n.primeFactors hall_mod3
        rw [hprod_n, if_pos (by omega : n.primeFactors.card % 2 = 0)] at hprod3
        omega
      have h12_n1 : 12 ∣ (n - 1) := by omega
      have hn5 : ¬ (5 ∣ n) := by
        intro h5
        have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, by omega⟩
        exact hno_plus 5 h5mem (by omega : 6 ∣ (n - 1))
      have hn11 : ¬ (11 ∣ n) := by
        intro h11
        have h11mem : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, by omega⟩
        exact hno_plus 11 h11mem h12_n1
      have hp7_13 : ∀ p ∈ n.primeFactors, p = 7 ∨ 13 ≤ p := by
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hp5 := hge5 p hp
        have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hodd_pf p hp)
        have hne5 : p ≠ 5 := fun h => hn5 (h ▸ hp_dvd)
        have hne9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp_prime)
        have hne11 : p ≠ 11 := fun h => hn11 (h ▸ hp_dvd)
        omega
      have hcard_107 : 107 ≤ n.primeFactors.card :=
        (h2 n (by omega)).1 hp7_13 (by omega)
      have hcard_110 : 110 ≤ n.primeFactors.card := by omega
      exact h4 n hn hodd hnp hsqf hn4 hn3 hr3_dvd4 hge5 hdvd hnorm hno_plus
        (Or.inl ⟨h12_n1, hn5, hn11, hex1, hcard_mod4_2, hcard_110, hp7_13, hsum⟩)
    · have hk2 : 2 ≤ k := by omega
      have hsum_gt2 : 2 * n < ∑ p ∈ n.primeFactors, n / p := by
        rw [hsum]
        have hle : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk2
        omega
      have hcard_2318 : 2318 ≤ n.primeFactors.card :=
        (h2 n (by omega)).2.1 hge5 hsum_gt2
      exact h4 n hn hodd hnp hsqf hn4 hn3 hr3_dvd4 hge5 hdvd hnorm hno_plus
        (Or.inr ⟨hcard_2318, k, hk2, hcard_mod4, hsum⟩)

end OMA.R_mse_2615963_R2_H1_R1
