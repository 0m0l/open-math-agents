import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1
-- Credit: @eitan654

namespace OMA.P_Erdos891_H2

open Finset Filter
open scoped ArithmeticFunction.omega

private lemma three_le_omega_of_three_primes {m p₁ p₂ p₃ : ℕ} (hm : m ≠ 0)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hd₁ : p₁ ∣ m) (hd₂ : p₂ ∣ m) (hd₃ : p₃ ∣ m) :
    3 ≤ ω m := by
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  have hsub : ({p₁, p₂, p₃} : Finset ℕ) ⊆ m.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp₁, hd₁, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp₂, hd₂, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp₃, hd₃, hm⟩
  have hcard : ({p₁, p₂, p₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.primeFactors, List.card_toFinset] at hle
  exact hle

private lemma nine_pow_five_pow_add_one (n : ℕ) :
    ∃ c : ℕ, ¬ 5 ∣ c ∧ 9 ^ (5 ^ n) + 1 = 5 ^ (n + 1) * c := by
  induction n with
  | zero =>
    exact ⟨2, by decide, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc5, hc⟩ := ih
    have hpow : 9 ^ (5 ^ (n + 1)) = (9 ^ (5 ^ n)) ^ 5 := by
      rw [pow_succ, pow_mul]
    have hx : (9 : ℤ) ^ (5 ^ n) = (5 : ℤ) ^ (n + 1) * (c : ℤ) - 1 := by
      have hcZ : (9 : ℤ) ^ (5 ^ n) + 1 = (5 : ℤ) ^ (n + 1) * (c : ℤ) := by
        exact_mod_cast hc
      linarith
    let C : ℤ :=
      (c : ℤ) * (1 - 2 * (5 : ℤ) ^ (n + 1) * (c : ℤ) +
        2 * (5 : ℤ) ^ (2 * n + 2) * (c : ℤ) ^ 2 -
        (5 : ℤ) ^ (3 * n + 3) * (c : ℤ) ^ 3 +
        (5 : ℤ) ^ (4 * n + 3) * (c : ℤ) ^ 4)
    have hZ : ((9 ^ (5 ^ (n + 1)) + 1 : ℕ) : ℤ) = (5 : ℤ) ^ (n + 2) * C := by
      rw [hpow]
      push_cast
      rw [hx]
      dsimp only [C]
      ring
    have hCpos : 0 ≤ C := by
      have hpos : (0 : ℤ) < (5 : ℤ) ^ (n + 2) := by positivity
      have hmul : (0 : ℤ) ≤ (5 : ℤ) ^ (n + 2) * C := by
        rw [← hZ]
        positivity
      exact nonneg_of_mul_nonneg_right hmul hpos
    refine ⟨C.toNat, ?_, ?_⟩
    · intro hdvd
      have hdvdZ : (5 : ℤ) ∣ C := by
        have h1 : ((C.toNat : ℕ) : ℤ) = C := Int.toNat_of_nonneg hCpos
        rw [← h1]
        exact_mod_cast hdvd
      have h5pow : ∀ m : ℕ, 1 ≤ m → (5 : ℤ) ∣ (5 : ℤ) ^ m := fun m hm =>
        dvd_pow_self (5 : ℤ) (by omega)
      have hdiff : C - (c : ℤ) =
          (c : ℤ) * (-2 * (5 : ℤ) ^ (n + 1) * (c : ℤ) +
            2 * (5 : ℤ) ^ (2 * n + 2) * (c : ℤ) ^ 2 -
            (5 : ℤ) ^ (3 * n + 3) * (c : ℤ) ^ 3 +
            (5 : ℤ) ^ (4 * n + 3) * (c : ℤ) ^ 4) := by
        dsimp only [C]
        ring
      have hdvdDiff : (5 : ℤ) ∣ C - (c : ℤ) := by
        rw [hdiff]
        apply dvd_mul_of_dvd_right
        apply dvd_add
        · apply dvd_sub
          · apply dvd_add
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h5pow (n + 1) (by omega)) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h5pow (2 * n + 2) (by omega)) _) _
          · exact dvd_mul_of_dvd_left (h5pow (3 * n + 3) (by omega)) _
        · exact dvd_mul_of_dvd_left (h5pow (4 * n + 3) (by omega)) _
      have hcZ : (5 : ℤ) ∣ (c : ℤ) := by
        have := dvd_sub hdvdZ hdvdDiff
        simpa using this
      exact hc5 (by exact_mod_cast hcZ)
    · have h1 : ((C.toNat : ℕ) : ℤ) = C := Int.toNat_of_nonneg hCpos
      have hZ' : ((9 ^ (5 ^ (n + 1)) + 1 : ℕ) : ℤ) = ((5 ^ (n + 2) * C.toNat : ℕ) : ℤ) := by
        push_cast
        rw [h1]
        exact hZ
      exact_mod_cast hZ'

private lemma odd_pow_sub_one_add_one (y : ℤ) (m : ℕ) :
    ∃ q : ℤ, (y - 1) ^ (2 * m + 1) + 1 = (2 * m + 1 : ℤ) * y + y ^ 2 * q := by
  induction m with
  | zero =>
    exact ⟨0, by ring⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(2 * m + 1 : ℤ) * (y - 2) + (y - 1) ^ 2 * q - 1, ?_⟩
    have hstep : (y - 1) ^ (2 * (m + 1) + 1) + 1 =
        (y - 1) ^ 2 * ((y - 1) ^ (2 * m + 1) + 1) - (y - 1) ^ 2 + 1 := by
      have : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
      rw [this, pow_add]
      ring
    rw [hstep, hq]
    push_cast
    ring

private lemma not_five_pow_dvd_nine_pow_add_one {n d : ℕ} (hd : Odd d) (hd5 : ¬ 5 ∣ d) :
    ¬ 5 ^ (n + 2) ∣ 9 ^ (5 ^ n * d) + 1 := by
  intro hdvd
  obtain ⟨c, hc5, hc⟩ := nine_pow_five_pow_add_one n
  obtain ⟨m, rfl⟩ := hd
  let y : ℤ := (5 : ℤ) ^ (n + 1) * (c : ℤ)
  have ha : (9 : ℤ) ^ (5 ^ n) = y - 1 := by
    have hcZ : (9 : ℤ) ^ (5 ^ n) + 1 = y := by
      dsimp only [y]
      exact_mod_cast hc
    linarith
  obtain ⟨q, hq⟩ := odd_pow_sub_one_add_one y m
  have hval : ((9 ^ (5 ^ n * (2 * m + 1)) + 1 : ℕ) : ℤ) =
      (2 * m + 1 : ℤ) * y + y ^ 2 * q := by
    rw [pow_mul]
    push_cast
    rw [ha]
    exact hq
  have hdvdZ : (5 : ℤ) ^ (n + 2) ∣ ((9 ^ (5 ^ n * (2 * m + 1)) + 1 : ℕ) : ℤ) := by
    exact_mod_cast hdvd
  rw [hval] at hdvdZ
  have hy2 : (5 : ℤ) ^ (n + 2) ∣ y ^ 2 * q := by
    have hle : n + 2 ≤ 2 * (n + 1) := by omega
    have hpow : (5 : ℤ) ^ (n + 2) ∣ (5 : ℤ) ^ (2 * (n + 1)) := pow_dvd_pow (5 : ℤ) hle
    have hy2eq : y ^ 2 = (5 : ℤ) ^ (2 * (n + 1)) * (c : ℤ) ^ 2 := by
      dsimp only [y]
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2]
    rw [hy2eq, mul_assoc]
    exact dvd_mul_of_dvd_left hpow _
  have hdvdLin : (5 : ℤ) ^ (n + 2) ∣ (2 * m + 1 : ℤ) * y :=
    (dvd_add_left hy2).mp hdvdZ
  have hlinEq : (2 * m + 1 : ℤ) * y = (5 : ℤ) ^ (n + 1) * ((2 * m + 1 : ℤ) * (c : ℤ)) := by
    dsimp only [y]
    ring
  rw [hlinEq, pow_succ] at hdvdLin
  have h5dc : (5 : ℤ) ∣ (2 * m + 1 : ℤ) * (c : ℤ) :=
    (mul_dvd_mul_iff_left (by positivity : (5 : ℤ) ^ (n + 1) ≠ 0)).mp hdvdLin
  have h5dcNat : 5 ∣ (2 * m + 1) * c := by
    exact_mod_cast h5dc
  rcases Nat.prime_five.dvd_mul.mp h5dcNat with h | h
  · exact hd5 h
  · exact hc5 h

private lemma ten_mul_lt_nine_pow_add_one {k : ℕ} (hk : 2 ≤ k) : 10 * k < 9 ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

lemma omega_even_k {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    3 ≤ ω (2 * 3 ^ (2 * k) + 3) := by
  set m := 2 * 3 ^ (2 * k) + 3
  set q := 2 * 3 ^ (2 * k - 1) + 1
  have hm_eq : m = 3 * q := by
    have hpow : 3 ^ (2 * k) = 3 * 3 ^ (2 * k - 1) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    dsimp only [m, q]
    rw [hpow]
    ring
  have hm0 : m ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by positivity
  have h3m : 3 ∣ m := ⟨q, hm_eq⟩
  have h3q : ¬ 3 ∣ q := by
    have h3pow : 3 ∣ 3 ^ (2 * k - 1) := dvd_pow_self 3 (by omega)
    intro h
    have h1 : 3 ∣ 1 := by
      have h2 : 3 ∣ 2 * 3 ^ (2 * k - 1) := dvd_mul_of_dvd_right h3pow 2
      exact (Nat.dvd_add_right h2).mp h
    omega
  have h5m : 5 ∣ m := by
    obtain ⟨j, rfl⟩ := heven
    have hpow : 3 ^ (2 * (j + j)) % 5 = 1 := by
      have : 3 ^ (2 * (j + j)) = 81 ^ j := by
        rw [show 2 * (j + j) = 4 * j by omega, pow_mul]
        norm_num
      rw [this, Nat.pow_mod]
      norm_num
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [m]
    omega
  have h5q : 5 ∣ q := by
    rw [hm_eq] at h5m
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 3) h5m)
  let u := ordCompl[5] q
  have hu_dvd_q : u ∣ q := Nat.ordCompl_dvd q 5
  have hu_dvd_m : u ∣ m := dvd_trans hu_dvd_q ⟨3, by rw [hm_eq, mul_comm]⟩
  have hu0 : u ≠ 0 := fun h => hq0 (by
    have := Nat.ordProj_mul_ordCompl_eq_self q 5
    rw [show ordCompl[5] q = 0 from h, mul_zero] at this
    exact this.symm)
  have h5u : ¬ 5 ∣ u := Nat.not_dvd_ordCompl Nat.prime_five hq0
  have h3u : ¬ 3 ∣ u := fun h => h3q (dvd_trans h hu_dvd_q)
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hqpow : q = 5 ^ (q.factorization 5) := by
      have := Nat.ordProj_mul_ordCompl_eq_self q 5
      rw [show ordCompl[5] q = 1 from hu1, mul_one] at this
      exact this.symm
    have hmod1 : q % 4 = 1 := by
      rw [hqpow, Nat.pow_mod]
      norm_num
    have hmod3 : q % 4 = 3 := by
      have hpow : 3 ^ (2 * k - 1) % 4 = 3 := by
        have hsplit : 3 ^ (2 * k - 1) = 9 ^ (k - 1) * 3 := by
          have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
          rw [this, pow_succ, pow_mul]
          norm_num
        rw [hsplit, Nat.mul_mod, Nat.pow_mod]
        norm_num
      dsimp only [q]
      omega
    omega
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu_ne1
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hpm : p ∣ m := dvd_trans hpu hu_dvd_m
  have hp3 : p ≠ 3 := fun h => h3u (h ▸ hpu)
  have hp5 : p ≠ 5 := fun h => h5u (h ▸ hpu)
  exact three_le_omega_of_three_primes hm0 Nat.prime_three Nat.prime_five hp
    (by decide) hp3.symm hp5.symm h3m h5m hpm

lemma omega_odd_k {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    3 ≤ ω (2 * 3 ^ (2 * k) + 2) := by
  set m := 2 * 3 ^ (2 * k) + 2
  set s := 9 ^ k + 1
  have hm_eq : m = 2 * s := by
    dsimp only [m, s]
    have : 3 ^ (2 * k) = 9 ^ k := by rw [pow_mul]; norm_num
    rw [this]
    ring
  have hm0 : m ≠ 0 := by positivity
  have hs0 : s ≠ 0 := by positivity
  have h2m : 2 ∣ m := ⟨s, hm_eq⟩
  have h5s : 5 ∣ s := by
    obtain ⟨j, hj⟩ := hodd
    have hpow : 9 ^ (2 * j + 1) % 5 = 4 := by
      have : 9 ^ (2 * j + 1) = 81 ^ j * 9 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [this, Nat.mul_mod, Nat.pow_mod]
      norm_num
    apply Nat.dvd_of_mod_eq_zero
    have hs_eq : s = 9 ^ (2 * j + 1) + 1 := by rw [← hj]
    rw [hs_eq]
    omega
  have h5m : 5 ∣ m := dvd_trans h5s ⟨2, by rw [hm_eq, mul_comm]⟩
  have h4s : ¬ 4 ∣ s := by
    have hpow : 9 ^ k % 4 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    intro h
    have : s % 4 = 0 := Nat.mod_eq_zero_of_dvd h
    dsimp only [s] at this
    omega
  have ha_le : s.factorization 2 ≤ 1 := by
    by_contra! hgt
    have h2sq : 2 ^ 2 ∣ s :=
      dvd_trans (pow_dvd_pow 2 hgt) (Nat.ordProj_dvd s 2)
    exact h4s h2sq
  let n := k.factorization 5
  let d := ordCompl[5] k
  have hk_fact : 5 ^ n * d = k := Nat.ordProj_mul_ordCompl_eq_self k 5
  have hd5 : ¬ 5 ∣ d := Nat.not_dvd_ordCompl Nat.prime_five (by omega)
  have hd_odd : Odd d := by
    have hdk : d ∣ k := Nat.ordCompl_dvd k 5
    exact hodd.of_dvd_nat hdk
  have h5_not : ¬ 5 ^ (n + 2) ∣ s := by
    dsimp only [s]
    rw [← hk_fact]
    exact not_five_pow_dvd_nine_pow_add_one hd_odd hd5
  have hr_le : s.factorization 5 ≤ n + 1 := by
    by_contra! hgt
    have h5pow : 5 ^ (n + 2) ∣ s :=
      dvd_trans (pow_dvd_pow 5 hgt) (Nat.ordProj_dvd s 5)
    exact h5_not h5pow
  let s2 := ordCompl[2] s
  have hs2_eq : 2 ^ (s.factorization 2) * s2 = s := Nat.ordProj_mul_ordCompl_eq_self s 2
  have hs2_ne0 : s2 ≠ 0 := fun h => hs0 (by rw [h, mul_zero] at hs2_eq; exact hs2_eq.symm)
  let u := ordCompl[5] s2
  have hu_eq : 5 ^ (s2.factorization 5) * u = s2 := Nat.ordProj_mul_ordCompl_eq_self s2 5
  have hu_dvd_s2 : u ∣ s2 := Nat.ordCompl_dvd s2 5
  have hs2_dvd_s : s2 ∣ s := Nat.ordCompl_dvd s 2
  have hu_dvd_s : u ∣ s := dvd_trans hu_dvd_s2 hs2_dvd_s
  have hu_dvd_m : u ∣ m := dvd_trans hu_dvd_s ⟨2, by rw [hm_eq, mul_comm]⟩
  have h2u : ¬ 2 ∣ u := fun h => Nat.not_dvd_ordCompl Nat.prime_two hs0 (dvd_trans h hu_dvd_s2)
  have h5u : ¬ 5 ∣ u := Nat.not_dvd_ordCompl Nat.prime_five hs2_ne0
  have hs2_fac5 : s2.factorization 5 ≤ s.factorization 5 :=
    (Nat.factorization_le_iff_dvd hs2_ne0 hs0).mpr hs2_dvd_s 5
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hseq : s = 2 ^ (s.factorization 2) * 5 ^ (s2.factorization 5) := by
      calc s = 2 ^ (s.factorization 2) * s2 := hs2_eq.symm
        _ = 2 ^ (s.factorization 2) * (5 ^ (s2.factorization 5) * u) := by rw [hu_eq]
        _ = 2 ^ (s.factorization 2) * 5 ^ (s2.factorization 5) := by rw [hu1, mul_one]
    have h2le : 2 ^ (s.factorization 2) ≤ 2 := by
      calc 2 ^ (s.factorization 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) ha_le
        _ = 2 := by norm_num
    have h5le : 5 ^ (s2.factorization 5) ≤ 5 ^ (n + 1) :=
      Nat.pow_le_pow_right (by decide) (le_trans hs2_fac5 hr_le)
    have h5nk : 5 ^ n ≤ k := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k 5)
    have hbound : s ≤ 10 * k := by
      calc s = 2 ^ (s.factorization 2) * 5 ^ (s2.factorization 5) := hseq
        _ ≤ 2 * 5 ^ (n + 1) := Nat.mul_le_mul h2le h5le
        _ = 10 * 5 ^ n := by rw [pow_succ]; ring
        _ ≤ 10 * k := Nat.mul_le_mul_left 10 h5nk
    have hlt := ten_mul_lt_nine_pow_add_one hk
    omega
  let p := u.minFac
  have hp : p.Prime := Nat.minFac_prime hu_ne1
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hpm : p ∣ m := dvd_trans hpu hu_dvd_m
  have hp2 : p ≠ 2 := fun h => h2u (h ▸ hpu)
  have hp5 : p ≠ 5 := fun h => h5u (h ▸ hpu)
  exact three_le_omega_of_three_primes hm0 Nat.prime_two Nat.prime_five hp
    (by decide) hp2.symm hp5.symm h2m h5m hpm

end OMA.P_Erdos891_H2

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1.H2
  rw [Filter.eventually_atTop]
  refine ⟨162, fun M hM b hb hMeq hbeven i hi => ?_⟩
  obtain ⟨k, rfl⟩ := hbeven
  have h2k : k + k = 2 * k := by omega
  rw [h2k] at hMeq
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have : k ≤ 1 := by omega
    have : 2 * 3 ^ (2 * k) ≤ 2 * 3 ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rcases Nat.even_or_odd k with hkeven | hkodd
  · refine ⟨M + 3, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · rw [hMeq]
      exact OMA.P_Erdos891_H2.omega_even_k hk2 hkeven
  · refine ⟨M + 2, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · rw [hMeq]
      exact OMA.P_Erdos891_H2.omega_odd_k hk2 hkodd
