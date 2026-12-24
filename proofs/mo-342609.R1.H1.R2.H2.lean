import OMAReductions.R_mo_342609_R1_H1_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open ArithmeticFunction Finset
open OMA.R_mo_342609_R1_H1_R2

private lemma arithmetic_obstruction {t D C S T : ℕ}
    (ht : 10 ≤ t) (hp : (t+1).Prime) (hD : D = 3 ∨ 27 ≤ D) (hC : t+1 ≤ C)
    (hs : 2*S+1 = 9*D) (hT : t*T+1 = (t+1)*(t+1)*C)
    (he : S*T = (3*D)*((t+1)*C) + (D*2)*(C*t)) : False := by
  have hD0 : 0 < D := by omega
  have hC0 : 0 < C := by omega
  have hlt : (2*S)*(t*T) < (9*D)*((t+1)*(t+1)*C) := by
    calc
      (2*S)*(t*T) ≤ (9*D)*(t*T) := Nat.mul_le_mul_right _ (by omega)
      _ < (9*D)*((t+1)*(t+1)*C) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have he' : (2*S)*(t*T) = D*C*(2*t*(5*t+3)) := by
    calc
      (2*S)*(t*T) = 2*t*(S*T) := by ring
      _ = _ := by rw [he]; ring
  have hpoly : 2*t*(5*t+3) < 9*(t+1)*(t+1) := by
    apply (Nat.mul_lt_mul_left (Nat.mul_pos hD0 hC0)).mp
    calc
      D*C*(2*t*(5*t+3)) = (2*S)*(t*T) := he'.symm
      _ < (9*D)*((t+1)*(t+1)*C) := hlt
      _ = D*C*(9*(t+1)*(t+1)) := by ring
  have ht' : t < 13 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left t h
    nlinarith only [hpoly, hh, ht]
  have hfull : (2*S+1)*(t*T+1) = (9*D)*((t+1)*(t+1)*C) := by rw [hs, hT]
  interval_cases t <;> norm_num at hp
  all_goals
    rcases hD with hD | hD
    · subst D
      norm_num at hs hT he hfull hC
      nlinarith only [hs, hT, he, hfull, hC]
    · have h1 := Nat.mul_le_mul_right C hD
      have h2 := Nat.mul_le_mul_right D hC
      norm_num at hs hT he hfull hC h1 h2
      nlinarith only [hs, hT, he, hfull, hC, h1, h2]

private lemma sigma_geom (p e : ℕ) (hp : p.Prime) :
    (p-1) * sigma 1 (p ^ e) + 1 = p ^ (e+1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_le] at h
  simpa [mul_comm] using h

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_342609_R1_H1_R2.H2 := by
  intro u hu hs hc h3 h5 h7 heq
  obtain ⟨x, rfl⟩ := hs
  have hx0 : x ≠ 0 := by rintro rfl; simp at hu
  have h3x : 3 ∣ x := (Nat.prime_three.dvd_mul.mp h3).elim id id
  obtain ⟨a, w, hw, hxw⟩ := split Nat.prime_three hx0 h3x
  have hw0 : w ≠ 0 := by rintro rfl; simp at hxw; exact hx0 hxw
  have hc' : w.primeFactors.card = 1 := by
    have hxpf : x.primeFactors.card = 2 := by
      simpa [Nat.primeFactors_mul hx0 hx0] using hc
    rw [hxw, Nat.primeFactors_mul (by positivity) hw0,
      Nat.primeFactors_prime_pow (by omega : a+1 ≠ 0) Nat.prime_three] at hxpf
    have hnot : 3 ∉ w.primeFactors := fun h => hw (Nat.mem_primeFactors.mp h).2.1
    simpa [Finset.singleton_union, hnot] using hxpf
  obtain ⟨q, k, hq, hk, hqw⟩ := (isPrimePow_nat_iff w).mp
    (isPrimePow_iff_card_primeFactors_eq_one.mpr hc')
  subst w
  have hqx : q ∣ x := by
    rw [hxw]
    exact dvd_mul_of_dvd_right (dvd_pow_self q hk.ne') _
  have hqu : q ∣ x*x := dvd_mul_of_dvd_left hqx _
  have hq3 : q ≠ 3 := by
    intro e; subst q
    exact hw (dvd_pow_self 3 hk.ne')
  have hq5 : q ≠ 5 := by intro e; subst q; exact h5 hqu
  have hq7 : q ≠ 7 := by intro e; subst q; exact h7 hqu
  have hq2 : q ≠ 2 := by
    intro e; subst q
    obtain ⟨z, hz⟩ := hu
    omega
  have hq11 : 11 ≤ q := by
    by_contra! h
    have := hq.two_le
    interval_cases q <;> norm_num at hq <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, q = t+1 := ⟨q-1, by omega⟩
  let D := 3 ^ (2*a+1)
  let C := (t+1) ^ (2*(k-1)+1)
  let S := sigma 1 (3 ^ ((2*a+1)+1))
  let T := sigma 1 ((t+1) ^ ((2*(k-1)+1)+1))
  have hprod : x*x = 3^((2*a+1)+1) * (t+1)^((2*(k-1)+1)+1) := by
    rw [hxw]
    rw [show (2*a+1)+1 = (a+1)+(a+1) by omega,
      show (2*(k-1)+1)+1 = k+k by omega, pow_add, pow_add]
    ring
  have hcop : Nat.Coprime (3 ^ ((2*a+1)+1)) ((t+1) ^ ((2*(k-1)+1)+1)) := by
    have hc0 : Nat.Coprime 3 (t+1) := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm hq3)
    exact (hc0.pow_left _).pow_right _
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.totient_mul hcop,
    Nat.totient_prime_pow_succ Nat.prime_three, Nat.totient_prime_pow_succ hq] at heq
  have e3 : 3 ^ ((2*a+1)+1) = 3*D := by simp [D, pow_succ]; ring
  have eq : (t+1) ^ ((2*(k-1)+1)+1) = (t+1)*C := by simp [C, pow_succ]; ring
  rw [e3, eq] at heq
  have he : S*T = (3*D)*((t+1)*C) + (D*2)*(C*t) := by
    dsimp only [S, T, D, C]
    rw [e3, eq]
    exact heq
  have hS : 2*S+1 = 9*D := by
    have h := sigma_geom 3 ((2*a+1)+1) Nat.prime_three
    change 2*S+1 = _ at h
    rw [show (2*a+1+1)+1 = (2*a+1)+2 by omega, pow_add] at h
    dsimp [D] at *
    nlinarith only [h]
  have hT : t*T+1 = (t+1)*(t+1)*C := by
    have h := sigma_geom (t+1) ((2*(k-1)+1)+1) hq
    have hsub : t+1-1=t := by omega
    rw [hsub] at h
    change t*T+1 = _ at h
    rw [pow_succ, eq] at h
    calc t*T+1 = _ := h
         _ = _ := by ring
  have hD : D = 3 ∨ 27 ≤ D := by
    cases a with
    | zero => left; norm_num [D]
    | succ a =>
      right
      dsimp [D]
      calc 27 = 3^3 := by norm_num
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : t+1 ≤ C := by
    dsimp [C]
    calc t+1 = (t+1)^1 := by simp
         _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  exact arithmetic_obstruction (by omega) hq hD hC hS hT he
