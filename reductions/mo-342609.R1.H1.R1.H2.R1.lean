import OMAReductions.R_mo_342609_R1_H1_R1

-- Reduction mo-342609.R1.H1.R1.H2.R1 of step mo-342609.R1.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mo_342609_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

private def Cofactor (v : ℕ) : Prop :=
  1 < v ∧ Odd v ∧ IsSquare v ∧ ¬ 3 ∣ v ∧ ¬ 5 ∣ v ∧ ¬ 7 ∣ v

private def totientTerm (v : ℕ) : ℕ := 2 * (v + 2 * (v.totient / 3))

/-- With no cancellation modulo three, the exponent is read off from the divisor sum. -/
def H1 : Prop :=
  ∀ v : ℕ, Cofactor v → 3 ∣ v.totient →
    let s := sigma 1 v
    let b := totientTerm v
    let a := s.factorization 3
    ¬ 3 ∣ b → 2 ≤ a → Even a → b + s / 3 ^ a ≠ 3 * s

/-- When the totient term is divisible by three, the gcd recovers the common factor. -/
def H2 : Prop :=
  ∀ v : ℕ, Cofactor v → 3 ∣ v.totient →
    let s := sigma 1 v
    let b := totientTerm v
    let g := s.gcd b
    3 ∣ b → (∃ a : ℕ, 2 ≤ a ∧ Even a ∧ s / g = 3 ^ a) → b + g ≠ 3 * s

private lemma three_dvd_totient {v : ℕ} (hv : v ≠ 0) (hsq : IsSquare v)
    (hv3 : ¬ 3 ∣ v) (hs : 3 ∣ sigma 1 v) : 3 ∣ v.totient := by
  rw [sigma_one_apply v, Nat.sum_divisors hv] at hs
  obtain ⟨p, hp, hsum⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hs
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpv := Nat.dvd_of_mem_primeFactors hp
  have hp0 : p % 3 ≠ 0 := by
    intro h
    exact hv3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hpv)
  have he : Even (v.factorization p) := by
    obtain ⟨r, rfl⟩ := hsq
    have hr : r ≠ 0 := by rintro rfl; simp at hv
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨r.factorization p, rfl⟩
  have hp1 : p % 3 = 1 := by
    by_contra h
    have hp2 : p % 3 = 2 := by omega
    obtain ⟨k, hk⟩ := he
    have hpow : p ^ (v.factorization p + 1) % 3 = 2 := by
      have hm : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp2]
      rw [hk, ← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hm, hp2]
      simp
    have hgeom := OMA.R_mo_342609_R1_H1_R1.geom (p - 1) (v.factorization p + 1)
    rw [Nat.sub_add_cancel hprime.pos] at hgeom
    have hmod := congrArg (fun x : ℕ => x % 3) hgeom
    change (_ * (p - 1) + 1) % 3 = p ^ (v.factorization p + 1) % 3 at hmod
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hsum, hpow] at hmod
    simp at hmod
  apply dvd_trans _ (Nat.totient_dvd_of_dvd hpv)
  rw [Nat.totient_prime hprime, Nat.dvd_iff_mod_eq_zero]
  omega

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R1.H2 := by
  intro h1 h2 u hu hsq hu3 hu5 hu7 hnpp heq
  obtain ⟨r, rfl⟩ := hsq
  have hr : r ≠ 0 := by rintro rfl; simp at hu
  have hr3 : 3 ∣ r := by simpa only [Nat.prime_three.dvd_mul, or_self] using hu3
  obtain ⟨k, w, hw3, rfl⟩ := OMA.R_mo_342609_R1_H1_R1.split Nat.prime_three hr hr3
  let v := w * w
  let n := k + k + 1
  have huform : (3 ^ (k + 1) * w) * (3 ^ (k + 1) * w) = 3 ^ (n + 1) * v := by
    have ha : n + 1 = (k + 1) + (k + 1) := by dsimp [n]; omega
    rw [ha, pow_add]
    dsimp [v]
    ring
  rw [huform] at hu hu5 hu7 hnpp heq
  have hv3 : ¬ 3 ∣ v := by simpa only [v, Nat.prime_three.dvd_mul, or_self] using hw3
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hu
  have hv1 : 1 < v := by
    by_contra h
    have hv : v = 1 := by omega
    apply hnpp
    rw [hv, mul_one]
    exact (isPrimePow_nat_iff _).mpr ⟨3, n + 1, Nat.prime_three, by omega, rfl⟩
  have hcof : Cofactor v := ⟨hv1, (Nat.odd_mul.mp hu).2, ⟨w, rfl⟩, hv3,
    fun h => hu5 (dvd_mul_of_dvd_right h _), fun h => hu7 (dvd_mul_of_dvd_right h _)⟩
  have hc : Nat.Coprime (3 ^ (n + 1)) v :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hv3).pow_left _
  let s := sigma 1 v
  let G := sigma 1 (3 ^ (n + 1))
  have hG : 2 * G + 1 = 3 * 3 ^ (n + 1) := by
    have h := OMA.R_mo_342609_R1_H1_R1.geom 2 (n + 1 + 1)
    dsimp [G]
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    rw [pow_succ] at h
    simpa [mul_comm] using h
  have hg3 : ¬ 3 ∣ G := by
    intro h
    obtain ⟨j, hj⟩ := h
    rw [hj] at hG
    omega
  have hcopG : Nat.Coprime 3 G :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hg3
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc,
    Nat.totient_prime_pow_succ Nat.prime_three] at heq
  change G * s = 3 ^ (n + 1) * v + (3 ^ n * (3 - 1)) * v.totient at heq
  have he : G * s = 3 ^ n * (3 * v + 2 * v.totient) := by rw [heq, pow_succ]; ring
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hsd : 3 ^ n ∣ s := (hcopG.pow_left n).dvd_of_dvd_mul_left ⟨_, he⟩
  have ht := three_dvd_totient hv0 hcof.2.2.1 hv3
    (dvd_trans (dvd_pow_self 3 hn) hsd)
  have he' : G * s = 3 ^ (n + 1) * (v + 2 * (v.totient / 3)) := by
    calc
      G * s = 3 ^ n * (3 * v + 2 * v.totient) := he
      _ = 3 ^ n * (3 * v + 2 * ((v.totient / 3) * 3)) :=
        congrArg (fun t : ℕ => 3 ^ n * (3 * v + 2 * t)) (Nat.div_mul_cancel ht).symm
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨c, hs⟩ : 3 ^ (n + 1) ∣ s :=
    (hcopG.pow_left (n + 1)).dvd_of_dvd_mul_left ⟨_, he'⟩
  let b := totientTerm v
  have hb : b = (2 * G) * c := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ (n + 1) by positivity)
    calc
      3 ^ (n + 1) * b = 2 * (G * s) := by
        rw [he']
        dsimp [b, totientTerm]
        ring
      _ = 3 ^ (n + 1) * (2 * G * c) := by rw [hs]; ring
  have hsum : b + c = 3 * s := by rw [hb, hs, ← add_one_mul, hG]; ring
  have ha : 2 ≤ n + 1 := by dsimp [n]; omega
  have haEven : Even (n + 1) := ⟨k + 1, by dsimp [n]; omega⟩
  by_cases h3 : 3 ∣ b
  · have hcop : Nat.Coprime (3 ^ (n + 1)) (2 * G) := by
      apply Nat.Coprime.pow_left
      exact (by decide : Nat.Coprime 3 2).mul_right hcopG
    have hg : s.gcd b = c := by
      rw [hs, hb, mul_comm (3 ^ (n + 1)) c, mul_comm (2 * G) c,
        Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have hcpos : 0 < c := by
      have hspos : 0 < s := lt_of_lt_of_le (by omega : 0 < v)
        (OMA.R_mo_342609_R1_H1_R1.le_sig hv0)
      by_contra! h
      have hc0 : c = 0 := by omega
      simp [hs, hc0] at hspos
    have hq : s / s.gcd b = 3 ^ (n + 1) := by rw [hg, hs, Nat.mul_div_cancel _ hcpos]
    exact h2 v hcof ht h3 ⟨n + 1, ha, haEven, hq⟩ (by rw [hg]; exact hsum)
  · have hc3 : ¬ 3 ∣ c := by
      intro h
      apply h3
      rw [hb]
      exact dvd_mul_of_dvd_right h _
    have hval : s.factorization 3 = n + 1 := by
      rw [hs, Nat.factorization_mul_apply_of_coprime
        (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hc3).pow_left _),
        Nat.factorization_pow_self Nat.prime_three, Nat.factorization_eq_zero_of_not_dvd hc3,
        add_zero]
    have hq : s / 3 ^ (s.factorization 3) = c := by
      rw [hval, hs, Nat.mul_div_cancel_left _ (by positivity)]
    exact h1 v hcof ht h3 (by rw [hval]; exact ha) (by rw [hval]; exact haEven) (by rw [hq]; exact hsum)

end OMA.R_mo_342609_R1_H1_R1_H2_R1
