import OMAReductions.R_mo_235576_R1

-- Reduction mo-235576.R1.H2.R1 of step mo-235576.R1.H2
-- Credit: @Alewawa

namespace OMA.R_mo_235576_R1_H2_R1

open OMA.S_mo_235576

def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → ¬ IsPrimePow b → 3 < b.minFac →
    ArithmeticFunction.sigma 1 (2 * b ^ 2) ≠ 2 * (2 * b ^ 2) - 1

def H2 : Prop :=
  ∀ q k : ℕ,
    let b := 2 * (q * k) + 1
    0 < k → q.Prime → 3 < q → q < b.minFac → ¬ IsPrimePow b →
      properSigmaSq b ≠ 4 * k * (q * k + 1)

def H3 : Prop :=
  ∀ q k : ℕ,
    let b := 2 * (q * k) - 1
    0 < k → q.Prime → 3 < q → q < b.minFac → ¬ IsPrimePow b →
      properSigmaSq b ≠ 4 * k * (q * k - 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R1.H2 := by
  intro halmost hplus hminus
  unfold OMA.R_mo_235576_R1.H2
  intro b q hbodd hb hbpow hq hqgt hqmin heq
  by_cases hq3 : q = 3
  · subst q
    have hcop : Nat.Coprime 2 (b ^ 2) := (hbodd.pow : Odd (b ^ 2)).coprime_two_left
    have hsigma2 : ArithmeticFunction.sigma 1 2 = 3 := by
      have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
      norm_num [Finset.sum_range_succ] at h
      exact h
    have hmul : ArithmeticFunction.sigma 1 (2 * b ^ 2) =
        3 * ArithmeticFunction.sigma 1 (b ^ 2) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, hsigma2]
    have hle : b ^ 2 ≤ ArithmeticFunction.sigma 1 (b ^ 2) := by
      rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    apply halmost b hbodd hb hbpow hqmin
    unfold properSigmaSq at heq
    omega
  · have hqgt3 : 3 < q := by omega
    obtain ⟨n, hn⟩ := hbodd
    have hfactor : b ^ 2 - 1 = 4 * (n * (n + 1)) := by
      rw [hn, show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]
      omega
    have hdiv : q ∣ 4 * (n * (n + 1)) :=
      ⟨properSigmaSq b, hfactor.symm.trans heq⟩
    have hqnot4 : ¬ q ∣ 4 := by
      intro h
      have hqle := Nat.le_of_dvd (by decide : 0 < 4) h
      have he : q = 4 := by omega
      exact (by decide : ¬ Nat.Prime 4) (he ▸ hq)
    rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hdiv).resolve_left hqnot4) with h | h
    · obtain ⟨k, hk⟩ := h
      have hkpos : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro hzero
        simp [hzero] at hk
        omega
      have hform : b = 2 * (q * k) + 1 := by rw [hn, hk]
      have hsum : properSigmaSq b = 4 * k * (q * k + 1) := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        calc
          q * properSigmaSq b = 4 * (n * (n + 1)) := heq.symm.trans hfactor
          _ = q * (4 * k * (q * k + 1)) := by rw [hk]; ring
      exact hplus q k hkpos hq hqgt3 (hform ▸ hqmin) (hform ▸ hbpow) (hform ▸ hsum)
    · obtain ⟨k, hk⟩ := h
      have hkpos : 0 < k := by
        apply Nat.pos_of_ne_zero
        intro hzero
        simp [hzero] at hk
      have hn' : n = q * k - 1 := by omega
      have hform : b = 2 * (q * k) - 1 := by omega
      have hsum : properSigmaSq b = 4 * k * (q * k - 1) := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        calc
          q * properSigmaSq b = 4 * (n * (n + 1)) := heq.symm.trans hfactor
          _ = 4 * ((q * k - 1) * (q * k)) := by
            exact congrArg (fun x : ℕ => 4 * x) (congrArg₂ (· * ·) hn' hk)
          _ = q * (4 * k * (q * k - 1)) := by ring
      exact hminus q k hkpos hq hqgt3 (hform ▸ hqmin) (hform ▸ hbpow) (hform ▸ hsum)

end OMA.R_mo_235576_R1_H2_R1
