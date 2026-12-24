import OMAReductions.R_mse_2749067_R1

-- Reduction mse-2749067.R1.H2.R1 of mse-2749067.R1.H2.
-- Adds Wilson quadratic-residue obstructions for primes q = m + 4, m + 5, m + 6, m + 7
-- and 5-adic / 2-adic divisibility constraints from m! = 20 * x * (5 * x + 1),
-- splitting on the parity of x.

/-!
From `m! = 100 x^2 + 20 x`, we have both `m! + 1 = (10 x + 1)^2` and `m! = 20 x (5 x + 1)`.
For `m ≥ 20`, Wilson's theorem `(q - 1)! ≡ -1 (mod q)` applied to primes `q = m + 4, m + 5, m + 6, m + 7`
yields:

* `q = m + 4` prime ⇒ `6 m! ≡ 1 (mod q)` ⇒ `(6 (10 x + 1))^2 ≡ 42 (mod q)`, so `IsSquare (42 : ZMod q)`.
* `q = m + 5` prime ⇒ `24 m! ≡ -1 (mod q)` ⇒ `(12 (10 x + 1))^2 ≡ 138 (mod q)`, so `IsSquare (138 : ZMod q)`.
* `q = m + 6` prime ⇒ `120 m! ≡ 1 (mod q)` ⇒ `(60 (10 x + 1))^2 ≡ 30 * 11^2 (mod q)`; since `q ≥ 26 > 11`
  is prime, `11` is invertible mod `q`, so `IsSquare (30 : ZMod q)`.
* `q = m + 7` prime ⇒ `720 m! ≡ -1 (mod q)` ⇒ `(60 (10 x + 1))^2 ≡ 3595 (mod q)`, so `IsSquare (3595 : ZMod q)`.

From `m! = 20 x (5 x + 1)`:

* `5` is coprime to `4` and `5 x + 1`, so `5 ^ (v_5(m!) - 1) ∣ x`.
* `2` is coprime to `5`, so `2 ^ (v_2(m!) - 2) ∣ x (5 x + 1)`. Since `x` and `5 x + 1` have opposite
  parity, `Even x` gives `2 ^ (v_2(m!) - 2) ∣ x` and `Odd x` gives `2 ^ (v_2(m!) - 2) ∣ 5 x + 1`.
-/

namespace OMA.R_mse_2749067_R1_H2_R1

private lemma sq_42_of_prime (m x : ℕ) (hq : (m + 4).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (42 : ZMod (m + 4)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 4)
  rw [show m + 4 - 1 = m + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 4)) + 4) = 0 := by
    have := ZMod.natCast_self (m + 4)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 4)) + 1 = (10 * (x : ZMod (m + 4)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 4))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 4)) + 3) * ((m : ZMod (m + 4)) + 2) *
      ((m : ZMod (m + 4)) + 1) = -6 := by
    have hm1 : (m : ZMod (m + 4)) + 3 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 4)) + 2 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 4)) + 1 = -3 := by linear_combination hz
    rw [hm1, hm2, hm3]; ring
  have hw' : 6 * ((m.factorial : ℕ) : ZMod (m + 4)) = 1 := by
    linear_combination -hw + ((m.factorial : ℕ) : ZMod (m + 4)) * hm_prod
  refine ⟨6 * (10 * (x : ZMod (m + 4)) + 1), ?_⟩
  linear_combination 36 * h2 - 6 * hw'

private lemma sq_138_of_prime (m x : ℕ) (hq : (m + 5).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (138 : ZMod (m + 5)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 5)
  rw [show m + 5 - 1 = m + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 5)) + 5) = 0 := by
    have := ZMod.natCast_self (m + 5)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 5)) + 1 = (10 * (x : ZMod (m + 5)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 5))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 5)) + 4) * ((m : ZMod (m + 5)) + 3) *
      ((m : ZMod (m + 5)) + 2) * ((m : ZMod (m + 5)) + 1) = 24 := by
    have hm1 : (m : ZMod (m + 5)) + 4 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 5)) + 3 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 5)) + 2 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 5)) + 1 = -4 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4]; ring
  have hw' : 24 * ((m.factorial : ℕ) : ZMod (m + 5)) = -1 := by
    linear_combination hw - ((m.factorial : ℕ) : ZMod (m + 5)) * hm_prod
  refine ⟨12 * (10 * (x : ZMod (m + 5)) + 1), ?_⟩
  linear_combination 144 * h2 - 6 * hw'

private lemma sq_30_of_prime (m x : ℕ) (hm : 20 ≤ m) (hq : (m + 6).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (30 : ZMod (m + 6)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 6)
  rw [show m + 6 - 1 = m + 1 + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 6)) + 6) = 0 := by
    have := ZMod.natCast_self (m + 6)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 6)) + 1 = (10 * (x : ZMod (m + 6)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 6))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 6)) + 5) * ((m : ZMod (m + 6)) + 4) *
      ((m : ZMod (m + 6)) + 3) * ((m : ZMod (m + 6)) + 2) *
      ((m : ZMod (m + 6)) + 1) = -120 := by
    have hm1 : (m : ZMod (m + 6)) + 5 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 6)) + 4 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 6)) + 3 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 6)) + 2 = -4 := by linear_combination hz
    have hm5 : (m : ZMod (m + 6)) + 1 = -5 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4, hm5]; ring
  have hw' : 120 * ((m.factorial : ℕ) : ZMod (m + 6)) = 1 := by
    linear_combination -hw + ((m.factorial : ℕ) : ZMod (m + 6)) * hm_prod
  have h11 : (11 : ZMod (m + 6)) ≠ 0 := by
    intro hzero
    have hdvd : m + 6 ∣ 11 := (ZMod.natCast_eq_zero_iff 11 (m + 6)).1 (by simpa using hzero)
    have hle : m + 6 ≤ 11 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : (60 * (10 * (x : ZMod (m + 6)) + 1)) ^ 2 = 30 * (11 : ZMod (m + 6)) ^ 2 := by
    linear_combination -3600 * h2 + 30 * hw'
  refine ⟨60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹, ?_⟩
  have hinv : (11 : ZMod (m + 6)) * (11 : ZMod (m + 6))⁻¹ = 1 := mul_inv_cancel₀ h11
  calc (30 : ZMod (m + 6))
      = 30 * ((11 : ZMod (m + 6)) * (11 : ZMod (m + 6))⁻¹) ^ 2 := by rw [hinv]; ring
    _ = (30 * (11 : ZMod (m + 6)) ^ 2) * ((11 : ZMod (m + 6))⁻¹) ^ 2 := by ring
    _ = (60 * (10 * (x : ZMod (m + 6)) + 1)) ^ 2 * ((11 : ZMod (m + 6))⁻¹) ^ 2 := by rw [hsq]
    _ = (60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹) *
        (60 * (10 * (x : ZMod (m + 6)) + 1) * (11 : ZMod (m + 6))⁻¹) := by ring

private lemma sq_3595_of_prime (m x : ℕ) (hq : (m + 7).Prime)
    (h : m.factorial + 1 = (10 * x + 1) ^ 2) :
    IsSquare (3595 : ZMod (m + 7)) := by
  have := Fact.mk hq
  have hw := ZMod.wilsons_lemma (p := m + 7)
  rw [show m + 7 - 1 = m + 1 + 1 + 1 + 1 + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ] at hw
  push_cast at hw
  have hz : ((m : ZMod (m + 7)) + 7) = 0 := by
    have := ZMod.natCast_self (m + 7)
    push_cast at this
    exact this
  have h2 : ((m.factorial : ℕ) : ZMod (m + 7)) + 1 = (10 * (x : ZMod (m + 7)) + 1) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (m + 7))) h
    push_cast at this
    exact this
  have hm_prod : ((m : ZMod (m + 7)) + 6) * ((m : ZMod (m + 7)) + 5) *
      ((m : ZMod (m + 7)) + 4) * ((m : ZMod (m + 7)) + 3) *
      ((m : ZMod (m + 7)) + 2) * ((m : ZMod (m + 7)) + 1) = 720 := by
    have hm1 : (m : ZMod (m + 7)) + 6 = -1 := by linear_combination hz
    have hm2 : (m : ZMod (m + 7)) + 5 = -2 := by linear_combination hz
    have hm3 : (m : ZMod (m + 7)) + 4 = -3 := by linear_combination hz
    have hm4 : (m : ZMod (m + 7)) + 3 = -4 := by linear_combination hz
    have hm5 : (m : ZMod (m + 7)) + 2 = -5 := by linear_combination hz
    have hm6 : (m : ZMod (m + 7)) + 1 = -6 := by linear_combination hz
    rw [hm1, hm2, hm3, hm4, hm5, hm6]; ring
  have hw' : 720 * ((m.factorial : ℕ) : ZMod (m + 7)) = -1 := by
    linear_combination hw - ((m.factorial : ℕ) : ZMod (m + 7)) * hm_prod
  refine ⟨60 * (10 * (x : ZMod (m + 7)) + 1), ?_⟩
  linear_combination 3600 * h2 - 5 * hw'

private lemma five_pow_dvd_x (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x) :
    5 ^ (m.factorial.factorization 5 - 1) ∣ x := by
  set k := m.factorial.factorization 5
  by_cases hk : k = 0
  · simp [hk]
  · have hpow : 5 ^ k ∣ m.factorial := Nat.ordProj_dvd m.factorial 5
    have hrewrite : m.factorial = 5 * (4 * x * (5 * x + 1)) := by rw [hfx]; ring
    rw [hrewrite] at hpow
    have hpow' : 5 * 5 ^ (k - 1) ∣ 5 * (4 * x * (5 * x + 1)) := by
      have : 5 ^ k = 5 * 5 ^ (k - 1) := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [hn]; simp [pow_succ, mul_comm]
      rwa [← this]
    have hdvd : 5 ^ (k - 1) ∣ 4 * x * (5 * x + 1) :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hpow'
    have hcop4 : Nat.Coprime (5 ^ (k - 1)) 4 :=
      (by decide : Nat.Coprime 5 4).pow_left (k - 1)
    have hcop5x1 : Nat.Coprime 5 (5 * x + 1) := by
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
      omega
    have hcop5x1_pow : Nat.Coprime (5 ^ (k - 1)) (5 * x + 1) := hcop5x1.pow_left (k - 1)
    have hdvd1 : 5 ^ (k - 1) ∣ x * (5 * x + 1) := by
      apply hcop4.dvd_of_dvd_mul_left
      convert hdvd using 1; ring
    exact hcop5x1_pow.dvd_of_dvd_mul_right hdvd1

private lemma two_pow_dvd_prod (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ x * (5 * x + 1) := by
  set k := m.factorial.factorization 2
  by_cases hk : k < 2
  · have : k - 2 = 0 := by omega
    simp [this]
  · have hpow : 2 ^ k ∣ m.factorial := Nat.ordProj_dvd m.factorial 2
    have hrewrite : m.factorial = 4 * (5 * (x * (5 * x + 1))) := by rw [hfx]; ring
    rw [hrewrite] at hpow
    have hpow' : 4 * 2 ^ (k - 2) ∣ 4 * (5 * (x * (5 * x + 1))) := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        calc 2 ^ k = 2 ^ ((k - 2) + 2) := by congr 1; omega
          _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; ring
      rwa [← this]
    have hdvd : 2 ^ (k - 2) ∣ 5 * (x * (5 * x + 1)) :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hpow'
    have hcop5 : Nat.Coprime (2 ^ (k - 2)) 5 :=
      (by decide : Nat.Coprime 2 5).pow_left (k - 2)
    exact hcop5.dvd_of_dvd_mul_left hdvd

private lemma two_pow_dvd_x_of_even (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x)
    (he : Even x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ x := by
  have hdvd := two_pow_dvd_prod m x hfx
  have hodd : ¬ 2 ∣ 5 * x + 1 := by
    rcases he with ⟨t, rfl⟩
    omega
  have hcop : Nat.Coprime (2 ^ (m.factorial.factorization 2 - 2)) (5 * x + 1) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).2 hodd).pow_left _
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma two_pow_dvd_5x1_of_odd (m x : ℕ) (hfx : m.factorial = 100 * x ^ 2 + 20 * x)
    (ho : Odd x) :
    2 ^ (m.factorial.factorization 2 - 2) ∣ 5 * x + 1 := by
  have hdvd := two_pow_dvd_prod m x hfx
  have hodd : ¬ 2 ∣ x := by
    rcases ho with ⟨t, rfl⟩
    omega
  have hcop : Nat.Coprime (2 ^ (m.factorial.factorization 2 - 2)) x :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).2 hodd).pow_left _
  exact hcop.dvd_of_dvd_mul_left hdvd


/-- Residual case with `Even x`, incorporating Wilson-QR constraints for `m + 4, …, m + 7`
and `5`-adic / `2`-adic divisibility consequences. -/
def H1 : Prop := ∀ m x : ℕ, 20 ≤ m → ¬ (m + 1).Prime →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  ((m + 4).Prime → IsSquare (42 : ZMod (m + 4))) →
  ((m + 5).Prime → IsSquare (138 : ZMod (m + 5))) →
  ((m + 6).Prime → IsSquare (30 : ZMod (m + 6))) →
  ((m + 7).Prime → IsSquare (3595 : ZMod (m + 7))) →
  5 ^ (m.factorial.factorization 5 - 1) ∣ x →
  Even x →
  2 ^ (m.factorial.factorization 2 - 2) ∣ x →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

/-- Residual case with `Odd x`, incorporating Wilson-QR constraints for `m + 4, …, m + 7`
and `5`-adic / `2`-adic divisibility consequences. -/
def H2 : Prop := ∀ m x : ℕ, 20 ≤ m → ¬ (m + 1).Prime →
  (∀ q : ℕ, q.Prime → (q = m + 2 ∨ q = m + 3) → q % 8 = 1 ∨ q % 8 = 7) →
  ((m + 4).Prime → IsSquare (42 : ZMod (m + 4))) →
  ((m + 5).Prime → IsSquare (138 : ZMod (m + 5))) →
  ((m + 6).Prime → IsSquare (30 : ZMod (m + 6))) →
  ((m + 7).Prime → IsSquare (3595 : ZMod (m + 7))) →
  5 ^ (m.factorial.factorization 5 - 1) ∣ x →
  Odd x →
  2 ^ (m.factorial.factorization 2 - 2) ∣ 5 * x + 1 →
  m.factorial ≠ 100 * x ^ 2 + 20 * x

theorem main : H1 → H2 → OMA.R_mse_2749067_R1.H2 := by
  intro h1 h2 m x hm hnp hK hfx
  have key : m.factorial + 1 = (10 * x + 1) ^ 2 := by rw [hfx]; ring
  have h4 : (m + 4).Prime → IsSquare (42 : ZMod (m + 4)) := fun hq => sq_42_of_prime m x hq key
  have h5 : (m + 5).Prime → IsSquare (138 : ZMod (m + 5)) := fun hq => sq_138_of_prime m x hq key
  have h6 : (m + 6).Prime → IsSquare (30 : ZMod (m + 6)) := fun hq => sq_30_of_prime m x hm hq key
  have h7 : (m + 7).Prime → IsSquare (3595 : ZMod (m + 7)) := fun hq => sq_3595_of_prime m x hq key
  have hv5 : 5 ^ (m.factorial.factorization 5 - 1) ∣ x := five_pow_dvd_x m x hfx
  rcases Nat.even_or_odd x with he | ho
  · exact h1 m x hm hnp hK h4 h5 h6 h7 hv5 he (two_pow_dvd_x_of_even m x hfx he) hfx
  · exact h2 m x hm hnp hK h4 h5 h6 h7 hv5 ho (two_pow_dvd_5x1_of_odd m x hfx ho) hfx

end OMA.R_mse_2749067_R1_H2_R1
