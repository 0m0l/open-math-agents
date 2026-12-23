import OMAReductions.R_oeis_a278741_R1

-- Reduction oeis-a278741.R1.H2.R1 of step oeis-a278741.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a278741_R1_H2_R1

open LucasLehmer

/-- The order of `2 + √3` modulo the Mersenne number divides `2^p`. -/
def H1 : Prop :=
  ∀ i : ℕ, 33 ≤ i → (Nat.fermatNumber i).Prime → (Nat.fermatNumber (2 ^ i)).Prime →
    let p := Nat.fermatNumber i
    (X.ω : X (mersenne p)) ^ (2 ^ p) = 1

/-- At half the exponent, subtracting one gives a unit in the quadratic ring. -/
def H2 : Prop :=
  ∀ i : ℕ, 33 ≤ i → (Nat.fermatNumber i).Prime → (Nat.fermatNumber (2 ^ i)).Prime →
    let p := Nat.fermatNumber i
    IsUnit ((X.ω : X (mersenne p)) ^ (2 ^ (p - 1)) - 1)

private theorem lucasLehmerTest_of_power_and_unit (n : ℕ)
    (hpow : (X.ω : X (mersenne (n + 2))) ^ (2 ^ (n + 2)) = 1)
    (hunit : IsUnit ((X.ω : X (mersenne (n + 2))) ^ (2 ^ (n + 1)) - 1)) :
    LucasLehmerTest (n + 2) := by
  let a : X (mersenne (n + 2)) := X.ω ^ (2 ^ (n + 1))
  let b : X (mersenne (n + 2)) := X.ω ^ (2 ^ n)
  let c : X (mersenne (n + 2)) := X.ωb ^ (2 ^ n)
  have ha : a ^ 2 = 1 := by
    simpa only [a, ← pow_mul, ← Nat.pow_succ] using hpow
  have ha' : a + 1 = 0 := by
    apply hunit.mul_left_cancel
    calc
      (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = (a - 1) * 0 := by rw [ha, sub_self, mul_zero]
  have hba : b ^ 2 = a := by
    simp only [b, a, ← pow_mul, ← Nat.pow_succ]
  have hbc : b * c = 1 := by
    simp only [b, c, ← mul_pow, X.ω_mul_ωb, one_pow]
  have ht : (s n : X (mersenne (n + 2))) = 0 := by
    rw [X.closed_form]
    change b + c = 0
    apply (IsUnit.of_mul_eq_one c hbc).mul_left_cancel
    rw [mul_add, ← pow_two, hba, hbc, ha', mul_zero]
  change sZMod (n + 2) n = 0
  rw [sZMod_eq_s, ← X.fst_intCast]
  exact (congrArg Prod.fst ht).trans X.zero_fst

theorem main : H1 → H2 → OMA.R_oeis_a278741_R1.H2 := by
  intro hpow hunit i hi hFi hF2i
  change (mersenne (Nat.fermatNumber i)).Prime
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.two_lt_fermatNumber i).le
  have hp : Nat.fermatNumber i = n + 2 := hn.trans (Nat.add_comm 2 n)
  have ha := hpow i hi hFi hF2i
  have hb := hunit i hi hFi hF2i
  dsimp only at ha hb
  rw [hp] at ha hb ⊢
  rw [show n + 2 - 1 = n + 1 by omega] at hb
  exact lucas_lehmer_sufficiency (n + 2) (by omega)
    (lucasLehmerTest_of_power_and_unit n ha hb)

end OMA.R_oeis_a278741_R1_H2_R1
