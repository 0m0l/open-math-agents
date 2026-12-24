import OMAStatements.S_mo_412500

namespace OMA.R_mo_412500_R1

open OMA.S_mo_412500 (sigma linkedCount)

-- Credit: @bigdegenenergy.
-- The Euler factor 5 can be handled without a linked-count bound.
def H1 : Prop :=
  ∀ a : ℕ, Nat.Coprime 5 a →
    sigma (5 * a ^ 2) = 2 * (5 * a ^ 2) →
    1 < Nat.gcd (sigma 5) (sigma (a ^ 2))

-- The remaining Euler factors still require the original hypotheses.
def H2 : Prop :=
  ∀ (v p k : ℕ) (prime exponent : Fin v → ℕ),
    (p ≠ 5 ∨ k ≠ 1) →
    Nat.Prime p → p % 4 = 1 → k % 4 = 1 →
    Function.Injective prime →
    (∀ i, Nat.Prime (prime i) ∧ Odd (prime i) ∧ prime i ≠ p ∧ 0 < exponent i) →
    let squarePart := ∏ i : Fin v, prime i ^ (2 * exponent i)
    let m := p ^ k * squarePart
    sigma m = 2 * m →
    (v : ℝ) + 1 - Real.log ((v : ℝ) + 1) / Real.log 2 ≤
      (linkedCount prime exponent : ℝ) →
    1 < Nat.gcd (sigma (p ^ k)) (sigma squarePart)

theorem five_case : H1 := by
  intro a hcop hperfect
  have h5 : sigma 5 = 6 := by decide
  have h3 : Nat.Prime 3 := by decide
  have hmul : sigma (5 * a ^ 2) = sigma 5 * sigma (a ^ 2) :=
    (hcop.pow_right 2).sum_divisors_mul
  rw [hmul, h5] at hperfect
  have hd : 3 ∣ 10 * a ^ 2 := by
    refine ⟨2 * sigma (a ^ 2), ?_⟩
    omega
  have ha : 3 ∣ a := h3.dvd_of_dvd_pow
    ((h3.dvd_mul.mp hd).resolve_left (by decide))
  obtain ⟨b, hb⟩ := ha
  have heq : 6 * sigma (a ^ 2) = 90 * b ^ 2 := calc
    _ = 2 * (5 * a ^ 2) := hperfect
    _ = _ := by rw [hb]; ring
  have hs : 3 ∣ sigma (a ^ 2) := ⟨5 * b ^ 2, by omega⟩
  rw [h5]
  have hg : 3 ∣ Nat.gcd 6 (sigma (a ^ 2)) := Nat.dvd_gcd (by decide) hs
  exact lt_of_lt_of_le (by decide : 1 < 3)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by decide)) hg)

theorem main : H1 → H2 → type_of% @OMA.S_mo_412500.main := by
  intro h1 h2 v p k prime exponent hp hp4 hk4 hinj hpr
  dsimp only
  intro hperfect hlink
  by_cases hp5 : p = 5
  · by_cases hk1 : k = 1
    · subst p
      subst k
      simp only [pow_one] at hperfect ⊢
      let a := ∏ i : Fin v, prime i ^ exponent i
      have ha : (∏ i : Fin v, prime i ^ (2 * exponent i)) = a ^ 2 := by
        dsimp only [a]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro i _
        rw [← pow_mul, Nat.mul_comm 2]
      have hc : Nat.Coprime 5 a := by
        apply Nat.Coprime.prod_right
        intro i _
        apply Nat.Coprime.pow_right
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        exact (hpr i).2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (hpr i).1).mp hd).symm
      rw [ha] at hperfect ⊢
      exact h1 a hc hperfect
    · exact h2 v p k prime exponent (Or.inr hk1) hp hp4 hk4 hinj hpr hperfect hlink
  · exact h2 v p k prime exponent (Or.inl hp5) hp hp4 hk4 hinj hpr hperfect hlink

end OMA.R_mo_412500_R1
