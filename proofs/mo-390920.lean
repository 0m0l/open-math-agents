import OMAStatements.S_mo_390920
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390920.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A B C hC
    exact ⟨fun x ↦ by ring, by ring, by rw [← hC]; ring⟩
  · intro A B C l hl hl2 hcop hC hdvd hbad
    have hcop16 : IsCoprime (l : ℤ) 16 := by
      have : Nat.Coprime l 2 := (Nat.coprime_primes hl (by decide)).mpr hl2
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by
        have h16 : (16 : ℕ) = 2 ^ 4 := by decide
        simpa [Int.gcd, h16] using this.pow_right 4)
    have hquad : (l : ℤ) ∣ A ^ 2 + A * B + B ^ 2 := hcop16.dvd_of_dvd_mul_left hbad
    have hlpZ : Prime (l : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hl)
    have hd_cases : (l : ℤ) ∣ A ∨ (l : ℤ) ∣ B ∨ (l : ℤ) ∣ C := by
      rcases hlpZ.dvd_mul.mp hdvd with hAB | hC'
      · rcases hlpZ.dvd_mul.mp hAB with hA | hB
        · exact Or.inl hA
        · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr hC')
    have hcontr : (l : ℤ) ∣ A ∧ (l : ℤ) ∣ B := by
      rcases hd_cases with hA | hB | hC'
      · refine ⟨hA, ?_⟩
        have hB2 : (l : ℤ) ∣ B ^ 2 := by
          have : B ^ 2 = (A ^ 2 + A * B + B ^ 2) - A * (A + B) := by ring
          rw [this]; exact dvd_sub hquad (dvd_mul_of_dvd_left hA _)
        exact hlpZ.dvd_of_dvd_pow hB2
      · refine ⟨?_, hB⟩
        have hA2 : (l : ℤ) ∣ A ^ 2 := by
          have : A ^ 2 = (A ^ 2 + A * B + B ^ 2) - B * (A + B) := by ring
          rw [this]; exact dvd_sub hquad (dvd_mul_of_dvd_left hB _)
        exact hlpZ.dvd_of_dvd_pow hA2
      · have hA2 : (l : ℤ) ∣ A ^ 2 := by
          have hAB : (l : ℤ) ∣ A * B := by
            have h1 : A * B = C ^ 2 - (A ^ 2 + A * B + B ^ 2) := by rw [← hC]; ring
            rw [h1]; exact dvd_sub (dvd_pow hC' (by decide)) hquad
          rcases hlpZ.dvd_mul.mp hAB with hA | hB
          · exact dvd_pow hA (by decide)
          · have hA' : (l : ℤ) ∣ A := by
              have : A = C - B := by linarith
              rw [this]; exact dvd_sub hC' hB
            exact dvd_pow hA' (by decide)
        have hA : (l : ℤ) ∣ A := hlpZ.dvd_of_dvd_pow hA2
        exact ⟨hA, by rw [show B = C - A by linarith]; exact dvd_sub hC' hA⟩
    have hg : l ∣ Int.gcd A B := Nat.dvd_gcd (Int.natCast_dvd.mp hcontr.1) (Int.natCast_dvd.mp hcontr.2)
    rw [hcop] at hg; exact hl.ne_one (Nat.eq_one_of_dvd_one hg)
  · intro a b c p l hl hl2 habc
    have hpow : 16 * (a ^ p * b ^ p * c ^ p) ^ 2 = 16 * (a * b * c) ^ (2 * p) := by ring
    refine ⟨hpow, ?_⟩
    rw [hpow]
    haveI : Fact l.Prime := ⟨hl⟩
    rw [padicValInt.mul (by norm_num) (pow_ne_zero _ habc)]
    have h16 : padicValInt l (16 : ℤ) = 0 := by
      rw [padicValInt.eq_zero_iff]
      right; right
      intro hd
      have hdn : l ∣ 16 := Int.natCast_dvd_natCast.mp hd
      have hdl : l ∣ 2 := hl.dvd_of_dvd_pow (by rw [show (16 : ℕ) = 2 ^ 4 by decide] at hdn; exact hdn)
      exact hl2 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp hdl)
    rw [h16, zero_add, padicValInt, Int.natAbs_pow, padicValNat.pow (a * b * c).natAbs (2 * p)]
    exact dvd_mul_right (2 * p) _
