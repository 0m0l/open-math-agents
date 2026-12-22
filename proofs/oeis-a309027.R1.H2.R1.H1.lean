import OMAReductions.R_oeis_a309027_R1_H2_R1

-- Step oeis-a309027.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a309027.R1.H2.R1
-- Credit: @lennyRug
-- H1 := ∀ X Y : ℤ, Y^2 = X^3 - 72 → Even Y

theorem OMA.solution : OMA.R_oeis_a309027_R1_H2_R1.H1 := by
  intro X Y h
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have key : ∀ N : ℕ, (∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 1 ∨ p % 8 = 3) →
      N % 8 = 1 ∨ N % 8 = 3 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      by_cases h0 : N = 0
      · subst h0
        have := hN 2 Nat.prime_two (dvd_zero 2)
        omega
      by_cases h1 : N = 1
      · subst h1; omega
      obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd h1
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact h0 (by simp)
      have hlt : a < p * a := by
        have := hp.two_le
        have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        nlinarith
      have h1' := hN p hp (dvd_mul_right p a)
      have h2' := ih a hlt (fun q hq hqa => hN q hq (dvd_mul_of_dvd_right hqa p))
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;>
        simp [Nat.mul_mod, h1', h2']
  -- mod 8 analysis
  have hY2 : Y % 2 = 1 := Int.odd_iff.mp hodd
  have hYsq : Y ^ 2 % 8 = 1 := by
    have h8 : Y % 8 = 1 ∨ Y % 8 = 3 ∨ Y % 8 = 5 ∨ Y % 8 = 7 := by omega
    rcases h8 with h8 | h8 | h8 | h8 <;> simp [pow_two, Int.mul_emod, h8]
  have hX3 : X ^ 3 % 8 = 1 := by
    have e : X ^ 3 = Y ^ 2 + 72 := by linarith
    rw [e]
    generalize Y ^ 2 = s at hYsq
    omega
  have hX8 : X % 8 = 1 := by
    have h8 : X % 8 = 0 ∨ X % 8 = 1 ∨ X % 8 = 2 ∨ X % 8 = 3 ∨ X % 8 = 4 ∨ X % 8 = 5 ∨
        X % 8 = 6 ∨ X % 8 = 7 := by omega
    rcases h8 with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 <;>
      simp [pow_succ, Int.mul_emod, h8] at hX3 <;> exact h8
  have hX5 : 5 ≤ X := by
    by_contra hc
    have hX1 : X ≤ 1 := by omega
    rcases le_or_gt X 0 with hneg | hpos
    · nlinarith [mul_nonneg (sq_nonneg X) (show (0 : ℤ) ≤ -X by linarith), sq_nonneg Y]
    · have : X = 1 := by omega
      subst this
      nlinarith [sq_nonneg Y]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = X - 4 := ⟨(X - 4).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hN8 : N % 8 = 5 := by omega
  have hdvd : (N : ℤ) ∣ Y ^ 2 + 8 := ⟨X ^ 2 + 4 * X + 16, by rw [hN]; linear_combination h⟩
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ N → p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp hpN
    haveI : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hpz : (p : ℤ) ∣ Y ^ 2 + 8 := dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hdvd
    have hz : ((Y : ZMod p)) ^ 2 + 8 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y ^ 2 + 8) p).mpr hpz
      push_cast at this
      exact this
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h2'
      have := Nat.le_of_dvd (by norm_num) hd
      have := hp.two_le
      omega
    obtain ⟨c, hc⟩ : ∃ c : ZMod p, 2 * c = 1 := ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h2ne⟩
    have hsq : IsSquare (-2 : ZMod p) :=
      ⟨(Y : ZMod p) * c, by linear_combination (-c ^ 2) * hz + 2 * (2 * c + 1) * hc⟩
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
  have := key N hprimes
  omega
