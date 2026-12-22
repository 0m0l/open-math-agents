import OMAReductions.R_oeis_a186267_R1

open OMA.S_oeis_a186267

namespace OMA.A186267

private def offsets : Fin 3 → ℕ := ![0, 2, 6]

private theorem phase_value {k : ℕ} {r : Fin 3} (hr : (k + 2) % 3 = r.val) :
    f k + 1 = (offsets r : ℤ) := by
  have hindex : (⟨(k + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = r := Fin.ext hr
  unfold f
  rw [hindex]
  fin_cases r <;> decide

theorem prime_triple (t : ℕ) (ht : 7 ≤ t) (hbound : 3 * Nat.sqrt (t + 6) < t)
    (hcop : ∀ j : ℕ, 1 ≤ j → j ≤ 3 * Nat.sqrt (t + 6) →
      j.Coprime (((t - j + 1 : ℕ) : ℤ) + f (t - j + 1)).natAbs) :
    t.Prime ∧ (t + 2).Prime ∧ (t + 6).Prime := by
  have exclude {d j : ℕ} {r : Fin 3} (hd : 2 ≤ d) (hj : 1 ≤ j)
      (hjb : j ≤ 3 * Nat.sqrt (t + 6)) (hr : (t - j) % 3 = r.val)
      (hdj : d ∣ j) (hdt : d ∣ t + offsets r) : False := by
    have hshift := phase_value (k := t - j + 1) (r := r) (by omega)
    have hval : (((t - j + 1 : ℕ) : ℤ) + f (t - j + 1)).natAbs = t + offsets r - j := by
      have heq : ((t - j + 1 : ℕ) : ℤ) + f (t - j + 1) =
          ((t + offsets r - j : ℕ) : ℤ) := by omega
      rw [heq, Int.natAbs_natCast]
    have h := hcop j hj hjb
    rw [hval] at h
    have hdiv := Nat.dvd_gcd hdj (Nat.dvd_sub hdt hdj)
    rw [h.gcd_eq_one] at hdiv
    exact (by omega : ¬ d ≤ 1) (Nat.le_of_dvd (by decide) hdiv)
  have hthree : 3 ≤ 3 * Nat.sqrt (t + 6) := by
    have := Nat.sqrt_pos.mpr (show 0 < t + 6 by omega)
    omega
  -- The three candidates avoid 3 precisely when t has residue 2.
  have htmod : t % 3 = 2 := by
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h0 | h1 | h2
    · exfalso
      apply exclude (d := 3) (j := 3) (r := 0) (by decide) (by decide) hthree
        (by change (t - 3) % 3 = 0; omega) (dvd_refl _)
      change 3 ∣ t + 0
      omega
    · exfalso
      apply exclude (d := 3) (j := 3) (r := 1) (by decide) (by decide) hthree
        (by change (t - 3) % 3 = 1; omega) (dvd_refl _)
      change 3 ∣ t + 2
      omega
    · exact h2
  have prime_at (r : Fin 3) : (t + offsets r).Prime := by
    have hro : offsets r ≤ 6 := by fin_cases r <;> decide
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hs hdiv
    have hdb : d ≤ Nat.sqrt (t + 6) :=
      hs.trans (Nat.sqrt_le_sqrt (by omega))
    have hdm : d % 3 ≠ 0 := by
      intro hz
      have h3 := (Nat.dvd_of_mod_eq_zero hz).trans hdiv
      fin_cases r <;> simp [offsets] at h3 <;> omega
    -- Multiples d, 2d and 3d cover all three phases when d is not a multiple of 3.
    have hcases : (t - d) % 3 = r.val ∨ (t - 2 * d) % 3 = r.val ∨
        (t - 3 * d) % 3 = r.val := by
      have hlast : (t - 3 * d) % 3 = 2 := by omega
      rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with hd₁ | hd₂
      · fin_cases r
        · right; left
          change (t - 2 * d) % 3 = 0
          omega
        · left
          change (t - d) % 3 = 1
          omega
        · exact Or.inr (Or.inr hlast)
      · fin_cases r
        · left
          change (t - d) % 3 = 0
          omega
        · right; left
          change (t - 2 * d) % 3 = 1
          omega
        · exact Or.inr (Or.inr hlast)
    rcases hcases with h₁ | h₂ | h₃
    · exact exclude hd (by omega) (by omega) h₁ (dvd_refl d) hdiv
    · exact exclude hd (by omega) (by omega) h₂ (dvd_mul_left d 2) hdiv
    · exact exclude hd (by omega) (by omega) h₃ (dvd_mul_left d 3) hdiv
  exact ⟨by simpa [offsets] using prime_at 0, by simpa [offsets] using prime_at 1,
    by simpa [offsets] using prime_at 2⟩

end OMA.A186267

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := OMA.A186267.prime_triple

