import OMAReductions.R_oeis_a085758_R1_H2_R1

-- Step oeis-a085758.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a085758.R1.H2.R1
-- Credit: @sturdy4days
-- H1 := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x → ¬ 43 ^ 2 ∣ x →     ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/proofs/oeis-a036913.lean#L26-L30 (via LTS Wiki)
private theorem totient_mul_of_dvd {x y : ℕ} (hx : 0 < x) (h : x ∣ y) :
    (x*y).totient = x*y.totient := by
  have h1 := Nat.totient_gcd_mul_totient_mul x y
  rw [Nat.gcd_eq_left h, mul_assoc, mul_comm y.totient] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hx) h1

theorem OMA.solution : OMA.R_oeis_a085758_R1_H2_R1.H1 := by
  intro m x hx hφ h1764 hsquare
  change ¬ 1849 ∣ x at hsquare
  have hprime : Nat.Prime 43 := by decide
  by_cases h43 : 43 ∣ x
  · obtain ⟨t, rfl⟩ := h43
    have h42 : 42 ∣ t := by omega
    have hfree : ¬ 43 ∣ t := by omega
    refine ⟨42 * t, by omega, ?_, by omega⟩
    rw [totient_mul_of_dvd (by decide) h42]
    simpa only [Nat.totient_mul_of_prime_of_not_dvd hprime hfree] using hφ
  · obtain ⟨r, rfl⟩ := h1764
    have hfree : ¬ 43 ∣ 42 * r := by omega
    refine ⟨43 * (42 * r), by omega, ?_, by omega⟩
    rw [Nat.totient_mul_of_prime_of_not_dvd hprime hfree]
    rw [show 1764 * r = 42 * (42 * r) by omega,
      totient_mul_of_dvd (by decide) (dvd_mul_right 42 r)] at hφ
    exact hφ

