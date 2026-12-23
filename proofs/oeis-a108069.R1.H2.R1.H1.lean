import OMAReductions.R_oeis_a108069_R1_H2_R1
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

private lemma two_dvd_of_factorial_mul_eq {x y k : ℕ}
    (hxy : x < y) (hyk : y ≤ k)
    (heq : Nat.factorial x * (k + 1) = Nat.factorial y) :
    2 ∣ k + 1 := by
  have hxy2 : x + 2 ≤ y := by
    by_contra h
    have hy : y = x + 1 := by omega
    rw [hy, Nat.factorial_succ, Nat.mul_comm (x + 1)] at heq
    have hk : k + 1 = x + 1 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos x) heq
    omega
  have hdvd : Nat.factorial (x + 2) ∣ Nat.factorial y := Nat.factorial_dvd_factorial hxy2
  rw [← heq] at hdvd
  have hfact : Nat.factorial (x + 2) = Nat.factorial x * ((x + 2) * (x + 1)) := by
    rw [show x + 2 = (x + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfact] at hdvd
  have hdvd' : (x + 2) * (x + 1) ∣ k + 1 :=
    (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos x)).mp hdvd
  have heven : 2 ∣ (x + 2) * (x + 1) := by
    rcases Nat.even_or_odd (x + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨(x + 2) * m, ?_⟩
      rw [hm]
      ring
    · refine ⟨(m + 1) * (x + 1), ?_⟩
      have hx2 : x + 2 = 2 * (m + 1) := by omega
      rw [hx2]
      ring
  exact dvd_trans heven hdvd'

theorem OMA.solution : OMA.R_oeis_a108069_R1_H2_R1.H1 := by
  intro i₁ i₂ i₃ j₁ j₂ j₃ _ h12 h23 h33 _ _ hp12 hp23 ⟨hj1, hj2⟩
  have hm1 : Nat.factorial i₁ * (j₂ + 1) = Nat.factorial i₂ := by
    have h : Nat.factorial i₁ * (j₂ + 1) * Nat.factorial j₂ =
        Nat.factorial i₂ * Nat.factorial j₂ := by
      calc Nat.factorial i₁ * (j₂ + 1) * Nat.factorial j₂
          = Nat.factorial i₁ * ((j₂ + 1) * Nat.factorial j₂) := by ring
        _ = Nat.factorial i₁ * Nat.factorial (j₂ + 1) := by rw [← Nat.factorial_succ]
        _ = Nat.factorial i₁ * Nat.factorial j₁ := by rw [hj1]
        _ = Nat.factorial i₂ * Nat.factorial j₂ := hp12
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j₂) h
  have hm2 : Nat.factorial i₂ * (j₃ + 1) = Nat.factorial i₃ := by
    have h : Nat.factorial i₂ * (j₃ + 1) * Nat.factorial j₃ =
        Nat.factorial i₃ * Nat.factorial j₃ := by
      calc Nat.factorial i₂ * (j₃ + 1) * Nat.factorial j₃
          = Nat.factorial i₂ * ((j₃ + 1) * Nat.factorial j₃) := by ring
        _ = Nat.factorial i₂ * Nat.factorial (j₃ + 1) := by rw [← Nat.factorial_succ]
        _ = Nat.factorial i₂ * Nat.factorial j₂ := by rw [hj2]
        _ = Nat.factorial i₃ * Nat.factorial j₃ := hp23
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j₃) h
  have hd1 : 2 ∣ j₂ + 1 := two_dvd_of_factorial_mul_eq h12 (by omega) hm1
  have hd2 : 2 ∣ j₃ + 1 := two_dvd_of_factorial_mul_eq h23 h33 hm2
  rw [hj2] at hd1
  omega
