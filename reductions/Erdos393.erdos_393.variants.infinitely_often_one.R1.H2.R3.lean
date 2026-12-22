import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

/-!
Search for consecutive divisors of n! both above √(n!/2).
Their coprimality makes their product a divisor, and no proper divisor
exceeds half the factorial. Conversely a(a+1) < 2a² for a ≥ 2.
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3

def H1 : Prop :=
  ∀ m a : ℕ, 0 < m → a ∣ m → a + 1 ∣ m → m < 2 * a ^ 2 →
    a * (a + 1) = m

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ a : ℕ, a ∣ n.factorial ∧
    a + 1 ∣ n.factorial ∧ n.factorial < 2 * a ^ 2

theorem consecutive_divisors : H1 := by
  intro m a ha h₁ h₂ hbound
  have hc : Nat.Coprime a (a + 1) := by simp
  have hd := hc.mul_dvd_of_dvd_of_dvd h₁ h₂
  have hle := Nat.le_of_dvd ha hd
  by_contra hne
  have hsmall : a * (a + 1) < m := by omega
  have hlarge := Nat.le_of_dvd (Nat.sub_pos_of_lt hsmall)
    (Nat.dvd_sub hd (dvd_refl (a * (a + 1))))
  have htwice : m < 2 * (a * (a + 1)) := by nlinarith
  omega

theorem main : H1 → H2 →
    OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H2 := by
  intro h₁ h₂ N
  obtain ⟨n, hn, a, hd, he, hb⟩ := h₂ N
  refine ⟨n, hn, 2 * a + 1, ?_⟩
  rw [← h₁ n.factorial a (Nat.factorial_pos n) hd he hb]
  ring

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R3
