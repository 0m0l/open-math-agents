import OMAReductions.R_oeis_a332786_R1_H2_R2

/-!
Split tail 1 < m at m = 300.
-/

namespace OMA.R_oeis_a332786_R1_H2_R2_H2_R1

open OMA.S_oeis_a332786

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 300 → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → (∀ p J : ℕ, p.Prime → p ∣ m → p^J < m → 3*p^J < m) → ¬ ((m : ℤ)^2 ∣ a m)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ m.Prime → ¬ 2 ∣ m → ¬ 3 ∣ m → (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → (∀ p J : ℕ, p.Prime → p ∣ m → p^J < m → 3*p^J < m) → ¬ ((m : ℤ)^2 ∣ a m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1_H2_R2.H2 := by
  intro h1 h2 m hm hnp h2m h3m hpp hall
  by_cases hle : m ≤ 300
  · exact h1 m hm hle hnp h2m h3m hpp hall
  · exact h2 m (by omega) hnp h2m h3m hpp hall

end OMA.R_oeis_a332786_R1_H2_R2_H2_R1
