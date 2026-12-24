import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1

/-!
Split tail 1000 < n at n = 1300.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 1000 < n → n ≤ 1300 → (p - 1) * padicValInt p (OeisA105751.a n) ≤ n + (p - 1) * (Nat.log p (n + 1) + 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n : ℕ, 1300 < n → (p - 1) * padicValInt p (OeisA105751.a n) ≤ n + (p - 1) * (Nat.log p (n + 1) + 1)

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 p hp hmod n hn
  by_cases hle : n ≤ 1300
  · exact h1 p hp hmod n hn hle
  · exact h2 p hp hmod n (by omega)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H2_R1
