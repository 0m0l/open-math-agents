import OMAReductions.R_mo_322271_R2

namespace OMA.R_mo_322271_R2_H2_R1

open OMA.S_mo_322271 (Rep)

/-- Odd residue class `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, (¬ ∃ k t : ℕ, k % 2 = 1 ∧ n = 25 * k ^ 2 + (12 * k + 26 * t) ^ 2) →
    n % 4 = 1 →
    (14617 < n → Rep n (fun x₁ _ _ => x₁ % 2 = n % 2)) ∧
    (15618 < n → Rep n (fun _ x₂ _ => x₂ % 2 = n % 2)) ∧
    (25582 < n → Rep n (fun _ _ x₃ => x₃ % 2 = n % 2))

/-- Even residue class `n ≡ 2 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 2 →
    (14617 < n → Rep n (fun x₁ _ _ => x₁ % 2 = n % 2)) ∧
    (15618 < n → Rep n (fun _ x₂ _ => x₂ % 2 = n % 2)) ∧
    (25582 < n → Rep n (fun _ _ x₃ => x₃ % 2 = n % 2))

theorem main : H1 → H2 → OMA.R_mo_322271_R2.H2 := by
  intro h1 h2 n hnot hmod
  rcases hmod with hm1 | hm2
  · exact h1 n hnot hm1
  · exact h2 n hm2

end OMA.R_mo_322271_R2_H2_R1
