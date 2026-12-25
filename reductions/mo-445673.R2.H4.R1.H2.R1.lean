import OMAReductions.R_mo_445673_R2_H4_R1

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_mo_445673_R2_H4_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → X ∣ OMA.S_mo_445673.f n → Irreducible (OMA.S_mo_445673.f n /ₘ X) →
    Nat.card (OMA.S_mo_445673.f n /ₘ X).Gal =
      (OMA.S_mo_445673.f n /ₘ X).natDegree.factorial

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → X ∣ OMA.S_mo_445673.f n → Irreducible (OMA.S_mo_445673.f n /ₘ X) →
    Nat.card (OMA.S_mo_445673.f n /ₘ X).Gal =
      (OMA.S_mo_445673.f n /ₘ X).natDegree.factorial

theorem main : H1 → H2 → OMA.R_mo_445673_R2_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_445673_R2_H4_R1_H2_R1
