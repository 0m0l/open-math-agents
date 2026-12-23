import OMAReductions.R_mo_468040_R2

-- Credit: @dzako. Joint work by Codex and Antigravity.
-- Split the finite tripartite calculation into three exact small values,
-- the exceptional size 72, and a reduction by congruences to these data.

namespace OMA.R_mo_468040_R2_H2_R1

def H1 : Prop :=
  let c := fun n : ℕ =>
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite 3 n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => n)
  c 2 = 6 ∧ c 4 = 99630 ∧ c 6 = 143934466326000

def H2 : Prop :=
  (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite 3 72)).coeff
    (Finsupp.equivFunOnFinite.symm fun _ => 72) ≠ 0

def H3 : Prop :=
  let c := fun n : ℕ =>
    (OMA.S_mo_468040.graphPolynomial (OMA.S_mo_468040.completeMultipartite 3 n)).coeff
      (Finsupp.equivFunOnFinite.symm fun _ => n)
  c 2 = 6 → c 4 = 99630 → c 6 = 143934466326000 → c 72 ≠ 0 →
    ∀ n : ℕ, 8 ≤ n → n < 100 → Even n → c n ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_mo_468040_R2.H2 := by
  intro small exceptional transfer n low high he
  rw [show (3 - 1) * n / 2 = n by omega]
  rcases small with ⟨h2,h4,h6⟩
  rcases lt_or_ge n 8 with h|h
  · obtain rfl|rfl : n = 4 ∨ n = 6 := by obtain ⟨j,hj⟩ := he; omega
    · exact ne_of_eq_of_ne h4 (by norm_num)
    · exact ne_of_eq_of_ne h6 (by norm_num)
  exact transfer h2 h4 h6 exceptional n h high he

end OMA.R_mo_468040_R2_H2_R1
