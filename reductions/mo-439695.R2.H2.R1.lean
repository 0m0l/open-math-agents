import OMAReductions.R_mo_439695_R2

namespace OMA.R_mo_439695_R2_H2_R1

open OMA.S_mo_439695 (IsReal DividesOnce)

/-- Case with a normal Sylow `p`-subgroup (and no normal Sylow `r`-subgroup). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
    p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
    DividesOnce G p → DividesOnce G q → DividesOnce G r →
    (∃ P : Sylow p G, (P : Subgroup G).Normal) →
    (∀ P : Sylow r G, ¬ (P : Subgroup G).Normal) →
    (∃ a : G, orderOf a = p * q ∧ IsReal a) →
    (∃ b : G, orderOf b = q * r ∧ IsReal b) →
    (∃ c : G, orderOf c = r * p ∧ IsReal c) →
    ∃ g : G, orderOf g = p * q * r

/-- Case with neither a normal Sylow `p`-subgroup nor a normal Sylow `r`-subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (p q r : ℕ),
    p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → p ≠ q → q ≠ r → r ≠ p →
    DividesOnce G p → DividesOnce G q → DividesOnce G r →
    (∀ P : Sylow p G, ¬ (P : Subgroup G).Normal) →
    (∀ P : Sylow r G, ¬ (P : Subgroup G).Normal) →
    (∃ a : G, orderOf a = p * q ∧ IsReal a) →
    (∃ b : G, orderOf b = q * r ∧ IsReal b) →
    (∃ c : G, orderOf c = r * p ∧ IsReal c) →
    ∃ g : G, orderOf g = p * q * r

theorem main : H1 → H2 → OMA.R_mo_439695_R2.H2 := by
  intro h1 h2 G _ _ p q r hp hq hr hop hoq hor hpq hqr hrp hpOnce hqOnce hrOnce hnr ha hb hc
  by_cases hnp : ∃ P : Sylow p G, (P : Subgroup G).Normal
  · exact h1 G p q r hp hq hr hop hoq hor hpq hqr hrp hpOnce hqOnce hrOnce hnp hnr ha hb hc
  · exact h2 G p q r hp hq hr hop hoq hor hpq hqr hrp hpOnce hqOnce hrOnce
      (fun P hP => hnp ⟨P, hP⟩) hnr ha hb hc

end OMA.R_mo_439695_R2_H2_R1
