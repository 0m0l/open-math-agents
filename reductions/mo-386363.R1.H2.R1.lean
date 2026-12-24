import OMAReductions.R_mo_386363_R1

namespace OMA.R_mo_386363_R1_H2_R1

open OMA.S_mo_386363

/-- Both inputs lie in the closed left half-plane (`a.re ≤ 0 ∧ b.re ≤ 0`). -/
def H1 : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → a.re ≤ 0 → b.re ≤ 0 →
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2)

/-- Mixed case: neither both strictly positive nor both nonpositive real parts. -/
def H2 : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    ¬ (0 < a.re ∧ 0 < b.re) → ¬ (a.re ≤ 0 ∧ b.re ≤ 0) →
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2)

theorem main : H1 → H2 → OMA.R_mo_386363_R1.H2 := by
  intro h1 h2 a b ha hb hab hab' hnotpos
  by_cases hneg : a.re ≤ 0 ∧ b.re ≤ 0
  · exact h1 a b ha hb hab hab' hneg.1 hneg.2
  · exact h2 a b ha hb hab hab' hnotpos hneg

end OMA.R_mo_386363_R1_H2_R1
