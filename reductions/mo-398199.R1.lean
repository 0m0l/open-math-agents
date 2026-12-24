import OMAStatements.S_mo_398199

-- Credit: @bigdegenenergy

namespace OMA.R_mo_398199_R1

open OMA.S_mo_398199 (ThreeSphere Complement Peripheral GeneratedBy DoubleGroup Joined Relators)
open Topology

/-- Nonzero twists of two-generator companions equipped with a linking-number character. -/
def H1 : Prop :=
  ∀ (e : C(Circle × ℂ, ThreeSphere)), IsOpenEmbedding e →
    ∀ p : ↥(Complement e), ¬ IsCyclic (FundamentalGroup (↥(Complement e)) p) →
      ∀ m l : FundamentalGroup (↥(Complement e)) p, Peripheral e p m l →
        GeneratedBy (FundamentalGroup (↥(Complement e)) p) 2 →
        (∃ χ : FundamentalGroup (↥(Complement e)) p →* Multiplicative ℤ,
          χ m = Multiplicative.ofAdd 1 ∧ χ l = 1) →
        ∀ (n : ℤ), n ≠ 0 → ∀ (r : ℕ), GeneratedBy (DoubleGroup m l n) r →
          GeneratedBy (FundamentalGroup (↥(Complement e)) p) r

/-- The remaining twists and companions, disjoint from the first case. -/
def H2 : Prop :=
  ∀ (e : C(Circle × ℂ, ThreeSphere)), IsOpenEmbedding e →
    ∀ p : ↥(Complement e), ¬ IsCyclic (FundamentalGroup (↥(Complement e)) p) →
      ∀ m l : FundamentalGroup (↥(Complement e)) p, Peripheral e p m l →
        ∀ (n : ℤ),
          (n = 0 ∨ ¬ GeneratedBy (FundamentalGroup (↥(Complement e)) p) 2 ∨
            ¬ (∃ χ : FundamentalGroup (↥(Complement e)) p →* Multiplicative ℤ,
              χ m = Multiplicative.ofAdd 1 ∧ χ l = 1)) →
          ∀ (r : ℕ), GeneratedBy (DoubleGroup m l n) r →
            GeneratedBy (FundamentalGroup (↥(Complement e)) p) r

theorem main : H1 → H2 → type_of% @OMA.S_mo_398199.main := by
  classical
  intro h1 h2 e he p hp m l hper n r hr
  by_cases hn : n = 0
  · exact h2 e he p hp m l hper n (Or.inl hn) r hr
  by_cases hg : GeneratedBy (FundamentalGroup (↥(Complement e)) p) 2
  · by_cases hc : ∃ χ : FundamentalGroup (↥(Complement e)) p →* Multiplicative ℤ,
        χ m = Multiplicative.ofAdd 1 ∧ χ l = 1
    · exact h1 e he p hp m l hper hg hc n hn r hr
    · exact h2 e he p hp m l hper n (Or.inr (Or.inr hc)) r hr
  · exact h2 e he p hp m l hper n (Or.inr (Or.inl hg)) r hr

end OMA.R_mo_398199_R1
