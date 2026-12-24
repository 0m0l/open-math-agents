import OMAReductions.R_mo_398199_R1

namespace OMA.R_mo_398199_R1_H2_R1

open OMA.S_mo_398199 (ThreeSphere Complement Peripheral GeneratedBy DoubleGroup)
open Topology

/-- Untwisted double case (`n = 0`). -/
def H1 : Prop :=
  ∀ (e : C(Circle × ℂ, ThreeSphere)), IsOpenEmbedding e →
    ∀ p : ↥(Complement e), ¬ IsCyclic (FundamentalGroup (↥(Complement e)) p) →
      ∀ m l : FundamentalGroup (↥(Complement e)) p, Peripheral e p m l →
        ∀ (r : ℕ), GeneratedBy (DoubleGroup m l 0) r →
          GeneratedBy (FundamentalGroup (↥(Complement e)) p) r

/-- Twisted double case (`n ≠ 0`) without the two-generator or linking-character hypothesis. -/
def H2 : Prop :=
  ∀ (e : C(Circle × ℂ, ThreeSphere)), IsOpenEmbedding e →
    ∀ p : ↥(Complement e), ¬ IsCyclic (FundamentalGroup (↥(Complement e)) p) →
      ∀ m l : FundamentalGroup (↥(Complement e)) p, Peripheral e p m l →
        ∀ (n : ℤ), n ≠ 0 →
          (¬ GeneratedBy (FundamentalGroup (↥(Complement e)) p) 2 ∨
            ¬ (∃ χ : FundamentalGroup (↥(Complement e)) p →* Multiplicative ℤ,
              χ m = Multiplicative.ofAdd 1 ∧ χ l = 1)) →
          ∀ (r : ℕ), GeneratedBy (DoubleGroup m l n) r →
            GeneratedBy (FundamentalGroup (↥(Complement e)) p) r

theorem main : H1 → H2 → OMA.R_mo_398199_R1.H2 := by
  intro h1 h2 e he p hp m l hper n hcond r hr
  by_cases hn : n = 0
  · subst hn
    exact h1 e he p hp m l hper r hr
  · exact h2 e he p hp m l hper n hn (hcond.resolve_left hn) r hr

end OMA.R_mo_398199_R1_H2_R1
