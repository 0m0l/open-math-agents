import OMAReductions.R_oeis_a308617_R1

-- Reduction oeis-a308617.R1.H2.R1 of step oeis-a308617.R1.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a308617_R1_H2_R1
open Nat Finset OMA.S_oeis_a308617

/-- If a counterexample has at least three members, some member must have a
strictly larger `p`-adic exponent than the seed.  This isolates the case in
which every member has the same dominant prime power `p ^ e`. -/
def H1 : Prop := ∀ p e : ℕ, p.Prime → 2 ≤ e → 8 < p ^ e →
    ∀ i ∈ ((Icc 1 (p ^ e)).lcm id).divisors, i.factorization p = e → a088387 i = p →
    2 < ((Icc (i / 2) (2 * i)).filter (fun x => p ^ e ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬t.Prime)).card →
    ∃ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ^ e ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬t.Prime), e < x.factorization p

/-- Once a strict exponent jump is available, it must force the filtered set
to contain at most the seed and one further member. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 2 ≤ e → 8 < p ^ e →
    ∀ i ∈ ((Icc 1 (p ^ e)).lcm id).divisors, i.factorization p = e → a088387 i = p →
    (∃ x ∈ (Icc (i / 2) (2 * i)).filter (fun x => p ^ e ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬t.Prime), e < x.factorization p) →
    ((Icc (i / 2) (2 * i)).filter (fun x => p ^ e ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬t.Prime)).card ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1.H2 := by
  intro equalPower powerJump p e pp he hd i hi hfactor hlabel
  by_contra! hcard
  obtain ⟨x, hx, hex⟩ := equalPower p e pp he hd i hi hfactor hlabel hcard
  exact (not_le_of_gt hcard) (powerJump p e pp he hd i hi hfactor hlabel ⟨x, hx, hex⟩)

end OMA.R_oeis_a308617_R1_H2_R1
