import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1

-- Reduction Erdos288.erdos_288.variants.i2_card_eq_1.R1.H2.R1 of step Erdos288.erdos_288.variants.i2_card_eq_1.R1.H2
-- Credit: @prenjith

/-!
Split the endpoint finiteness question by the size of the left endpoint `a` relative to `b`.

* H1, the short regime `b < 2a`: here the interval sum is below `3/4`, so the condition forces
  `S = 1 - 1/den S` with `den S ≤ 4`, while a 2-adic argument (one element of the interval carries
  the largest power of two) forces `8 ∣ den S` as soon as the interval is long. This regime has only
  finitely many solutions, and is proved in the companion step.
* H2, the long regime `2a ≤ b`: this is where every prime in `(b/2, b]` divides the denominator,
  and it carries the open difficulty of the problem.
-/

namespace OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1

/-- Finitely many solutions with `b < 2a`. -/
def H1 : Prop :=
  Set.Finite {I : ℕ+ × ℕ+ | I.1 ≤ I.2 ∧ I.2 < 2 * I.1 ∧
    let r := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
    (r.den : ℤ) ∣ r.num + 1}

/-- Finitely many solutions with `2a ≤ b` (the open regime). -/
def H2 : Prop :=
  Set.Finite {I : ℕ+ × ℕ+ | I.1 ≤ I.2 ∧ 2 * I.1 ≤ I.2 ∧
    let r := ∑ i ∈ Set.Icc I.1 I.2, (i⁻¹ : ℚ)
    (r.den : ℤ) ∣ r.num + 1}

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro I ⟨hle, hd⟩
  rcases lt_or_ge I.2 (2 * I.1) with h | h
  · exact Or.inl ⟨hle, h, hd⟩
  · exact Or.inr ⟨hle, h, hd⟩

end OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1_H2_R1
