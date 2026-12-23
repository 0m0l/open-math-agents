import OMAReductions.R_BealConjecture_beal_conjecture_R3

/-! # A genus-two rational-point obstruction in the mixed Beal signatures -/

-- Credit: @papr1ka2
-- Apache-2.0

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3

/-- The only rational abscissa in the indicated 2-adic neighborhood is one. -/
def H1 : Prop := ∀ T V : ℚ,
  V^2 = 300*T^5-600*T^3+540*T^2-180*T+21 →
  (∃ m n : ℤ, Odd n ∧ T = 1 + 4*(m : ℚ)/(n : ℚ)) → T = 1

/-- The untwisted cubic-field factor would give a different abscissa in that neighborhood. -/
def H2 : Prop := ∀ a b n d : ℕ, 0 < a → 0 < b → 0 < d → a.Coprime b →
  n%3 = 2 → ¬5 ∣ n → a^5+b^3 = 2^n*d^15 →
  ∃ T V : ℚ, V^2 = 300*T^5-600*T^3+540*T^2-180*T+21 ∧
    (∃ k l : ℤ, Odd l ∧ T = 1 + 4*(k : ℚ)/(l : ℚ)) ∧ T ≠ 1

/-- The other mixed signatures and the right sides outside the weighted branch. -/
def H3 : Prop := ∀ a b c i j r : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b →
  (i=4 ∨ (i.Prime ∧ Odd i)) → (j=4 ∨ (j.Prime ∧ Odd j)) →
  (r=4 ∨ (r.Prime ∧ Odd r)) → i<j →
  (i=3 → j=5 → ∀ n d : ℕ, 0 < d → n%3=2 → ¬5∣n → c^r ≠ 2^n*d^15) →
  a^i+b^j ≠ c^r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3.H1 := by
  intro disk curve other a b c i j r ha hb hc hab hi hj hr hij eqn
  apply other a b c i j r ha hb hc hab hi hj hr hij _ eqn
  rintro rfl rfl n d hd hn h5 he
  have h : b^5+a^3 = 2^n*d^15 := (Nat.add_comm _ _).trans (eqn.trans he)
  obtain ⟨T,V,hV,near,ne⟩ := curve b a n d hb ha hd hab.symm hn h5 h
  exact ne (disk T V hV near)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3
