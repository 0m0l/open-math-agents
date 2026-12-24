import OMAStatements.S_mo_295615
import Mathlib

namespace OMA.MO295615

open OMA.S_mo_295615

open OMA.S_mo_295615

theorem main' : 
    discriminant % 9 = 3 ∧ c4 % 3 ≠ 0 ∧
    psiScaled (-1) = 0 ∧ 3 * discYScaled (-1) = -3 * 80^2 ∧
    (∀ (k : Type) [Field k] [CharP k 3] (x : k), x^3 = 1 ↔ x = 1) ∧
    (∀ a b generic special : Nat, a+1=2 → b=1 →
      generic=3^2 → special=3 → generic ≠ special ∧ b ≠ 3^a)
    := by
  refine ⟨by norm_num [OMA.S_mo_295615.discriminant, OMA.S_mo_295615.b2, OMA.S_mo_295615.b4, OMA.S_mo_295615.b6, OMA.S_mo_295615.b8], by norm_num [OMA.S_mo_295615.c4, OMA.S_mo_295615.b2, OMA.S_mo_295615.b4], by norm_num [OMA.S_mo_295615.psiScaled, OMA.S_mo_295615.b2, OMA.S_mo_295615.b4, OMA.S_mo_295615.b6, OMA.S_mo_295615.b8], by norm_num [OMA.S_mo_295615.discYScaled, OMA.S_mo_295615.b2, OMA.S_mo_295615.b4, OMA.S_mo_295615.b6], ?_, ?_⟩
  · intro k _ _ x
    have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    constructor
    · intro h
      have e : (x - 1) ^ 3 = 0 := by rw [sub_pow_char, h, one_pow, sub_self]
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp e)
    · rintro rfl
      exact one_pow 3
  · intro a b g s ha hb hg hs
    have ha1 : a = 1 := by omega
    subst hb hg hs ha1
    exact ⟨by norm_num, by norm_num⟩

end OMA.MO295615

theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  exact OMA.MO295615.main'
