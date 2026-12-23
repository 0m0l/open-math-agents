import OMAStatements.S_mse_1803721
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mse_1803721_R3

/-- Prime solutions of the squared-divisibility condition must equal three. -/
def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ^ 2 ∣ 3 ^ p + 2 ^ p + 1 → p = 3

/-- Open remainder: no composite natural number satisfies the condition. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Nat.Prime n → ¬ (n ^ 2 ∣ 3 ^ n + 2 ^ n + 1)

/-- Fermat's little theorem gives `p ∣ 6`; squared divisibility excludes `p = 2`. -/
theorem prime_case : H1 := by
  intro p hp hsq
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_sq : p ∣ p ^ 2 := by
    rw [pow_two]
    exact ⟨p, rfl⟩
  have hzero : ((↑(3 ^ p + 2 ^ p + 1 : ℕ)) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (hp_sq.trans hsq)
  push_cast at hzero
  rw [ZMod.pow_card (3 : ZMod p), ZMod.pow_card (2 : ZMod p)] at hzero
  have h6 : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).1 (by
    norm_num at hzero ⊢
    exact hzero)
  have h23 : p ∣ 2 * 3 := h6
  rcases hp.dvd_or_dvd h23 with h2 | h3
  · rcases Nat.prime_two.eq_one_or_self_of_dvd p h2 with h | h
    · exact (hp.ne_one h).elim
    · subst p
      norm_num at hsq
  · exact (Nat.prime_three.eq_one_or_self_of_dvd p h3).resolve_left hp.ne_one

-- Every natural number greater than one belongs to exactly one of these cases.
theorem main : H1 → H2 → type_of% @OMA.S_mse_1803721.main := by
  intro hprime hcomposite n hn hdiv
  by_cases hp : Nat.Prime n
  · exact hprime n hp hdiv
  · exact (hcomposite n hn hp hdiv).elim

end OMA.R_mse_1803721_R3
