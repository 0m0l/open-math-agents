import OMAStatements.S_mo_470358
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Credit: @bigdegenenergy -/

namespace OMA.R_mo_470358_R1

open Filter Topology
open OMA.S_mo_470358 (representations correlation)

/-- If the progression forces one of the two inputs to be 3 modulo 4,
its shifted convolution vanishes at every cutoff. -/
def H1 : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ a : Fin q,
    4 ∣ q → (a.val % 4 = 2 ∨ a.val % 4 = 3) →
      ∀ X : ℕ, correlation q a.val X = 0

/-- The remaining progressions, for which the normalized sum needs a limit. -/
def H2 : Prop :=
  ∀ (q : ℕ), 0 < q → ∀ a : Fin q,
    (¬ 4 ∣ q ∨ a.val % 4 = 0 ∨ a.val % 4 = 1) → ∃ c : ℝ,
      Tendsto (fun X : ℕ => (correlation q a.val X : ℝ) / (X : ℝ)) atTop (𝓝 c)

private lemma square_mod_four (z : ℤ) : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
  have hlo := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod z z 4]
  rcases hz with h | h | h | h <;> norm_num [h]

private lemma representations_eq_zero_of_mod_four (n : ℕ) (hn : n % 4 = 3) :
    representations n = 0 := by
  have hn' : (n : ℤ) % 4 = 3 := by exact_mod_cast hn
  unfold representations
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨⟨x, y⟩, hxy⟩
  have hsum := congrArg (fun z : ℤ => z % 4) hxy
  change (x ^ 2 + y ^ 2) % 4 = (n : ℤ) % 4 at hsum
  rw [Int.add_emod, hn'] at hsum
  rcases square_mod_four x with hx | hx <;>
    rcases square_mod_four y with hy | hy <;> norm_num [hx, hy] at hsum

/-- The modulo-four obstruction proves the first hypothesis unconditionally. -/
theorem prove_H1 : H1 := by
  intro q _ a hq ha X
  unfold correlation
  apply Finset.sum_eq_zero
  intro n hn
  have hnq : n % q = a.val := (Finset.mem_filter.mp hn).2
  have heq : n ≡ a.val [MOD q] := hnq.trans (Nat.mod_eq_of_lt a.isLt).symm
  have hn4 : n % 4 = a.val % 4 := heq.of_dvd hq
  rcases ha with ha | ha
  · have hs : (n + 1) % 4 = 3 := by omega
    rw [representations_eq_zero_of_mod_four _ hs, mul_zero]
  · rw [representations_eq_zero_of_mod_four _ (hn4.trans ha), zero_mul]

theorem main : H1 → H2 → type_of% @OMA.S_mo_470358.main := by
  intro h1 h2 q hq a
  by_cases hd : 4 ∣ q
  · by_cases ha : a.val % 4 = 2 ∨ a.val % 4 = 3
    · have hz : ∀ X : ℕ, correlation q a.val X = 0 := h1 q hq a hd ha
      refine ⟨0, ?_⟩
      simp only [hz, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · have hl : a.val % 4 = 0 ∨ a.val % 4 = 1 := by omega
      exact h2 q hq a (Or.inr hl)
  · exact h2 q hq a (Or.inl hd)

end OMA.R_mo_470358_R1
