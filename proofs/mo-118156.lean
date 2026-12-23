import OMAStatements.S_mo_118156
import Mathlib

namespace EisensteinDescent

private lemma even_pair (a b t : ℤ)
    (h : a ^ 2 - a * b + b ^ 2 = 2 * t) : 2 ∣ a ∧ 2 ∣ b := by
  have test : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
    decide
  have e := congrArg (fun z : ℤ => (z : ZMod 2)) h
  push_cast at e
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul] at e
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using test a b e

end EisensteinDescent

theorem OMA.solution : type_of% @OMA.S_mo_118156.main := by
  intro a b c d
  induction hn : a.natAbs + b.natAbs + c.natAbs + d.natAbs using Nat.strong_induction_on
      generalizing a b c d with
  | h n ih =>
    intro h
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := EisensteinDescent.even_pair a b _ h
    have e : c ^ 2 - c * d + d ^ 2 = 2 * (x ^ 2 - x * y + y ^ 2) := by
      linarith
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := EisensteinDescent.even_pair c d _ e
    have f : x ^ 2 - x * y + y ^ 2 = 2 * (u ^ 2 - u * v + v ^ 2) := by
      linarith
    simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl] at hn
    by_cases hz : n = 0
    · omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ih (x.natAbs + y.natAbs + u.natAbs + v.natAbs) (by omega) x y u v rfl f
    simp
