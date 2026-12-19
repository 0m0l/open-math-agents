import OMAStatements.S_mo_495186
import Mathlib

open OMA.S_mo_495186

-- Write c = b + k + 1; for each a ≤ 6 and k < a, the cast-pushed equation is ruled out by omega
-- (nonlinear terms as atoms), except two cases where b < 30 by nlinarith and b is enumerated.
theorem OMA.solution : type_of% @OMA.S_mo_495186.main := by
  have H : ∀ a b c, Good a b c → a ≤ 6 → a = 6 ∧ b = 25 ∧ c = 29 := by
    rintro a b c ⟨-, -, -, _, _, h⟩ _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show b < c by nlinarith)
    have : k < a := by omega
    interval_cases a <;> interval_cases k <;> push_cast at h <;> ring_nf at h <;> first | omega | (have : b < 30 := by nlinarith); interval_cases b <;> omega
  exact ⟨by norm_num [Good], fun a b c h => by have := H a b c h; omega, fun b c h => (H 6 b c h le_rfl).2⟩
