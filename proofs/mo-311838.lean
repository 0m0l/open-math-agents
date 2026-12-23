import OMAStatements.S_mo_311838

/-!
Proof of mo-311838. The characteristic polynomial of `[[0, a], [b, 0]]` is `X² - C (a b)`, and
by `Polynomial.X_pow_sub_C_separable_iff` (for `a b ≠ 0`) it is separable iff `2 ≠ 0`.
For the converse take `a = b = 1`.
-/

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_311838.main := fun k _ => by
  have L {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
      (!![0, a; b, 0]).charpoly.Separable ↔ (2 : k) ≠ 0 := by
    simpa [charpoly_fin_two, sub_eq_add_neg, ha, hb] using X_pow_sub_C_separable_iff (x := a * b) two_pos
  have o : (1 : k) ≠ 0 := one_ne_zero
  exact ⟨fun ⟨a, b, ha, hb, hs⟩ => (L ha hb).1 hs, fun h => ⟨1, 1, o, o, (L o o).2 h⟩⟩
