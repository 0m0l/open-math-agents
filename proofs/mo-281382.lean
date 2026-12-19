import OMAStatements.S_mo_281382
import Mathlib

namespace P281382
open OMA.S_mo_281382

theorem circ (c : ℚ × ℚ) (r2 : ℚ) (B : ℤ) (n : ℕ)
    (hB : ∀ x y : ℤ, ((x:ℚ) - c.1) ^ 2 + ((y:ℚ) - c.2) ^ 2 = r2 →
      -B ≤ x ∧ x ≤ B ∧ -B ≤ y ∧ y ≤ B)
    (hc : ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
      (fun p : ℤ × ℤ => ((p.1:ℚ) - c.1) ^ 2 + ((p.2:ℚ) - c.2) ^ 2 = r2)).card = n) :
    (pts c r2).ncard = n := by
  have : pts c r2 = ↑((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
      (fun p : ℤ × ℤ => ((p.1:ℚ) - c.1) ^ 2 + ((p.2:ℚ) - c.2) ^ 2 = r2)) := by
    ext ⟨x, y⟩
    simp only [pts, Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro h
      obtain ⟨h1, h2, h3, h4⟩ := hB x y h
      exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    · intro h; exact h.2
  rw [this, Set.ncard_coe_finset, hc]

theorem bnd (a b : ℚ) (r2 : ℚ) (B : ℤ) (hB : 0 ≤ (B:ℚ) - |a|) (hr : r2 < ((B:ℚ) + 1 - |a|) ^ 2)
    (x : ℤ) (t : ℚ) (h : ((x:ℚ) - a) ^ 2 + t ^ 2 = r2) : -B ≤ x ∧ x ≤ B := by
  have h1 : ((x:ℚ) - a) ^ 2 < ((B:ℚ) + 1 - |a|) ^ 2 := by nlinarith [sq_nonneg t]
  have ha1 := le_abs_self a
  have ha2 := neg_abs_le a
  constructor
  · by_contra hx
    push Not at hx
    have : (x:ℚ) ≤ -(B:ℚ) - 1 := by
      have : x ≤ -B - 1 := by omega
      exact_mod_cast this
    nlinarith
  · by_contra hx
    push Not at hx
    have : (x:ℚ) ≥ (B:ℚ) + 1 := by
      have : B + 1 ≤ x := by omega
      exact_mod_cast this
    nlinarith

theorem row (c : ℚ × ℚ) (r2 : ℚ) (B : ℤ) (n : ℕ)
    (h1 : 0 ≤ (B:ℚ) - |c.1|) (h2 : r2 < ((B:ℚ) + 1 - |c.1|) ^ 2)
    (h3 : 0 ≤ (B:ℚ) - |c.2|) (h4 : r2 < ((B:ℚ) + 1 - |c.2|) ^ 2)
    (hc : ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
      (fun p : ℤ × ℤ => ((p.1:ℚ) - c.1) ^ 2 + ((p.2:ℚ) - c.2) ^ 2 = r2)).card = n) :
    (pts c r2).ncard = n := by
  refine circ c r2 B n (fun x y h => ?_) hc
  have e1 := bnd c.1 c.2 r2 B h1 h2 x ((y:ℚ) - c.2) h
  have e2 := bnd c.2 c.1 r2 B h3 h4 y ((x:ℚ) - c.1) (by linarith)
  exact ⟨e1.1, e1.2, e2.1, e2.2⟩

end P281382

theorem OMA.solution : type_of% @OMA.S_mo_281382.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact P281382.row _ _ 2 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 7 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 3 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 25 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 3 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 17 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
  · exact P281382.row _ _ 14 _ (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
      (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos]) (by decide +kernel)
