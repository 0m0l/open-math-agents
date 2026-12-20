import OMAStatements.S_mo_428490

namespace OMA.R_mo_428490_R1

open OMA.S_mo_428490 (V N S idx test)
open Function

-- Credit: @bigdegenenergy

/-- The four soundness implications for the ten odd prime exponents up to 31. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 31 →
    (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
    (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) ∧
    (test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime) ∧
    (test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime)

/-- The remaining soundness implications, for prime exponents above 31. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p →
    (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
    (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) ∧
    (test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime) ∧
    (test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime)

section

private theorem v_modEq {n x y : ℤ} (h : x ≡ y [ZMOD n]) (k : ℕ) :
    V k x ≡ V k y [ZMOD n] := by
  induction k using Nat.twoStepInduction with
  | zero => exact Int.ModEq.refl _
  | one => exact h
  | more k hk hk' => exact (h.mul hk').sub hk

/-- Iterating with a remainder at each step computes the original sequence modulo `n`. -/
private theorem iterate_modEq (a s n : ℤ) (i : ℕ) :
    ((fun x => V a.natAbs x % n)^[i] s) ≡ S a s i [ZMOD n] := by
  induction i with
  | zero => exact Int.ModEq.refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply', S]
    exact (Int.mod_modEq _ _).trans (v_modEq ih _)

private theorem reject (a s c m : ℤ) (p : ℕ)
    (h : ¬ (((fun x => V a.natAbs x % N a p)^[p - 1] s) ≡
      V (idx a m) c [ZMOD N a p])) : ¬ test a s c m p :=
  fun ht => h ((iterate_modEq a s (N a p) (p - 1)).trans ht)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The bounded cases are certified by primality or by failure of the modular test. -/
theorem small_exponents : H1 := by
  intro p hp hlo hhi
  interval_cases p <;> norm_num at hp
  all_goals refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro h
      exfalso
      refine reject _ _ _ _ _ ?_ h
      norm_num [N, idx, neg_one_pow_eq_ite, Nat.even_iff] <;> decide
    | intro _
      norm_num [N]

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_428490.main := by
  intro hsmall hlarge p hp hlo
  by_cases h : p ≤ 31
  · exact hsmall p hp hlo h
  · exact hlarge p hp (lt_of_not_ge h)

end OMA.R_mo_428490_R1
