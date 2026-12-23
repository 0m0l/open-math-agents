import OMAStatements.S_oeis_a083137

open Nat OMA.S_oeis_a083137

noncomputable def a : ℕ → ℕ
  | 0 => 1
  | n+1 => sInf {p | palindrome p ∧ ∀ i ≤ n, a i < p ∧ p.Coprime (a i)}

theorem OMA.solution : type_of% @OMA.S_oeis_a083137.main := by
  have q n (h : ∀ i ≤ n, 0 < a i ∧ a i ≤ a n) : IsLeast {p | eligible a n p} (a (n+1)) := by
    rw [a]
    refine isLeast_csInf ⟨1+10^(a n)!, ?_, fun i j => ⟨?_, coprime_of_dvd fun p r u v => ?_⟩⟩
    · have d k := digits_base_pow_mul (b:=10) (k:=k) (m:=1)
      cases (a n)! <;> simp_all [palindrome, _root_.pow_succ', digits_add, -digits_of_two_le_of_pos]
    · grind [self_le_factorial, Nat.lt_pow_self]
    · have := Fact.mk r
      have ⟨c, t⟩ := dvd_factorial (Nat.sub_pos_of_lt r.one_lt) (by grind [le_of_dvd (h i j).1 v] : p-1 ≤ a n)
      have := (ZMod.natCast_eq_zero_iff _ _).2 u
      by_cases z : (10 : ZMod p) = 0 <;> grind [pow_mul, ZMod.pow_card_sub_one_eq_one, one_pow, zero_pow, factorial_ne_zero]
  exact ⟨a, a.eq_1, fun n => q n (by induction n with grind [IsLeast, eligible, a.eq_1])⟩
