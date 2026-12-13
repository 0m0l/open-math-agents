import OMAStatements.S_mo_504267
import Mathlib

open Polynomial

theorem OMA.key (p : ℕ) [Fact p.Prime] :
    Irreducible (X ^ 2 + 1 : (ZMod p)[X]) ↔ p % 4 = 3 := by
  have hm : (X ^ 2 + 1 : (ZMod p)[X]).Monic := by monicity!
  have hd : (X ^ 2 + 1 : (ZMod p)[X]).natDegree = 2 := by
    simpa using natDegree_X_pow_add_C (n := 2) (r := (1 : ZMod p))
  have hne : (X ^ 2 + 1 : (ZMod p)[X]) ≠ 0 := hm.ne_zero
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [← not_iff_not]
  show _ ↔ p % 4 ≠ 3
  rw [← ZMod.exists_sq_eq_neg_one_iff (p := p)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  push_neg
  simp only [mem_roots hne, IsRoot, eval_add, eval_pow, eval_X, eval_one]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by linear_combination -hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by linear_combination -hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  constructor
  · refine (Nat.infinite_setOf_prime_modEq_one (k := 4) (by norm_num)).mono ?_
    rintro p ⟨hp, hmod⟩
    have := Fact.mk hp
    refine ⟨hp, ?_⟩
    rw [OMA.key]
    have : p % 4 = 1 := hmod
    omega
  · refine (Nat.infinite_setOf_prime_and_eq_mod (q := 4) (a := (3 : ZMod 4)) (by decide)).mono ?_
    rintro p ⟨hp, hmod⟩
    have := Fact.mk hp
    refine ⟨hp, ?_⟩
    rw [OMA.key]
    have h := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at h
    exact h
