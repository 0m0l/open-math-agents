import OMAStatements.S_mo_490371
import Mathlib
namespace OMA_H_O
open Polynomial OMA.S_mo_490371
theorem key {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] (a q : E)
    (h : a ^ 2 ≤ 4 * q) : Irreducible (frob a q) ↔ a ^ 2 < 4 * q := by
  constructor
  · intro hi
    refine lt_of_le_of_ne h fun he => ?_
    have hq : q = (a/2) * (a/2) := by linarith [he, show (a/2)*(a/2) = a^2/4 by ring]
    have ha : a = a/2 + a/2 := by ring
    have hf : frob a q = (X - C (a/2)) * (X - C (a/2)) := by
      have h1 : (C a : E[X]) = C (a/2) + C (a/2) := by rw [← C_add, ← ha]
      have h2 : (C q : E[X]) = C (a/2) * C (a/2) := by rw [← C_mul, ← hq]
      unfold frob
      rw [h1, h2]; ring
    rcases hi.isUnit_or_isUnit hf with hu | hu <;> exact not_isUnit_X_sub_C _ hu
  · intro hl
    have hd : (frob a q).natDegree = 2 := by unfold frob; compute_degree!
    have hm : (frob a q).Monic := by unfold frob; monicity!
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    have hr := (mem_roots'.1 hx).2
    simp only [frob, IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hr
    nlinarith [sq_nonneg (2 * x - a)]
end OMA_H_O
theorem OMA.solution : type_of% @OMA.S_mo_490371.main := by
  intro E V _ _ _ a q h
  refine ⟨fun v => OMA_H_O.key _ _ (h v), ?_⟩
  rintro ⟨v, hv⟩
  refine ⟨v, (OMA_H_O.key _ _ (h v)).2 (lt_of_le_of_ne (h v) fun he => hv ⟨a v / 2, ?_⟩)⟩
  linarith [he, show (a v/2)*(a v/2) = a v^2/4 by ring]
