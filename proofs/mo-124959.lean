import OMAStatements.S_mo_124959
import Mathlib

open Polynomial
namespace OMA.S_mo_124959

private abbrev red := Int.castRingHom (ZMod 2)

private lemma reduced (a : pullback) : a.val.1.map red = C a.val.2 := a.property

private noncomputable def chain (n : ℕ) : Ideal pullback where
  carrier := {x | ∃ q : Polynomial ℤ, x.val.1 = C 2 * q ∧ (q.map red).natDegree ≤ n}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨q,hq,dq⟩ ⟨r,hr,dr⟩
    refine ⟨q+r, ?_, ?_⟩
    · change x.val.1 + y.val.1 = _
      rw [hq, hr, mul_add]
    · rw [Polynomial.map_add]
      exact (natDegree_add_le ..).trans (max_le dq dr)
  smul_mem' := by
    rintro a x ⟨q,hq,dq⟩
    refine ⟨a.val.1*q, ?_, ?_⟩
    · change a.val.1 * x.val.1 = _
      rw [hq]; ring
    · rw [Polynomial.map_mul, reduced]
      exact (natDegree_C_mul_le ..).trans dq

private noncomputable def chainMap : ℕ →o Ideal pullback where
  toFun := chain
  monotone' := by
    rintro i j hij x ⟨q,hq,dq⟩
    exact ⟨q,hq,dq.trans hij⟩

private noncomputable def elt (n : ℕ) : pullback := ⟨(C 2 * X^n, 0), by
  change (C (2:ℤ) * X^n).map red = C 0
  simp [red]
  simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)⟩

end OMA.S_mo_124959
open OMA.S_mo_124959

theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro h
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr h chainMap
  have hm : elt (n+1) ∈ chainMap (n+1) := ⟨X^(n+1),rfl,by simp⟩
  rw [← hn (n+1) (by omega)] at hm
  obtain ⟨q,hq,dq⟩ := hm
  change C (2:ℤ) * X^(n+1) = C 2 * q at hq
  have he : X^(n+1) = q := mul_left_cancel₀ (by simp : C (2:ℤ) ≠ 0) hq
  rw [← he] at dq
  simp at dq
