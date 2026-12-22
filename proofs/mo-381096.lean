import OMAStatements.S_mo_381096
import Mathlib
open OMA.S_mo_381096 OMA.S_mo_381096.Expr
private def liftA {n} (a : Fin n → Bool) (i : Fin n) : ℝ := if a i then 1 else 0
private theorem rowOK {n} (a : Fin n → Bool) (c : Clause n) : 0 ≤ val (liftA a) (row c) ↔ sat a c := by
  have (l : Lit n) : val (liftA a) (term l) = if holds a l then 1 else 0 := by
    rcases l with ⟨s,i⟩
    cases s <;> cases h : a i <;> simp [holds, term, val, liftA, h]
  simp only [row, val, this, sat]
  split_ifs <;> norm_num [*]

theorem OMA.solution : type_of% @OMA.S_mo_381096.main := by
  classical
  intro n F
  refine ⟨by simp [reduce, two_mul, Nat.add_assoc], fun ⟨a,ha⟩ => ⟨liftA a, fun p hp => ?_⟩, fun ⟨x,hx⟩ => ?_⟩
  · simp only [reduce, List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨i,-,rfl⟩ | ⟨i,-,rfl⟩) | ⟨c,hc,rfl⟩)
    iterate 2 cases h : a i <;> simp [bit,val,liftA,h]
    exact (rowOK a c).2 (ha c hc)
  let a i := decide (x i = 1)
  have he : liftA a = x := funext fun i => by
    have h := hx (bit i) (by simp [reduce])
    have k := hx (sub (num 0) (bit i)) (by simp [reduce])
    simp [bit,val] at h k
    simp only [liftA, a, decide_eq_true_eq]
    split_ifs with hh
    · exact hh.symm
    · exact ((mul_eq_zero.1 (by linarith : x i * (1 - x i) = 0)).resolve_right fun h => hh (by linarith)).symm
  refine ⟨a, fun c hc => (rowOK a c).1 ?_⟩
  rw [he]
  exact hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
