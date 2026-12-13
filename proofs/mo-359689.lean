import OMAStatements.S_mo_359689
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.NormNum

open OMA.S_mo_359689
open Polynomial

namespace OMA.P_mo_359689

theorem eval_unit {k : Type} [Field k] (u : (Polynomial k)ˣ) :
    u.val.eval 1 = u.val.eval 0 ∧ u.val.eval 0 ≠ 0 := by
  obtain ⟨r, hr, heq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← heq]
  simp [hr.ne_zero]

def Matches {k : Type} [Field k] (c : Fin 4 → kˣ) : Prop :=
  ∃ u : Fin 4 → (Polynomial k)ˣ,
    (u 0).val.eval 1 = (c 0 : k) * (u 1).val.eval 0 ∧
    (u 1).val.eval 1 = (c 1 : k) * (u 2).val.eval 0 ∧
    (u 2).val.eval 1 = (c 2 : k) * (u 3).val.eval 0 ∧
    (u 3).val.eval 1 = (c 3 : k) * (u 0).val.eval 0

theorem one_ne_zero_fin : (1 : Fin 4) ≠ 0 := by decide

theorem two_ne_zero_fin : (2 : Fin 4) ≠ 0 := by decide

theorem three_ne_zero_fin : (3 : Fin 4) ≠ 0 := by decide

theorem two_ne_one_fin : (2 : Fin 4) ≠ 1 := by decide

theorem three_ne_one_fin : (3 : Fin 4) ≠ 1 := by decide

theorem three_ne_two_fin : (3 : Fin 4) ≠ 2 := by decide

theorem matches_iff {k : Type} [Field k] (c : Fin 4 → kˣ) :
    Matches c ↔ c 0 * c 1 * c 2 * c 3 = 1 := by
  constructor
  · rintro ⟨u, h0, h1, h2, h3⟩
    rw [(eval_unit (u 0)).1] at h0
    rw [(eval_unit (u 1)).1] at h1
    rw [(eval_unit (u 2)).1] at h2
    rw [(eval_unit (u 3)).1] at h3
    have h : (u 0).val.eval 0 = ((c 0 * c 1 * c 2 * c 3 : kˣ) : k) * (u 0).val.eval 0 := by
      calc
        _ = (c 0 : k) * (u 1).val.eval 0 := h0
        _ = (c 0 : k) * ((c 1 : k) * (u 2).val.eval 0) := by rw [h1]
        _ = (c 0 : k) * ((c 1 : k) * ((c 2 : k) * (u 3).val.eval 0)) := by rw [h2]
        _ = (c 0 : k) * ((c 1 : k) * ((c 2 : k) * ((c 3 : k) * (u 0).val.eval 0))) := by rw [h3]
        _ = _ := by simp only [Units.val_mul, mul_assoc]
    apply Units.ext
    apply mul_right_cancel₀ (eval_unit (u 0)).2
    simpa using h.symm
  · intro hc
    let v : Fin 4 → kˣ := fun i =>
      if i = 0 then 1 else if i = 1 then c 1 * c 2 * c 3 else if i = 2 then c 2 * c 3 else c 3
    have h : (c 0 : k) * ((c 1 : k) * ((c 2 : k) * (c 3 : k))) = 1 := by
      simpa [mul_assoc] using congrArg (fun x : kˣ => (x : k)) hc
    refine ⟨fun i => Units.map C.toMonoidHom (v i), ?_⟩
    simp [v, one_ne_zero_fin, two_ne_zero_fin, three_ne_zero_fin, two_ne_one_fin,
      three_ne_one_fin, three_ne_two_fin, mul_assoc, h]

end OMA.P_mo_359689

open OMA.P_mo_359689

theorem OMA.solution : type_of% @OMA.S_mo_359689.main := by
  refine ⟨fun k _ c => matches_iff c, ?_⟩
  let c : Fin 4 → ℚˣ := fun i => if i = 0 then -1 else 1
  refine ⟨c, fun hm => ?_⟩
  have h := (matches_iff c).mp hm
  have hq := congrArg (fun x : ℚˣ => (x : ℚ)) h
  norm_num [c, one_ne_zero_fin, two_ne_zero_fin, three_ne_zero_fin] at hq
