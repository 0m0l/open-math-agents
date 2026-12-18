import OMAStatements.S_mo_288338
import Mathlib

-- Problem: mo-288338
-- Upstream: https://mathoverflow.net/questions/288338
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_288338
namespace OMA.Aux_mo_288338

theorem prod4 (x y : Fin 4 → Bool) :
    extMul (rybaMul d8System d8DirectLam) x y = fun _ => d8System.form.B x y := by
  have ht : rybaMul d8System d8DirectLam =
      fun i j => fun _ : Fin 4 => decide (i.val % 2 ≠ j.val % 2) := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  rw [ht]
  funext k
  have h : ∀ (k : Fin 4) (a b c d e f g h : Bool),
      extMul (fun i j => fun _ : Fin 4 => decide (i.val % 2 ≠ j.val % 2))
        ![a,b,c,d] ![e,f,g,h] k = d8System.form.B ![a,b,c,d] ![e,f,g,h] := by
    decide +kernel
  have rep (v : Fin 4 → Bool) : v = ![v 0,v 1,v 2,v 3] := by
    funext i
    fin_cases i <;> rfl
  rw [rep x, rep y]
  exact h k _ _ _ _ _ _ _ _
theorem prod3 (x y : Fin 3 → Bool) :
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y = fun _ => s3System.form.B x y := by
  have ht : rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)) =
      fun i j => fun _ : Fin 3 => decide (i ≠ j) := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  rw [ht]
  funext k
  have h : ∀ (k : Fin 3) (a b c e f g : Bool),
      extMul (fun i j => fun _ : Fin 3 => decide (i ≠ j))
        ![a,b,c] ![e,f,g] k = s3System.form.B ![a,b,c] ![e,f,g] := by
    decide +kernel
  have rep (v : Fin 3 → Bool) : v = ![v 0,v 1,v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [rep x, rep y]
  exact h k _ _ _ _ _ _

theorem az (V : F2Space) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem cancel (V : F2Space) (x y : V.Carrier) :
    V.add x y = V.zero ↔ y = x := by
  constructor
  · intro h
    simpa only [← V.add_assoc, V.add_self, V.zero_add, az] using congrArg (V.add x) h
  · rintro rfl
    exact V.add_self _

theorem cross (V : F2Space) (a b c d : V.Carrier) :
    V.add a b = V.add c d ↔ V.add b d = V.add a c := by
  have : Std.Associative V.add := ⟨V.add_assoc⟩
  have : Std.Commutative V.add := ⟨V.add_comm⟩
  rw [← cancel V (V.add c d), ← cancel V (V.add a c)]
  apply iff_of_eq
  congr 1
  ac_rfl

end OMA.Aux_mo_288338
open OMA.Aux_mo_288338

theorem OMA.solution : type_of% @OMA.S_mo_288338.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V I S l t
    rw [rybaMul, S.axis_fixed, V.add_self, V.zero_add, cancel]
  · intro V I S l t u
    have : Std.Associative V.add := ⟨V.add_assoc⟩
    have : Std.Commutative V.add := ⟨V.add_comm⟩
    rw [rybaMul, rybaMul, cross, S.form.symm (S.axis t) (S.axis u)]
    cases S.form.B (S.axis u) (S.axis t) <;> simp only [f2Smul, Bool.false_eq_true,
      if_false, if_true, az] <;> apply iff_of_eq <;> congr 1 <;> ac_rfl
  · intro V I S
    apply and_congr
    · simp only [rybaMul, S.axis_fixed, V.add_self, V.zero_add, zeroLam, az]
    · apply forall_congr'
      intro t
      apply forall_congr'
      intro u
      rw [rybaMul, rybaMul, S.form.symm (S.axis u) (S.axis t)]
      cases S.form.B (S.axis t) (S.axis u) <;> simp [zeroLam, f2Smul, az]
      rw [V.add_assoc, V.add_assoc, V.add_comm (S.axis u) (S.axis t), cross,
        V.add_self, eq_comm, cancel, eq_comm]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      erw [prod3, prod3, s3System.form.symm]
    · intro x
      rw [prod3]
      funext i
      dsimp only [s3System, s3Form, f2VecSpace]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl
    · intro t x y
      erw [prod3, prod3, s3System.act_form]
      rfl
    · intro x y z
      rw [prod3, prod3]
      generalize s3System.form.B x y = b
      funext i
      dsimp only [s3System, s3Form, f2VecSpace]
      cases b <;> cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;> rfl
    · intro h
      exact Bool.noConfusion (show true = false from congrFun h 0)
  · constructor
    · refine ⟨0, 1, fun h => ?_⟩
      have hh := congrFun h 3
      exact Bool.noConfusion (show true = false from hh)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      erw [prod4, prod4, d8System.form.symm]
    · intro x
      rw [prod4]
      funext i
      dsimp only [d8System, d8Form, f2VecSpace]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨3, by decide⟩ <;> rfl
    · intro t x y
      erw [prod4, prod4, d8System.act_form]
      rfl
    · intro x y z
      rw [prod4, prod4]
      generalize d8System.form.B x y = b
      funext i
      dsimp only [d8System, d8Form, f2VecSpace]
      cases b <;> cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;> cases z ⟨3, by decide⟩ <;> rfl
    · intro h
      exact Bool.noConfusion (show true = false from congrFun h 0)
