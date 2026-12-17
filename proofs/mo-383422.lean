import OMAStatements.S_mo_383422
open OMA.S_mo_383422

-- Fibers: star convex at 0 for (0,0); range of a continuous map from Units x C for a=0, from C x C for a nonzero.
theorem OMA.solution : type_of% @OMA.S_mo_383422.main := by
 refine ⟨fun a b => ⟨⟨(1,b,0), by simp [fib,F]⟩, (1,b+1,0), by simp [F]⟩, fun a b hab p hp => by by_contra! h; simp_all [fib,F], fun a b => ?_, ⟨(0,1,0), by simp [fib,F]⟩, fun p hp => by simp [F,fib,hp,mul_comm]⟩
 obtain rfl | ha := eq_or_ne a 0
 · obtain rfl | hb := eq_or_ne b 0
   · exact StarConvex.isPathConnected (a := 0) (fun p hp a t _ _ _ => by simp_all [fib, F]; tauto) (by simp [fib, F])
   · convert isPathConnected_range (f := fun q : ℂˣ × ℂ => (q.1.1, b / q.1 ^ 2, q.2)) (by fun_prop (disch := simp))
     ext ⟨y,w,z⟩; simp [fib,F,Prod.ext_iff]; refine ⟨fun h => ⟨.mk0 y ?_, rfl, ?_⟩, ?_⟩ <;> grind [Units.ne_zero, Units.val_mk0]
 · convert isPathConnected_range (f := fun q : ℂ × ℂ => (q.1, q.2, (b - q.1^2*q.2)/a)) (by fun_prop)
   ext ⟨y,w,z⟩; simp [fib,F,Prod.ext_iff]; grind
