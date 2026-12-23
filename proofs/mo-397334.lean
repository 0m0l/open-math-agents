import OMAStatements.S_mo_397334
import Mathlib
open OMA.S_mo_397334
private theorem bij (a : Sec) (ha : ∀ z, a z ≠ 0) : Function.Bijective (op a) := by
  constructor
  · intro x y h
    ext z
    exact mul_left_cancel₀ (ha z) (DFunLike.congr_fun h z)
  · intro y
    refine ⟨⟨fun z => y z / a z, y.continuous.div a.continuous ha⟩, ?_⟩
    ext z
    change a z * (y z / a z) = y z
    rw [mul_comm, div_mul_cancel₀ _ (ha z)]
private theorem iz (a : Sec) (h : Function.Bijective (op a)) : idx a = 0 := by
  unfold idx
  rw [LinearMap.ker_eq_bot.mpr h.1, LinearMap.range_eq_top.mpr h.2]
  simp [Module.finrank_zero_of_subsingleton]
theorem OMA.solution : type_of% @OMA.S_mo_397334.main := by
  have h := bij 1 (by simp)
  have k := bij coord Circle.coe_ne_zero
  refine ⟨h,k,(iz _ h).trans (iz _ k).symm,?_⟩
  rintro ⟨H, hn,h0,h1⟩
  let f : C(unitInterval × Circle, ℂ) := ⟨fun p => H (p.1,p.2,true), by fun_prop⟩
  have fn (p) : f p ≠ 0 := hn _
  let G : C(unitInterval × Circle, Circle) := ⟨fun p => ⟨f p / (‖f p‖ : ℂ), by
    change dist _ (0 : ℂ) = 1
    simp [dist_zero_right,norm_div,fn]⟩, by
    apply Continuous.subtype_mk
    exact f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) (by intro p; simp [fn])⟩
  have g0 (z : Circle) : G (0,z) = Circle.exp ((ContinuousMap.const Circle (0:ℝ)) z) := by
    apply Subtype.ext
    change H (0,z,true) / (‖H (0,z,true)‖ : ℂ) = ((Circle.exp 0 : Circle) : ℂ)
    simp [h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy G _ g0
  let s (z : Circle) := L (1,z)
  have hs (z) : Circle.exp (s z) = z := by
    have e := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ g0) (1,z)
    change Circle.exp (s z) = G (1,z) at e
    rw [e]; apply Subtype.ext
    change H (1,z,true) / (‖H (1,z,true)‖ : ℂ) = _
    have hz : dist (z:ℂ) 0 = 1 := z.property
    simp only [dist_zero_right] at hz
    simp [h1,hz]
  let c := s (Circle.exp 0)
  have he := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x : ℝ => s (Circle.exp x)) (g₂ := fun x => x+c) (by dsimp [s]; fun_prop) (by fun_prop) (by funext x; change Circle.exp (s (Circle.exp x)) = Circle.exp (x+c); simp [Circle.exp_add,hs,c]) 0 (by simp [c])
  have q := congrFun he (2*Real.pi)
  simp [Circle.exp_two_pi,c] at q
