import OMAStatements.S_mo_282457
import Mathlib

private lemma roots {K : Type*} [Field K] (a b c r : K) (h : 2*a ≠ 0)
    (d : a^2*r^2-(b^2-4*a*c)=0) : ∃ x : K, a*x^2+b*x+c=0 ∧ a*(x+r)^2+b*(x+r)+c=0 := by
  let x := (-b-a*r)/(2*a)
  have e : x*(2*a) = -b-a*r := div_mul_cancel₀ _ h
  refine ⟨x, ?_, ?_⟩ <;> apply (mul_left_inj' (pow_ne_zero 2 h)).mp <;> rw [zero_mul]
  · linear_combination a*d + a*(2*a*x+b-a*r)*e
  · linear_combination a*d + a*(2*a*x+b+3*a*r)*e

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ h6 hd
  letI : Fact p.Prime := ⟨hp⟩
  have h : (2:ZMod p)*a ≠ 0 := by
    intro hh
    apply h6
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination 3*hh
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at d
  obtain ⟨x,hx,hy⟩ := roots (K := ZMod p) a b c r h d
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
  refine ⟨n, ?_, ?_⟩ <;> apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <;> push_cast <;> rw [hn] <;> assumption
