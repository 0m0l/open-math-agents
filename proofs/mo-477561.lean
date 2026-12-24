import OMAStatements.S_mo_477561
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_477561

theorem OMA.solution : type_of% @OMA.S_mo_477561.main := by
  intro K _ O total S stable a b c d hA
  obtain ⟨ha,hb,hc,hd,u,hu,det⟩ := hA
  have snz (x : K) (hx : x ≠ 0) : S x ≠ 0 := by
    intro z
    have e := congrArg S (mul_inv_cancel₀ hx)
    rw [map_mul, z, zero_mul, map_one] at e
    exact zero_ne_one e
  constructor
  · rintro ⟨x,y,l,nz,e,f⟩
    rcases total x y with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · have hx : x ≠ 0 := by intro h; simp [h] at nz
      rw [map_mul] at e f
      have h : c + d*S t = (a + b*S t)*t := by
        apply mul_left_cancel₀ (snz x hx)
        linear_combination f - t * e
      refine ⟨1,t,0,1,a+b*S t,b,d-b*t,?_,?_,?_,?_,?_,?_⟩
      · exact ⟨O.one_mem,O.zero_mem,ht,O.one_mem,1,O.one_mem,by ring⟩
      · refine ⟨O.add_mem ha (O.mul_mem hb (stable t ht)),hb,O.zero_mem,
          O.sub_mem hd (O.mul_mem hb ht),u,hu,?_⟩
        linear_combination det + b*u*h
      · simp
      · simpa using h
      · simp
      · simp only [map_zero,map_one]; ring
    · have hy : y ≠ 0 := by intro h; simp [h] at nz
      rw [map_mul] at e f
      have h : a*S t + b = (c*S t + d)*t := by
        apply mul_left_cancel₀ (snz y hy)
        linear_combination e - t * f
      refine ⟨t,1,1,0,c*S t+d,c,a-c*t,?_,?_,?_,?_,?_,?_⟩
      · exact ⟨ht,O.one_mem,O.one_mem,O.zero_mem,-1,O.neg_mem O.one_mem,by ring⟩
      · refine ⟨O.add_mem (O.mul_mem hc (stable t ht)) hd,hc,O.zero_mem,
          O.sub_mem ha (O.mul_mem hc ht),u,hu,?_⟩
        linear_combination det + c*u*h
      · simpa using h
      · simp
      · simp only [map_zero,map_one]; ring
      · simp
  · rintro ⟨x,y,z,w,l,m,n,⟨_,_,_,_,v,_,hv⟩,_,e,f,_⟩
    refine ⟨x,y,l,?_,e,f⟩
    by_cases hx : x = 0
    · right
      intro hy
      simp [hx,hy] at hv
    · exact Or.inl hx
