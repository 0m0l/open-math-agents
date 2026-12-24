import OMAStatements.S_mo_248065

open OMA.S_mo_248065

theorem OMA.solution : type_of% @OMA.S_mo_248065.main := by
  intro K _ x z w y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t
    simp [Inc, eq_comm]
  · intro t
    simp [Inc]
  · intro u v
    simp [Inc]
  · constructor
    · intro h
      by_cases hx : x ≠ 0 ∨ z ≠ 0
      · exact ⟨x,z,hx,mul_comm _ _,by rw [mul_comm w,← h,mul_comm]⟩
      by_cases hw : w ≠ 0 ∨ y ≠ 0
      · exact ⟨w,y,hw,h,mul_comm _ _⟩
      simp only [not_or,not_not] at hx hw
      exact ⟨1,0,by simp [Inc,hx.2,hw.2]⟩
    · rintro ⟨u,v,⟨hu|hv,h,k⟩⟩
      · apply mul_right_cancel₀ hu
        calc
          _ = x*(y*u) := mul_assoc _ _ _
          _ = w*(x*v) := by rw [← k]; ring
          _ = _ := by rw [h]; ring
      · apply mul_right_cancel₀ hv
        calc
          _ = y*(x*v) := by ring
          _ = z*(w*v) := by rw [h,k]; ring
          _ = _ := by ring
  · rintro hn u v r s ⟨_,h,k⟩ ⟨_,l,m⟩
    have row (a b : K) (e : a*v = b*u) (f : a*s = b*r) (n : a ≠ 0 ∨ b ≠ 0) :
        u*s = v*r := by
      rcases n with ha|hb
      · apply mul_left_cancel₀ ha
        calc
          _ = u*(a*s) := by ring
          _ = (a*v)*r := by rw [f,e]; ring
          _ = _ := by ring
      · apply mul_left_cancel₀ hb
        calc
          _ = (b*u)*s := by ring
          _ = v*(b*r) := by rw [← e,← f]; ring
          _ = _ := by ring
    rcases hn with h₁|h₂|h₃
    · exact row x z h l (.inl h₁)
    · exact row x z h l (.inr h₂)
    · exact row w y k m h₃
  · rintro u v ⟨n,h,k⟩ a b c d
    refine ⟨n,?_,?_⟩ <;> simp only [add_mul,mul_assoc,h,k]
