import OMAStatements.S_mo_494966
import Mathlib
open OMA.S_mo_494966 Polynomial
private theorem hx : x ≠ 0 := X_ne_zero
private theorem hy : y ≠ 0 := C_ne_zero.mpr X_ne_zero
private theorem divx {a : R} (h : x ∣ y*a) : x ∣ a := by
  change X ∣ a
  change X ∣ C Polynomial.X * a at h
  rw [X_dvd_iff] at *
  simpa [coeff_C_mul,X_ne_zero] using h
private theorem cancel {a b : R} (h : x*a=x*b) : a=b := mul_left_cancel₀ hx h
theorem OMA.solution : type_of% @OMA.S_mo_494966.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h3 : -x*b = -x*d := congrArg (fun z => z.2.2) h
    exact Prod.ext (mul_left_cancel₀ hy (congrArg Prod.fst h)) (mul_left_cancel₀ hx (by linear_combination -h3))
  · intro a b c
    constructor
    · intro h
      obtain ⟨t, ht⟩ := divx (a:=y*c) ⟨-(x*a+y*b), by linear_combination h⟩
      obtain ⟨s, rfl⟩ := divx (a:=c) ⟨t,ht⟩
      have h' : x*a+y*(b+y*s)=0 := cancel (by linear_combination h)
      obtain ⟨q,hq⟩ := divx (a:=b+y*s) ⟨-a,by linear_combination h'⟩
      have ha : a= -y*q := cancel (by linear_combination h' - y*hq)
      refine ⟨(-q,-s), ?_⟩
      apply Prod.ext
      · change y * (-q) = a; linear_combination -ha
      · apply Prod.ext
        · change -x * (-q) + y * (-s) = b; linear_combination -hq
        · change -x * (-s) = x*s; ring
    · rintro ⟨⟨u,v⟩,h⟩; cases h; simp; ring
  · intro a b c
    apply Prod.ext <;> dsimp [S,B] <;> ring
  · intro a b c; constructor
    · intro h; obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      change x*a+y*b=0 at h₁; change x*b+y*c=0 at h₂
      obtain ⟨q,rfl⟩ := divx (a:=c) ⟨-b,by linear_combination h₂⟩
      have hb : b= -y*q := cancel (by linear_combination h₂)
      have hd : x ∣ y*(y*q) := by
        refine ⟨a, ?_⟩
        linear_combination -h₁ + y*hb
      obtain ⟨t, ht⟩ := divx (divx hd)
      have ha : a=y^2*t := by
        apply cancel
        rw [hb, ht] at h₁
        linear_combination h₁
      refine ⟨t, ?_⟩
      rw [ha, hb, ht]
      apply Prod.ext
      · rfl
      · apply Prod.ext <;> dsimp [K] <;> ring
    · rintro ⟨t,h⟩; cases h
      apply Prod.ext <;> dsimp [B,K] <;> ring
  all_goals intros; simp [D,B,eps,x,y,smul_eq_mul] <;> ring
