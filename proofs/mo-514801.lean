import OMAStatements.S_mo_514801
import Mathlib

/-!
The diagonal separates the two cones. Their linear forms are the two coordinates of the maximum.
-/

open OMA.S_mo_514801 in
theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  have h0 (p : V) : inside e f p := ⟨p.1,p.2,by simp [e,f],by simp [e,f]⟩
  have h1 (p : V) : inside e d p ↔ p.2 ≤ p.1 := by
    simp only [inside,e,d,mul_one,mul_zero]
    constructor
    · rintro ⟨i,j,h,k⟩
      omega
    · intro h
      exact ⟨p.1-p.2,p.2,by omega,by omega⟩
  have h2 (p : V) : inside d f p ↔ p.1 ≤ p.2 := by
    simp only [inside,d,f,mul_one,mul_zero]
    constructor
    · rintro ⟨i,j,h,k⟩
      omega
    · intro h
      exact ⟨p.1,p.2-p.1,by omega,by omega⟩
  have hb (F : V → V → Prop) (p : V) (h : ray F p) : (-1 : Int) + boundary F p = 0 := by
    simp [boundary,h]
  refine ⟨⟨fun p => ⟨e,f,⟨rfl,rfl⟩,h0 p⟩,?_,?_,hb _⟩,⟨?_,?_,?_,hb _⟩,
    fun p h k => le_antisymm ((h2 p).mp k) ((h1 p).mp h),⟨e,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
  · rintro a b ⟨rfl,rfl⟩
    decide
  · refine ⟨fun _ => 0,?_⟩
    rintro a b ⟨rfl,rfl⟩
    exact ⟨0,0,fun p => by simp [h0]⟩
  · intro p
    rcases le_total p.2 p.1 with h|h
    · exact ⟨e,d,Or.inl ⟨rfl,rfl⟩,(h1 p).mpr h⟩
    · exact ⟨d,f,Or.inr ⟨rfl,rfl⟩,(h2 p).mpr h⟩
  · rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide
  · refine ⟨fun p => max p.1 p.2,?_⟩
    rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨1,0,fun p => by simp [h1]⟩
    · exact ⟨0,1,fun p => by simp [h2]⟩
  · simp [ray,original,d,e,f]
