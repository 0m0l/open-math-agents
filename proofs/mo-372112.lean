import OMAStatements.S_mo_372112

open OMA.S_mo_372112 Set

namespace OMA.P_mo_372112

lemma sder (k : ℂ) (a x : ℝ) :
    HasDerivAt (sineMode k a) (cosineMode k a x) x := by
  change HasDerivAt (fun y : ℝ => sineMode k a y) (cosineMode k a x) x
  by_cases hk : k = 0
  · subst k
    simpa [sineMode, cosineMode] using
      ((hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)).comp_ofReal
  · have h := (hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)
    have h' := (Complex.hasDerivAt_sin (k * ((x : ℂ) - a))).comp
      (x : ℂ) (h.const_mul k)
    have h'' := (h'.div_const k).comp_ofReal
    simpa [sineMode, cosineMode, hk, mul_one, mul_div_cancel_right₀] using h''

lemma cder (k : ℂ) (a x : ℝ) :
    HasDerivAt (cosineMode k a) (-k^2 * sineMode k a x) x := by
  have h := (hasDerivAt_id (x : ℂ)).sub_const (a : ℂ)
  have h' := ((Complex.hasDerivAt_cos (k * ((x : ℂ) - a))).comp
    (x : ℂ) (h.const_mul k)).comp_ofReal
  have he : -k^2 * sineMode k a x = -Complex.sin (k * ((x : ℂ) - a)) * (k * 1) := by
    simp only [sineMode, mul_one]
    split_ifs with hk
    · simp [hk]
    · field_simp
      <;> ring
  rw [he]
  exact h' 

lemma ident (k : ℂ) (a x : ℝ) :
    cosineMode k a x ^ 2 + k^2 * sineMode k a x ^ 2 = 1 := by
  by_cases hk : k = 0
  · simp [hk, cosineMode]
  · unfold cosineMode sineMode
    rw [if_neg hk]
    rw [show k^2 * (Complex.sin (k * ((x : ℂ) - a)) / k)^2 =
        Complex.sin (k * ((x : ℂ) - a))^2 by field_simp]
    exact Complex.cos_sq_add_sin_sq _

lemma sself (k : ℂ) (a : ℝ) : sineMode k a a = 0 := by
  by_cases hk : k = 0 <;> simp [sineMode, hk]

lemma cself (k : ℂ) (a : ℝ) : cosineMode k a a = 1 := by
  simp [cosineMode]

lemma constOn {l r : ℝ} (hlr : l < r) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Icc l r, HasDerivWithinAt f 0 (Icc l r) x)
    {t x : ℝ} (ht : t ∈ Icc l r) (hx : x ∈ Icc l r) : f x = f t := by
  have h := constant_of_derivWithin_zero
    (fun y hy => (hf y hy).differentiableWithinAt)
    (fun y hy => (hf y (mem_Icc_of_Ico hy)).derivWithin
      (uniqueDiffOn_Icc hlr y (mem_Icc_of_Ico hy)))
  exact (h x hx).trans (h t ht).symm

lemma represent (k : ℂ) {l r t : ℝ} (hlr : l < r) (ht : t ∈ Icc l r)
    {u p : ℝ → ℂ} (hu : ∀ x ∈ Icc l r,
      HasDerivWithinAt u (p x) (Icc l r) x ∧
      HasDerivWithinAt p (-k^2 * u x) (Icc l r) x) (hz : u t = 0) :
    ∀ x ∈ Icc l r, u x = p t * sineMode k t x ∧ p x = p t * cosineMode k t x := by
  have h₁ : ∀ x ∈ Icc l r, HasDerivWithinAt
      (fun y => u y * cosineMode k t y - p y * sineMode k t y) 0 (Icc l r) x := by
    intro x hx
    convert ((hu x hx).1.mul (cder k t x).hasDerivWithinAt).sub
      ((hu x hx).2.mul (sder k t x).hasDerivWithinAt) using 1 <;> first | rfl | ring
  have h₂ : ∀ x ∈ Icc l r, HasDerivWithinAt
      (fun y => p y * cosineMode k t y + k^2 * (u y * sineMode k t y)) 0
        (Icc l r) x := by
    intro x hx
    convert ((hu x hx).2.mul (cder k t x).hasDerivWithinAt).add
      (((hu x hx).1.mul (sder k t x).hasDerivWithinAt).const_mul (k^2))
      using 1 <;> first | rfl | ring
  intro x hx
  have hA := constOn hlr h₁ ht hx
  have hB := constOn hlr h₂ ht hx
  simp only [hz, cself, sself, mul_zero, zero_mul, sub_zero, mul_one, add_zero] at hA hB
  have hI := ident k t x
  constructor
  · linear_combination cosineMode k t x * hA + sineMode k t x * hB - u x * hI
  · linear_combination cosineMode k t x * hB - k^2 * sineMode k t x * hA - p x * hI

lemma kernel (C D T U : ℂ) (h : D ≠ 0 ∨ T ≠ 0) :
    (∃ A B : ℂ, A*C = B*D ∧ B*T + A*U = 0 ∧ (A ≠ 0 ∨ B ≠ 0)) ↔
      C*T + D*U = 0 := by
  constructor
  · rintro ⟨A,B,h₁,h₂,hn⟩
    have hA : A*(C*T+D*U) = 0 := by linear_combination T*h₁+D*h₂
    have hB : B*(C*T+D*U) = 0 := by linear_combination C*h₂-U*h₁
    rcases hn with hn | hn
    · exact (mul_eq_zero.mp hA).resolve_left hn
    · exact (mul_eq_zero.mp hB).resolve_left hn
  · intro hd
    by_cases hc : C = 0
    · by_cases hD : D = 0
      · refine ⟨T,-U,by simp [hc,hD],by ring,Or.inl (h.resolve_left (fun hd => hd hD))⟩
      · exact ⟨D,C,by ring,hd,Or.inl hD⟩
    · exact ⟨D,C,by ring,hd,Or.inr hc⟩

end OMA.P_mo_372112

open OMA.P_mo_372112

theorem OMA.solution : type_of% @OMA.S_mo_372112.main := by
  intro a c b hac hcb α k plus
  have ha : a ∈ Icc a c := ⟨le_rfl,hac.le⟩
  have hb : b ∈ Icc c b := ⟨hcb.le,le_rfl⟩
  have hc₁ : c ∈ Icc a c := ⟨hac.le,le_rfl⟩
  have hc₂ : c ∈ Icc c b := ⟨le_rfl,hcb.le⟩
  have hDT : cosineMode k b c ≠ 0 ∨ sineMode k b c ≠ 0 := by
    by_contra! h
    have hi := ident k b c
    simp [h.1,h.2] at hi
  rw [← kernel _ _ _ _ hDT]
  constructor
  · rintro ⟨u,p,v,q,hu,hv,hua,hvb,hpq,hjump,hn⟩
    have hl := represent k hac ha hu hua
    have hr := represent k hcb hb hv hvb
    refine ⟨p a,q b,?_,?_,?_⟩
    · simpa [ (hl c hc₁).2, (hr c hc₂).2] using hpq
    · rw [(hl c hc₁).1,(hl c hc₁).2,(hr c hc₂).1] at hjump
      cases plus <;> simp at hjump ⊢ <;> linear_combination hjump
    · by_contra! h
      rcases hn with ⟨x,hx,hn⟩ | ⟨x,hx,hn⟩
      · simp [(hl x hx).1,(hl x hx).2,h.1] at hn
      · simp [(hr x hx).1,(hr x hx).2,h.2] at hn
  · rintro ⟨A,B,hp,hj,hn⟩
    refine ⟨fun x => A*sineMode k a x,fun x => A*cosineMode k a x,
      fun x => B*sineMode k b x,fun x => B*cosineMode k b x,?_,?_,?_,?_,hp,?_,?_⟩
    · intro x hx
      exact ⟨((sder k a x).const_mul A).hasDerivWithinAt,
        by convert ((cder k a x).const_mul A).hasDerivWithinAt using 1 <;> first | rfl | ring⟩
    · intro x hx
      exact ⟨((sder k b x).const_mul B).hasDerivWithinAt,
        by convert ((cder k b x).const_mul B).hasDerivWithinAt using 1 <;> first | rfl | ring⟩
    · simp [sself]
    · simp [sself]
    · cases plus <;> simp at hj ⊢ <;> linear_combination hj
    · rcases hn with hn | hn
      · exact Or.inl ⟨a,ha,Or.inr (by simpa [cself] using hn)⟩
      · exact Or.inr ⟨b,hb,Or.inr (by simpa [cself] using hn)⟩
