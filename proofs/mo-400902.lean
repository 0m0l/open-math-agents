import OMAStatements.S_mo_400902

namespace OMA.S_mo_400902

lemma frame_norm (u v : Point) (hf : Frame u v) (s t : ℝ) :
    (s*u 0+t*v 0)^2 + (s*u 1+t*v 1)^2 + (s*u 2+t*v 2)^2 = s^2+t^2 := by
  obtain ⟨hu,hv,huv⟩ := hf
  simp [dotProduct,Fin.sum_univ_succ] at hu hv huv
  linear_combination s^2*hu + t^2*hv + 2*s*t*huv

lemma quad_decomp (a b c : ℝ) (u v : Point) (hf : Frame u v) (s t : ℝ) :
    quad a b c (s • u+t • v) = (s^2+t^2)*(b⁻¹)^2 +
      gapZ b c*(s*u 2+t*v 2)^2 - gapX a b*(s*u 0+t*v 0)^2 := by
  rw [←frame_norm u v hf s t]
  simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,gapZ,gapX]
  ring

lemma gapX_nonneg {a b : ℝ} (hb : 0<b) (hba : b≤a) : 0≤gapX a b := by
  apply sub_nonneg.mpr
  exact (sq_le_sq₀ (inv_nonneg.mpr (hb.trans_le hba).le) (inv_nonneg.mpr hb.le)).mpr (inv_anti₀ hb hba)

lemma gapZ_pos {b c : ℝ} (hc : 0<c) (hcb : c<b) : 0<gapZ b c := by
  apply sub_pos.mpr
  exact (sq_lt_sq₀ (inv_nonneg.mpr (hc.trans hcb).le) (inv_nonneg.mpr hc.le)).mpr (inv_strictAnti₀ hc hcb)

end OMA.S_mo_400902

namespace OMA.S_mo_400902

private lemma centered_test (a b c : ℝ) (hb : 0<b) (u v : Point) (hf : Frame u v) :
    Fits a b c b 0 u v ↔ ∀ s t : ℝ,
      gapZ b c*(s*u 2+t*v 2)^2 ≤ gapX a b*(s*u 0+t*v 0)^2 := by
  constructor
  · intro H s t
    by_cases hst : s^2+t^2=0
    · have h₁ : s=0 := by nlinarith [sq_nonneg s,sq_nonneg t]
      have h₂ : t=0 := by nlinarith [sq_nonneg s,sq_nonneg t]
      simp [h₁,h₂]
    have hpos : 0<s^2+t^2 := lt_of_le_of_ne (by positivity) (Ne.symm hst)
    let k := b/Real.sqrt (s^2+t^2)
    have hk : 0<k := div_pos hb (Real.sqrt_pos.mpr hpos)
    have he : (k*s)^2+(k*t)^2=b^2 := by
      calc _ = k^2*(s^2+t^2) := by ring
           _ = b^2 := by rw [div_pow,Real.sq_sqrt hpos.le]; field_simp [hst]
    have h := H (k*s) (k*t) he.le
    rw [zero_add,quad_decomp _ _ _ _ _ hf,he] at h
    have hz : b^2*(b⁻¹)^2=1 := by field_simp
    rw [hz] at h
    apply (le_of_mul_le_mul_left (a := k^2) _ (sq_pos_of_pos hk))
    nlinarith only [h]
  · intro H s t hst
    rw [zero_add,quad_decomp _ _ _ _ _ hf]
    have hb2 : b^2*(b⁻¹)^2=1 := by field_simp
    have hbound := mul_le_mul_of_nonneg_right hst (sq_nonneg (b⁻¹))
    linarith [H s t]

private lemma proportional {A C x y z w : ℝ} (hA : 0≤A) (hC : 0<C)
    (h : ∀ s t : ℝ, C*(s*z+t*w)^2 ≤ A*(s*x+t*y)^2) :
    ∃ m : ℝ, C*m^2 ≤ A ∧ z=m*x ∧ w=m*y := by
  have aux (x y z w : ℝ) (hx : x≠0)
      (hh : ∀ s t : ℝ, C*(s*z+t*w)^2 ≤ A*(s*x+t*y)^2) :
      ∃ m : ℝ, C*m^2 ≤ A ∧ z=m*x ∧ w=m*y := by
    refine ⟨z/x,?_,by field_simp,?_⟩
    · rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_ne_zero hx)]
      simpa using hh 1 0
    · have hc := hh (-y) x
      rw [show -y*x+x*y=0 by ring, zero_pow (by decide : 2≠0),mul_zero] at hc
      have he : -y*z+x*w=0 := by
        by_contra hn
        exact (not_lt_of_ge hc) (mul_pos hC (sq_pos_of_ne_zero hn))
      field_simp
      linarith
  by_cases hx : x=0
  · by_cases hy : y=0
    · subst x
      subst y
      have hz : z=0 := by
        have hz0 : C*z^2≤0 := by simpa using h 1 0
        by_contra hn
        exact (not_lt_of_ge hz0) (mul_pos hC (sq_pos_of_ne_zero hn))
      have hw : w=0 := by
        have hw0 : C*w^2≤0 := by simpa using h 0 1
        by_contra hn
        exact (not_lt_of_ge hw0) (mul_pos hC (sq_pos_of_ne_zero hn))
      exact ⟨0,by simpa using hA,by simp [hz],by simp [hw]⟩
    · obtain ⟨m,hm,hw,hz⟩ := aux y x w z hy (fun s t => by simpa [add_comm] using h t s)
      exact ⟨m,hm,hz,hw⟩
  · exact aux x y z w hx h

lemma planes (a b c : ℝ) (o u v : Point) (hc : 0<c) (hcb : c≤b) (hba : b≤a) (hf : Frame u v)
    (horigin : Fits a b c b o u v → o=0) : Fits a b c b o u v ↔
    o=0 ∧ (b=c ∨ ∃ m : ℝ, gapZ b c*m^2≤gapX a b ∧ u 2=m*u 0 ∧ v 2=m*v 0) := by
  have hb := hc.trans_le hcb
  have hA := gapX_nonneg hb hba
  constructor
  · intro h
    have ho := horigin h
    subst o
    refine ⟨rfl,?_⟩
    rcases eq_or_lt_of_le hcb with he|hlt
    · exact Or.inl he.symm
    · exact Or.inr (proportional hA (gapZ_pos hc hlt) ((centered_test a b c hb u v hf).mp h))
  · rintro ⟨rfl,hh⟩
    apply (centered_test a b c hb u v hf).mpr
    intro s t
    rcases hh with rfl | ⟨m,hm,hu,hv⟩
    · simpa [gapZ] using mul_nonneg hA (sq_nonneg (s*u 0+t*v 0))
    · rw [hu,hv,show s*(m*u 0)+t*(m*v 0)=m*(s*u 0+t*v 0) by ring,mul_pow,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

end OMA.S_mo_400902

namespace OMA.S_mo_400902

lemma circle_section (a b c : ℝ) (hc : 0<c) (hcb : c≤b) (hba : b≤a) :
    ∃ u v : Point, Frame u v ∧ ∀ s t : ℝ,
      quad a b c (s • u+t • v) = (s^2+t^2)/b^2 := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  let f (w : ℝ) := (1-w)*(a⁻¹)^2 + w*(c⁻¹)^2
  have hmem : (b⁻¹)^2 ∈ Set.Icc (f 0) (f 1) := by
    simp only [f,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add,Set.mem_Icc]
    exact ⟨(sq_le_sq₀ (inv_nonneg.mpr ha.le) (inv_nonneg.mpr hb.le)).mpr (inv_anti₀ hb hba),
      (sq_le_sq₀ (inv_nonneg.mpr hb.le) (inv_nonneg.mpr hc.le)).mpr (inv_anti₀ hc hcb)⟩
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (f := f) (by dsimp [f]; fun_prop) hmem
  change (1-w)*(a⁻¹)^2 + w*(c⁻¹)^2 = (b⁻¹)^2 at he
  let x := Real.sqrt (1-w)
  let z := Real.sqrt w
  have hx : x^2 = 1-w := Real.sq_sqrt (sub_nonneg.mpr hw.2)
  have hz : z^2 = w := Real.sq_sqrt hw.1
  refine ⟨![0,1,0],![x,0,z],?_,?_⟩
  · simp [Frame,dotProduct,Fin.sum_univ_succ]
    nlinarith [hx,hz]
  · intro s t
    simp [quad, div_eq_mul_inv, mul_pow, hx, hz]
    linear_combination t^2 * he
end OMA.S_mo_400902

namespace OMA.S_mo_400902
private lemma unit_cut (a b : ℝ) : ∃ s t : ℝ, s^2+t^2=1 ∧ s*a+t*b=0 := by
  by_cases hz : a^2+b^2=0
  · have h : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
    exact ⟨1,0,by norm_num,by simp [h]⟩
  · let d := Real.sqrt (a^2+b^2)
    have hd : d^2=a^2+b^2 := Real.sq_sqrt (by positivity)
    have hn : d≠0 := fun h => hz (by rw [← hd,h];norm_num)
    refine ⟨b/d,-a/d,?_,?_⟩
    · field_simp
      nlinarith
    · ring

private lemma quad_antipodes (a b c : ℝ) (o u v : Point) (s t : ℝ) :
    quad a b c (o+s • u+t • v)+quad a b c (o+(-s) • u+(-t) • v) =
      2*(quad a b c o+quad a b c (s • u+t • v)) := by
  simp only [quad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

lemma radius_center (a b c r : ℝ) (o u v : Point) (hc : 0<c) (hcb : c≤b) (hba : b≤a)
    (hr : 0≤r) (hf : Frame u v) (hfits : Fits a b c r o u v) : r≤b ∧ (r=b → o=0) := by
  have hb : 0<b := hc.trans_le hcb
  have ha : 0<a := hb.trans_le hba
  obtain ⟨s,t,hst,he⟩ := unit_cut (u 0) (v 0)
  have hn : (r*s)^2+(r*t)^2=r^2 := by linear_combination r^2*hst
  have he' : r*s*u 0+r*t*v 0=0 := by linear_combination r*he
  have hp := hfits (r*s) (r*t) hn.le
  have hm := hfits (-(r*s)) (-(r*t)) (by simpa only [neg_sq] using hn.le)
  have hsum := quad_antipodes a b c o u v (r*s) (r*t)
  have hz : 0≤gapZ b c := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (inv_nonneg.mpr hb.le) ((inv_le_inv₀ hb hc).mpr hcb) 2
  rw [quad_decomp a b c u v hf,hn,he'] at hsum
  have bound : quad a b c o + r^2*(b⁻¹)^2 ≤ 1 := by
    nlinarith [mul_nonneg hz (sq_nonneg (r*s*u 2+r*t*v 2))]
  have hnn : 0≤quad a b c o := by unfold quad;positivity
  constructor
  · have h : r^2*(b⁻¹)^2≤1 := by linarith
    field_simp at h
    nlinarith
  · intro heq
    subst r
    have hzero : quad a b c o=0 := by
      rw [← mul_pow,mul_inv_cancel₀ hb.ne'] at bound
      linarith
    unfold quad at hzero
    have hx : o 0/a=0 := by nlinarith [sq_nonneg (o 1/b),sq_nonneg (o 2/c)]
    have hy : o 1/b=0 := by nlinarith [sq_nonneg (o 0/a),sq_nonneg (o 2/c)]
    have hz' : o 2/c=0 := by nlinarith [sq_nonneg (o 0/a),sq_nonneg (o 1/b)]
    have hx' := (div_eq_zero_iff.mp hx).resolve_right ha.ne'
    have hy' := (div_eq_zero_iff.mp hy).resolve_right hb.ne'
    have hz'' := (div_eq_zero_iff.mp hz').resolve_right hc.ne'
    funext i
    fin_cases i <;> assumption
end OMA.S_mo_400902

open OMA.S_mo_400902

theorem OMA.solution : type_of% @OMA.S_mo_400902.main := by
  intro a b c hc hcb hba
  refine ⟨fun r o u v hr hf h => (radius_center a b c r o u v hc hcb hba hr hf h).1,?_,
    circle_section a b c hc hcb hba⟩
  intro o u v hf
  exact planes a b c o u v hc hcb hba hf
    (fun h => (radius_center a b c b o u v hc hcb hba (hc.trans_le hcb).le hf h).2 rfl)
