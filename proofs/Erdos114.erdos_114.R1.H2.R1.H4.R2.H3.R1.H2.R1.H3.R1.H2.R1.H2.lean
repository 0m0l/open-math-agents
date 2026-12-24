import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Golf: one representative lemma by shift and reflection, pairing h with -h under the integral.

open Real renaming pi→za,sin→zb,cos→zc,sin_add_pi→zd
open ENNReal renaming ofReal_lt_ofReal_iff→ze
open Set MeasureTheory
open scoped ENNReal
noncomputable def T (α β f g θ h:ℝ):ℝ:=g^2*zb (5*θ+α)^2*zb (2*θ+α+β)^2+4/27*f^3*zb (5*θ+α)*zb (3*θ+α)^3+2*h*f*g*zb (2*θ)*zb (5*θ+α)*zb (2*θ+α+β)+h^2*f^2*(zb (2*θ)^2-4/3*zb (3*θ+α)^2)+4*h^3*g*zc (5*θ+α)*zb (2*θ+α+β)+4*h^4*f*zc (2*θ)-4*h^6
noncomputable def A (α β f g:ℝ):ℝ≥0∞:=∫⁻θ in Icc 0 za,∫⁻h:ℝ,if 0< T α β f g θ h then 1 else 0
lemma re (α β):∃a∈Icc 0 (za/2),∃b∈Icc 0 za,∀f g,A α β f g=A a b f g:=by
  have p:=Real.pi_pos
  have p1 (β f g):Function.Periodic (A · β f g) za:=fun α=>by
    have e (θ h):T (α+za) β f g θ h=T α β f g θ h:=by
      simp only [T,←add_assoc,add_right_comm _ za,zd,Real.cos_add_pi]
      ring
    simp only [A,e]
  have p2 (α f g):Function.Periodic (A α · f g) za:=fun β=>lintegral_congr fun θ=>by
    rw [←lintegral_neg_eq_self]
    have e (h):T α (β+za) f g θ (-h)=T α β f g θ h:=by
      simp only [T,←add_assoc,zd]
      ring
    simp only [e]
  have p3 (α β f g):A (-α) (-β) f g=A α β f g:=by
    have:=(Measure.measurePreserving_sub_left volume za).setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft za).measurableEmbedding (fun θ=>∫⁻h:ℝ,if 0< T (-α) (-β) f g θ h then (1:ℝ≥0∞) else 0) (Icc 0 za)
    have e (θ h):T (-α) (-β) f g (za-θ) h=T α β f g θ h:=by
      rw [T,show 5*(za-θ)+-α=za-(5*θ+α)+(2:ℕ)*(2*za) by push_cast;ring,show 3*(za-θ)+-α=za-(3*θ+α)+2*za by ring,show 2*(za-θ)+-α+-β=-(2*θ+α+β)+2*za by ring,show 2*(za-θ)=-(2*θ)+2*za by ring]
      simp only [T,Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_add_nat_mul_two_pi,Real.cos_add_nat_mul_two_pi,Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_neg,Real.cos_neg]
      ring
    rw [A,←this,A]
    simp only [preimage_const_sub_Icc,sub_self,sub_zero,e]
  obtain ⟨k,⟨k0,k1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p α (-(za/2))
  rcases le_total 0 (α+k•za) with h|h
  · obtain ⟨j,⟨j0,j1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p β 0
    exact ⟨_,⟨h,by linarith⟩,_,⟨j0,by linarith⟩,fun f g=>(((p2 _ f g).zsmul j β).trans ((p1 β f g).zsmul k α)).symm⟩
  · obtain ⟨j,⟨j0,j1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico p (-β) 0
    exact ⟨_,⟨neg_nonneg.2 h,by linarith⟩,_,⟨j0,by linarith⟩,fun f g=>(((p2 _ f g).zsmul j _).trans ((p3 _ _ f g).trans ((p1 β f g).zsmul k α))).symm⟩
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1.H2:=by
  intro H α β g _ _
  obtain ⟨a,A0,b,-,e⟩:=re α β
  refine ((ze (by positivity)).2 (by linarith [Real.pi_gt_d4])).trans_le ((H a A0).trans ((lintegral_mono fun θ=>?_).trans (e 1 g).ge))
  let F:ℝ→ℝ≥0∞:=fun h=>if 0< T a b 1 g θ h then 1 else 0
  have m:Measurable F:=.ite (measurableSet_lt measurable_const (by unfold T;fun_prop)) measurable_const measurable_const
  have p {h:ℝ} (x:3*h^2< zb (5*θ+a)*zb (3*θ+a)):0< T a b 1 g θ h:=by
    refine pos_of_mul_pos_right (a:=4*zb (5*θ+a)^2) ?_ (by positivity)
    have y:=pow_pos (sub_pos.2 x) 3
    rw [T]
    rw [show 3*θ+a=5*θ+a-2*θ by ring,Real.sin_sub] at *
    linear_combination 16/27*y+sq_nonneg (2*zb (5*θ+a)^2*g*zb (2*θ+a+b)+2*h*zb (2*θ)*zb (5*θ+a)+4*h^3*zc (5*θ+a))+16*h^6*Real.sin_sq_add_cos_sq (5*θ+a)
  calc _≤∫⁻h in Ioi 0,(F h+F (-h)):=lintegral_mono fun h=>by
        by_cases x:3*h^2< zb (5*θ+a)*zb (3*θ+a)
        · simp only [F,x,p x,p (h:=-h) (by rwa [neg_sq]),if_true]
          split_ifs <;> simp
        · simp only [x,if_false,add_zero]
          split_ifs with y
          · have:0< T a b 1 g θ h∨0< T a b 1 g θ (-h):=by
              by_contra! q
              unfold T at q
              linarith [q.1,q.2,sq_nonneg (g*zb (5*θ+a)*zb (2*θ+a+b))]
            rcases this with q|q <;> simp [F,q]
          · exact zero_le
    _=∫⁻h in Ioi 0∪Iio 0,F h:=by
        have:=(Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding F (Iio 0)
        rw [lintegral_union measurableSet_Iio Ioi_disjoint_Iio_same,lintegral_add_left m,←this]
        simp
    _≤_:=setLIntegral_le_lintegral _ _
