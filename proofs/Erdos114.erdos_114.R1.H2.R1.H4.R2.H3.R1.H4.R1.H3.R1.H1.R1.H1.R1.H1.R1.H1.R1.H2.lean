import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- ===== EHP.RealSlices =====
-- Golf: new short proof. Rolle count for the imaginary part along a line, for every direction and offset.

open Complex renaming exp→za,exp_add→zb,ofReal_pow→zc,imCLM→zd,conj_mul'→zf,norm_mul_exp_arg_mul_I→zg,ofReal_one→zh,exp_conj→zi,re_add_im→zj,exp_nat_mul→zk,im_ofReal_mul→zl
open Function renaming iterate_succ_apply→ze
open ENNReal renaming add_le_add_iff_right→zm,natCast_ne_top→zn
open MeasureTheory Set Polynomial
open scoped ENNReal
lemma ro (P:ℂ[X]):{x:ℝ|(P.eval ↑x).im=0}.encard≤{x:ℝ|(P.derivative.eval ↑x).im=0}.encard+1:=by
  let S:ℝ[X]:=∑i∈Finset.range (P.natDegree+1),C (P.coeff i).im*X^i
  have e (x:ℝ):S.eval x=(P.eval ↑x).im:=by simp [S,eval_finsetSum,eval_eq_sum_range (p:=P),←zc]
  have d (x:ℝ):S.derivative.eval x=(P.derivative.eval ↑x).im:=(S.hasDerivAt x).unique (by
    simp only [e]
    exact zd.hasFDerivAt.comp_hasDerivAt x (P.hasDerivAt _).comp_ofReal)
  simp only [←e,←d]
  by_cases h:S.derivative=0
  · simp [h]
  have t {T:ℝ[X]} (h:T≠0):{x|T.eval x=0}=T.roots.toFinset:=by ext;simp [h]
  rw [t h,t fun a=>h (by simp [a]),encard_coe_eq_coe_finsetCard,encard_coe_eq_coe_finsetCard]
  exact_mod_cast S.card_roots_toFinset_le_derivative
lemma it (a b:ℂ) (k:ℕ) (c:ℂ) (Q:ℂ[X]):{x:ℝ|(c*Q.eval (a*x+b)).im=0}.encard≤{x:ℝ|(c*a^k*(derivative^[k] Q).eval (a*x+b)).im=0}.encard+k:=by
  induction k generalizing c Q with
  | zero=>simp
  | succ k i=>
    have:=ro ((C c*Q).comp (C a*X+C b))
    simp only [derivative_comp,derivative_C_mul,derivative_add,derivative_X,derivative_C,eval_comp,eval_mul,eval_C,eval_add,eval_X,mul_one,add_zero,←mul_assoc,mul_comm a c] at this
    refine this.trans ((add_le_add_left (i (c*a) (derivative Q)) 1).trans_eq ?_)
    rw [pow_succ',←mul_assoc,←ze]
    push_cast
    ring
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2:=by
  intro F _ d _ w u n k _ l
  dsimp only
  gcongr (2:ℝ≥0∞)⁻¹*(∫⁻θ in _,∫⁻h:ℝ,?_) with θ h
  set a:=za (θ*Complex.I)
  have a1:za (-θ*Complex.I)*a=1:=by rw [←zb];simp
  have U:star u*u=1:=by simp [zf,n]
  have A:star u=za (-(u.arg*Complex.I)):=by
    have:=zg u
    rw [n,zh,one_mul] at this
    nth_rw 1 [←this]
    simp [←zi]
  have i:=it a (a*(h*Complex.I)) k (star u) (F-C w)
  have j:{z:ℂ|F.eval z∈Set.range (fun t:ℝ=>w+u*(t:ℂ))∧(za (-(θ:ℂ)*Complex.I)*z).im=h}.encard≤{x:ℝ|(star u*(F-C w).eval (a*x+a*(h*Complex.I))).im=0}.encard:=by
    have q {z:ℂ} (e:(za (-(θ:ℂ)*Complex.I)*z).im=h):a*((za (-(θ:ℂ)*Complex.I)*z).re:ℂ)+a*(h*Complex.I)=z:=by
      rw [←e,←mul_add,zj,←mul_assoc,mul_comm a,a1,one_mul]
    refine encard_le_encard_of_injOn (f:=fun z=>(za (-(θ:ℂ)*Complex.I)*z).re) ?_ fun y y1 z z1 e=>?_
    · rintro z ⟨⟨t,e⟩,z1⟩
      dsimp only at e
      simp only [mem_ofPred_eq]
      rw [q z1,eval_sub,eval_C,←e,add_sub_cancel_left,←mul_assoc,U]
      simp
    · dsimp only at e
      rw [←q y1.2,←q z1.2,e]
  have g:{x:ℝ|(star u*a^k*(derivative^[k] (F-C w)).eval (a*x+a*(h*Complex.I))).im=0}={x:ℝ|(za (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I))*(C (F.natDegree.descFactorial k:ℂ)⁻¹*derivative^[k] F).eval (a*((x:ℂ)+(h:ℂ)*Complex.I))).im=0}:=by
    have D:(F.natDegree.descFactorial k:ℝ)≠0:=by exact_mod_cast (Nat.descFactorial_pos.2 (by omega)).ne'
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,show ∀z:ℂ,za (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I))*(C (F.natDegree.descFactorial k:ℂ)⁻¹*derivative^[k] F).eval z=((F.natDegree.descFactorial k:ℝ)⁻¹:ℝ)*(star u*a^k*(derivative^[k] (F-C w)).eval z) by
      intro z
      rw [A,←zk,←zb,iterate_derivative_sub,iterate_derivative_C (by omega),sub_zero,eval_mul,eval_C]
      push_cast
      ring_nf,zl,mul_eq_zero,or_iff_right (inv_ne_zero D),mul_add]
  rw [←g]
  have:=ENat.toENNReal_le.2 (j.trans i)
  push_cast at this
  rw [tsub_le_iff_right,←zm (zn k),add_assoc]
  refine le_trans (le_of_eq ?_) (le_tsub_add.trans (add_le_add_right this _))
  exact_mod_cast (by omega:7-k+k=7)
