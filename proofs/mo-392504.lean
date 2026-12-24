import OMAStatements.S_mo_392504
-- Adapted from @skimmilk, https://github.com/lefttosolve2/open-math-agents/pull/294817
-- Share the smooth determinant, iterated integral and integrability lemmas.
namespace MO392504
open OMA.S_mo_392504
open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise
open Complex (exp normSq_pos normSq_eq_zero normSq_zero norm_def norm_mul_exp_arg_mul_I I_sq I_ne_zero exp_zero exp_two_pi_mul_I exp_sub ofReal_ne_zero norm_real normSq I arg ofReal_mul ofReal_one ofReal_zero ofReal_add ofReal_sub ofReal_pow ofReal_div ofReal_inv ofReal_neg ofReal_cos ofReal_sin ofReal_re ofReal_im ofRealCLM reCLM imCLM conjCLE star_def mul_conj conj_ofReal conj_conj conj_I normSq_apply normSq_mul normSq_ofReal normSq_nonneg normSq_neg normSq_conj sq_norm norm_exp_ofReal_mul_I exp_add exp_neg exp_mul_I exp_conj exp_pi_mul_I exp_ofReal_mul_I_re exp_ofReal_mul_I_im add_re add_im mul_re mul_im ofReal_sum exp_nat_mul exp_eq_one_iff intCast_re intCast_im re_ofNat im_ofNat zero_re zero_im I_re I_im real_smul contDiff_exp)
open Real (sin cos norm_eq_abs arctan pi pi_pos sqrt sq_sqrt sqrt_pos sqrt_one sqrt_nonneg sqrt_ne_zero' cos_sq_add_sin_sq cos_zero sin_zero cos_pi_div_two sin_pi_div_two cos_pi_div_two_sub sin_pi_div_two_sub cos_neg sin_neg contDiff_cos contDiff_sin smoothTransition cos_nonneg_of_mem_Icc sin_nonneg_of_mem_Icc arccos hasDerivAt_sin hasDerivAt_cos)
open Matrix (det mul_apply of_apply one_apply diagonal_apply conjTranspose_apply transpose_apply cons_val_zero cons_val_one cons_val mulVec_mulVec zero_mulVec mulVec_add mulVec_smul vecMulVec_apply diagonal mulVec)
open Fin (sum_univ_seven sum_univ_six val_zero val_one val_two sum_univ_three sum_univ_four sum_univ_eight reduceEq zero_eta mk_one reduceFinMk)
open Pi (single single_apply)
open Finset (sum_congr sum_add_distrib sum_sub_distrib mul_sum sum_mul mem_univ sum_ite_eq' sum_eq_single sum_eq_zero sum_comm sum_nonneg single_le_sum mem_singleton card_insert_le)
open Set (Icc Ioo Ioi uIcc mem_ofPred_eq mem_sdiff sdiff_subset sdiff_eq_empty Ioo_subset_Icc_self uIcc_of_le InjOn)
open MeasureTheory hiding integral_const integral_neg integral_zero integral_const_mul
open intervalIntegral
open Function (update_self comp_def update_eq_self uncurry update update_of_ne comp_apply Periodic)
open Filter (Tendsto Eventually)
open Metric (closedBall mem_ball mem_closedBall isOpen_ball)
abbrev R₄ := Fin 4 → ℝ
abbrev C₃ := Fin 3 → ℂ
abbrev C₂ := ℂ × ℂ
abbrev Smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) := ContDiff ℝ ∞ f

private alias ctsConst := continuous_const
private alias smConst := contDiff_const
private alias smFst := contDiff_fst
private alias smSnd := contDiff_snd
private alias smId := contDiff_id

private lemma starNorm (z : ℂ) : star z * z = (normSq z : ℂ) := by rw [mul_comm,star_def,mul_conj]
private lemma zeroInUnit : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
private lemma cOR:Smooth ofRealCLM:=ofRealCLM.contDiff
private lemma cRE:Smooth reCLM:=reCLM.contDiff
private lemma cIM:Smooth imCLM:=imCLM.contDiff
private lemma cCJ:Smooth conjCLE:=conjCLE.contDiff
abbrev p9:=Matrix (Fin 4) (Fin 4) ℂ
abbrev U4:=Matrix.unitaryGroup (Fin 4) ℂ
def e6 (C:p9):Prop :=
  ∀ i j:Fin 4,∑ a:Fin 4,star (C a i)*C a j=if i=j then 1 else 0
lemma m1 (C:p9):C∈U4↔e6 C:=by
  rw [Matrix.mem_unitaryGroup_iff']
  constructor
  · intro h i j
    have hij:=congr_fun (congr_fun h i) j
    simpa [mul_apply,conjTranspose_apply,one_apply] using hij
  · intro h
    ext i j
    simpa [mul_apply,conjTranspose_apply,one_apply] using h i j
def m0 (σ:Equiv.Perm (Fin 3)):Fin 4→ Fin 4 :=
  fun i=>if h:i.val< 3 then (σ.symm ⟨i.val,h⟩).castSucc else 3
noncomputable def i9 (u v:Fin 4→ ℂ):Fin 6→ ℂ :=
  ![u 0*v 1 - u 1*v 0,
    u 2*v 3 - u 3*v 2,
    u 0*v 2 - u 2*v 0,
    u 3*v 1 - u 1*v 3,
    u 0*v 3 - u 3*v 0,
    u 1*v 2 - u 2*v 1]
noncomputable def f6 (a:Fin 6→ ℂ):Fin 7→ ℂ :=
  let s2:ℂ:=(sqrt 2:ℂ)
  ![0,
    (a 0+a 1)/s2,
    (a 0 - a 1)/(I*s2),
    (a 2+a 3)/s2,
    (a 2 - a 3)/(I*s2),
    (a 4+a 5)/s2,
    (a 4 - a 5)/(I*s2)]
noncomputable def m8 (C:p9):Frame :=
  assemble ![1,0,0,0,0,0,0]
    (fun k=>f6 (i9 (fun r=>C r k.castSucc) (fun r=>C r 3)))
private lemma aa:(sqrt 2:ℂ)≠0:=by
  exact_mod_cast (sqrt_pos.mpr (by norm_num:(0:ℝ)< 2)).ne'
private lemma cb:(sqrt 2:ℂ)^2=2:=by
  exact_mod_cast sq_sqrt (by norm_num:(0:ℝ)≤ 2)
private lemma am (a b:Fin 6→ ℂ) :
    ∑ r:Fin 7,star (f6 a r)*f6 b r=∑ m:Fin 6,star (a m)*b m:=by
  have hs2:(sqrt 2:ℂ)≠0:=aa
  have h2:(sqrt 2:ℂ)^2=2:=cb
  have h0:star (sqrt 2:ℂ)=(sqrt 2:ℂ):=by simp
  have h1:star I=-I:=by simp
  simp only [sum_univ_seven,sum_univ_six,f6,cons_val_zero,
    cons_val_one,cons_val,star_zero,zero_mul,zero_add,
    star_div₀,star_add,star_sub,star_mul',h0,h1]
  field_simp [hs2,I_ne_zero]
  ring_nf
  simp only [h2,I_sq]
  ring
private lemma x5 (a b:Fin 6→ ℂ) :
    ∑ r:Fin 7,star (f6 a r)*star (f6 b r) =
      star (a 0*b 1+a 1*b 0+a 2*b 3+a 3*b 2+a 4*b 5+a 5*b 4):=by
  have hs2:(sqrt 2:ℂ)≠0:=aa
  have h2:(sqrt 2:ℂ)^2=2:=cb
  have h0:star (sqrt 2:ℂ)=(sqrt 2:ℂ):=by simp
  have h1:star I=-I:=by simp
  simp only [sum_univ_seven,f6,cons_val_zero,
    cons_val_one,cons_val,star_zero,zero_mul,zero_add,
    star_div₀,star_add,star_sub,star_mul',h0,h1]
  field_simp [hs2,I_ne_zero]
  ring_nf
  simp only [h2,I_sq]
  ring
private lemma aw (u v w:Fin 4→ ℂ) :
    let a:=i9 u w
    let b:=i9 v w
    a 0*b 1+a 1*b 0+a 2*b 3+a 3*b 2+a 4*b 5+a 5*b 4=0:=by
  simp only [i9,cons_val_zero,cons_val_one,cons_val]
  ring
private lemma bw (u v w:Fin 4→ ℂ) :
    ∑ m:Fin 6,star (i9 u w m)*i9 v w m =
      (∑ r:Fin 4,star (u r)*v r)*(∑ r:Fin 4,star (w r)*w r) -
      (∑ r:Fin 4,star (u r)*w r)*(∑ r:Fin 4,star (w r)*v r):=by
  simp only [sum_univ_six,sum_univ_four,i9,cons_val_zero,
    cons_val_one,cons_val,star_sub,star_mul']
  ring
lemma cu {C:p9} (hC:e6 C):IsSource (m8 C):=by
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hv:∀ (k:Fin 3),
        ∑ r:Fin 7,star ((![1,0,0,0,0,0,0]:Fin 7→ ℂ) r) *
          f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r=0:=by
      intro k
      simp [sum_univ_seven,f6]
    have hvv:∀ (k l:Fin 3),
        ∑ r:Fin 7,
          star (f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r) *
          f6 (i9 (fun a=>C a l.castSucc) (fun a=>C a 3)) r =
        if k=l then 1 else 0:=by
      intro k l
      rw [am,bw]
      have hkl:=hC k.castSucc l.castSucc
      have h33:=hC 3 3
      have hk3:=hC k.castSucc 3
      have h3l:=hC 3 l.castSucc
      have h5:k.castSucc≠(3:Fin 4):=by fin_cases k <;> decide
      have h6:(3:Fin 4)≠l.castSucc:=by fin_cases l <;> decide
      rw [hkl,h33,hk3,h3l,if_pos rfl,if_neg h5,if_neg h6]
      have h3:(k.castSucc=l.castSucc)↔(k=l):=Fin.castSucc_inj
      simp [h3]
    have hvs:∀ (k l:Fin 3),
        ∑ r:Fin 7,
          star (f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r) *
          star (f6 (i9 (fun a=>C a l.castSucc) (fun a=>C a 3)) r)=0:=by
      intro k l
      rw [x5,aw,star_zero]
    have hsv:∀ (k l:Fin 3),
        ∑ r:Fin 7,
          f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r *
          f6 (i9 (fun a=>C a l.castSucc) (fun a=>C a 3)) r=0:=by
      intro k l
      have:=congr_arg star (hvs k l)
      simpa [star_sum,star_mul',mul_comm] using this
    have hss:∀ (k l:Fin 3),
        ∑ r:Fin 7,
          f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r *
          star (f6 (i9 (fun a=>C a l.castSucc) (fun a=>C a 3)) r) =
        if k=l then 1 else 0:=by
      intro k l
      have h:=hvv l k
      have h':∑ r:Fin 7,
          f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r *
          star (f6 (i9 (fun a=>C a l.castSucc) (fun a=>C a 3)) r) =
          if l=k then 1 else 0:=by
        simpa [mul_comm] using h
      rw [h']
      by_cases hkl:k=l
      · subst hkl;simp
      · have hlk:l≠k:=Ne.symm hkl;simp [hkl,hlk]
    have h12:∀ (k:Fin 3),
        ∑ r:Fin 7,star ((![1,0,0,0,0,0,0]:Fin 7→ ℂ) r) *
          star (f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r)=0:=by
      intro k
      simp [sum_univ_seven,f6]
    have h11:∀ (k:Fin 3),
        ∑ r:Fin 7,star (f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r) *
          (![1,0,0,0,0,0,0]:Fin 7→ ℂ) r=0:=by
      intro k
      simp [sum_univ_seven,f6]
    have h10:∀ (k:Fin 3),
        ∑ r:Fin 7,f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r *
          (![1,0,0,0,0,0,0]:Fin 7→ ℂ) r=0:=by
      intro k
      simp [sum_univ_seven,f6]
    let w:Fin 3→ Fin 7→ ℂ:=fun k =>
      f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3))
    have h0:∀ a,m8 C a 0=(![1,0,0,0,0,0,0]:Fin 7→ ℂ) a:=fun _=>rfl
    have h1:∀ (k:Fin 3) a,m8 C a (positiveIndex k)=w k a:=by
      intro k a;fin_cases k <;> rfl
    have h2:∀ (k:Fin 3) a,m8 C a (negativeIndex k)=star (w k a):=by
      intro k a;fin_cases k <;> rfl
    have h00:∑ a:Fin 7,star ((![1,0,0,0,0,0,0]:Fin 7→ ℂ) a) *
        (![1,0,0,0,0,0,0]:Fin 7→ ℂ) a=1:=by simp [sum_univ_seven]
    have h4:∀ idx:Fin 7,idx=0∨(∃ k:Fin 3,idx=positiveIndex k) ∨
        (∃ k:Fin 3,idx=negativeIndex k):=by
      intro idx;fin_cases idx
      · left;rfl
      · right;left;exact ⟨0,rfl⟩
      · right;left;exact ⟨1,rfl⟩
      · right;left;exact ⟨2,rfl⟩
      · right;right;exact ⟨0,rfl⟩
      · right;right;exact ⟨1,rfl⟩
      · right;right;exact ⟨2,rfl⟩
    rcases h4 i with rfl | ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    rcases h4 j with rfl | ⟨l,rfl⟩ | ⟨l,rfl⟩
    · simpa [h0] using h00
    · have hne:(0:Fin 7)≠positiveIndex l:=by fin_cases l <;> decide
      simpa [h0,h1,hne] using hv l
    · have hne:(0:Fin 7)≠negativeIndex l:=by fin_cases l <;> decide
      simpa [h0,h2,hne] using h12 l
    · have hne:positiveIndex k≠(0:Fin 7):=by fin_cases k <;> decide
      simpa [h0,h1,hne] using h11 k
    · have h3:positiveIndex k=positiveIndex l↔k=l:=by
        fin_cases k <;> fin_cases l <;> decide
      simpa [h1,h3] using hvv k l
    · have hne:positiveIndex k≠negativeIndex l:=by fin_cases k <;> fin_cases l <;> decide
      simpa [h1,h2,hne] using hvs k l
    · have hne:negativeIndex k≠(0:Fin 7):=by fin_cases k <;> decide
      simpa [h0,h2,hne] using h10 k
    · have hne:negativeIndex k≠positiveIndex l:=by fin_cases k <;> fin_cases l <;> decide
      simpa [h1,h2,hne] using hsv k l
    · have h3:negativeIndex k=negativeIndex l↔k=l:=by
        fin_cases k <;> fin_cases l <;> decide
      simpa [h2,h3] using hss k l
  · intro a
    fin_cases a <;> simp [m8,assemble]
  · intro a j
    fin_cases j <;> simp [m8,assemble,positiveIndex,negativeIndex]
lemma cr (C:p9) (t:Fin 4→ ℂ) :
    m8 (fun r c=>C r c*t c)=phase (m8 C) (fun k=>t k.castSucc*t 3):=by
  ext r c
  have h4:∀ k:Fin 3,
      i9 (fun a=>C a k.castSucc*t k.castSucc) (fun a=>C a 3*t 3) =
      fun m=>(t k.castSucc*t 3)*i9 (fun a=>C a k.castSucc) (fun a=>C a 3) m:=by
    intro k
    ext m
    fin_cases m <;> simp [i9] <;> ring
  have h3:∀ (z:ℂ) (a:Fin 6→ ℂ) (r:Fin 7),
      f6 (fun m=>z*a m) r=z*f6 a r:=by
    intro z a r
    fin_cases r <;> simp [f6] <;> ring
  have h0:=h4 0
  have h1:=h4 1
  have h2:=h4 2
  fin_cases c
  · rfl
  · change f6 (i9 (fun a=>C a (0:Fin 3).castSucc*t (0:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r=_
    rw [h0,h3];rfl
  · change f6 (i9 (fun a=>C a (1:Fin 3).castSucc*t (1:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r=_
    rw [h1,h3];rfl
  · change f6 (i9 (fun a=>C a (2:Fin 3).castSucc*t (2:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r=_
    rw [h2,h3];rfl
  · change star (f6 (i9 (fun a=>C a (0:Fin 3).castSucc*t (0:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r)=_
    rw [h0,h3];rfl
  · change star (f6 (i9 (fun a=>C a (1:Fin 3).castSucc*t (1:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r)=_
    rw [h1,h3];rfl
  · change star (f6 (i9 (fun a=>C a (2:Fin 3).castSucc*t (2:Fin 3).castSucc)
        (fun a=>C a 3*t 3)) r)=_
    rw [h2,h3];rfl
private lemma v9 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 0=v r:=rfl
private lemma q8 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 1=w 0 r:=rfl
private lemma q9 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 2=w 1 r:=rfl
private lemma q7 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 3=w 2 r:=rfl
private lemma v7 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 4=star (w 0 r):=rfl
private lemma v6 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 5=star (w 1 r):=rfl
private lemma v8 (v:Fin 7→ ℂ) (w:Fin 3→ Fin 7→ ℂ) (r:Fin 7) :
    assemble v w r 6=star (w 2 r):=rfl
lemma cv (C:p9) (σ:Equiv.Perm (Fin 3)) :
    m8 (fun r c=>C r (m0 σ c))=permuteSource (m8 C) σ:=by
  have h3:m0 σ 3=3:=by simp [m0]
  have hk:∀ k:Fin 3,m0 σ k.castSucc=(σ.symm k).castSucc:=by
    intro k;simp [m0,k.isLt]
  have h1:∀ (k:Fin 3) (r:Fin 7),
      m8 C r (positiveIndex k) =
      f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r:=by
    intro k r;fin_cases k
    · exact q8 _ _ r
    · exact q9 _ _ r
    · exact q7 _ _ r
  have h0:∀ (k:Fin 3) (r:Fin 7),
      f6 (i9 (fun a=>C a (m0 σ k.castSucc)) (fun a=>C a (m0 σ 3))) r =
      m8 C r (positiveIndex (σ.symm k)):=by
    intro k r;rw [h3,hk k,h1]
  ext r c
  fin_cases c
  · exact (v9 _ _ r).trans (v9 _ _ r).symm
  · change assemble _ _ r 1=assemble _ _ r 1
    rw [q8,q8,h0 0 r]
  · change assemble _ _ r 2=assemble _ _ r 2
    rw [q9,q9,h0 1 r]
  · change assemble _ _ r 3=assemble _ _ r 3
    rw [q7,q7,h0 2 r]
  · change assemble _ _ r 4=assemble _ _ r 4
    rw [v7,v7,h0 0 r]
  · change assemble _ _ r 5=assemble _ _ r 5
    rw [v6,v6,h0 1 r]
  · change assemble _ _ r 6=assemble _ _ r 6
    rw [v8,v8,h0 2 r]
noncomputable def z6:p9 ≃L[ℝ] (Fin 4→ Fin 4→ ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun:=fun M r c=>M r c
      invFun:=fun f=>Matrix.of f
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
lemma cs:Smooth m8:=by
  rw [Smooth,contDiff_pi]
  intro a
  erw [contDiff_pi]
  intro i
  have h0:∀ (r c:Fin 4),Smooth (fun C:p9=>C r c):=by
    intro r c
    exact (ContinuousLinearMap.proj (R:=ℝ) c).contDiff.comp
      ((ContinuousLinearMap.proj (R:=ℝ) r).contDiff.comp z6.contDiff)
  have hw:∀ (k:Fin 3) (m:Fin 6),
      Smooth (fun C:p9=>i9 (fun r=>C r k.castSucc) (fun r=>C r 3) m):=by
    intro k m
    fin_cases m <;> dsimp [i9] <;>
      exact ((h0 _ _).mul (h0 _ _)).sub ((h0 _ _).mul (h0 _ _))
  have hh:∀ (k:Fin 3) (r:Fin 7),
      Smooth (fun C:p9 =>
        f6 (i9 (fun a=>C a k.castSucc) (fun a=>C a 3)) r):=by
    intro k r
    fin_cases r <;> dsimp [f6]
    · exact smConst
    · exact ((hw k 0).add (hw k 1)).div_const _
    · exact ((hw k 0).sub (hw k 1)).div_const _
    · exact ((hw k 2).add (hw k 3)).div_const _
    · exact ((hw k 2).sub (hw k 3)).div_const _
    · exact ((hw k 4).add (hw k 5)).div_const _
    · exact ((hw k 4).sub (hw k 5)).div_const _
  have h1:Smooth (star:ℂ→ ℂ):=cCJ
  fin_cases i <;> dsimp [m8,assemble]
  · exact smConst
  · exact hh 0 a
  · exact hh 1 a
  · exact hh 2 a
  · exact h1.comp (hh 0 a)
  · exact h1.comp (hh 1 a)
  · exact h1.comp (hh 2 a)
lemma i1 (x y:Octonion) :
    octMul x y =
      ![x 0*y 0 - x 1*y 1 - x 2*y 2 - x 3*y 3 -
          (y 4*x 4+y 5*x 5+y 6*x 6+y 7*x 7),
        x 0*y 1+x 1*y 0+x 2*y 3 - x 3*y 2 -
          (y 4*x 5 - y 5*x 4 - y 6*x 7+y 7*x 6),
        x 0*y 2 - x 1*y 3+x 2*y 0+x 3*y 1 -
          (y 4*x 6+y 5*x 7 - y 6*x 4 - y 7*x 5),
        x 0*y 3+x 1*y 2 - x 2*y 1+x 3*y 0 -
          (y 4*x 7 - y 5*x 6+y 6*x 5 - y 7*x 4),
        y 4*x 0 - y 5*x 1 - y 6*x 2 - y 7*x 3 +
          (x 4*y 0+x 5*y 1+x 6*y 2+x 7*y 3),
        y 4*x 1+y 5*x 0+y 6*x 3 - y 7*x 2 +
          (-x 4*y 1+x 5*y 0 - x 6*y 3+x 7*y 2),
        y 4*x 2 - y 5*x 3+y 6*x 0+y 7*x 1 +
          (-x 4*y 2+x 5*y 3+x 6*y 0 - x 7*y 1),
        y 4*x 3+y 5*x 2 - y 6*x 1+y 7*x 0 +
          (-x 4*y 3 - x 5*y 2+x 6*y 1+x 7*y 0)]:=by
  have hq : ∀ a b c d : Quaternion ℝ,
      ![(a*c - star d*b).re,(a*c - star d*b).imI,(a*c - star d*b).imJ,(a*c - star d*b).imK,
        (d*a+b*star c).re,(d*a+b*star c).imI,(d*a+b*star c).imJ,(d*a+b*star c).imK] =
      ![a.re*c.re - a.imI*c.imI - a.imJ*c.imJ - a.imK*c.imK - (d.re*b.re+d.imI*b.imI+d.imJ*b.imJ+d.imK*b.imK),
        a.re*c.imI+a.imI*c.re+a.imJ*c.imK - a.imK*c.imJ - (d.re*b.imI - d.imI*b.re - d.imJ*b.imK+d.imK*b.imJ),
        a.re*c.imJ - a.imI*c.imK+a.imJ*c.re+a.imK*c.imI - (d.re*b.imJ+d.imI*b.imK - d.imJ*b.re - d.imK*b.imI),
        a.re*c.imK+a.imI*c.imJ - a.imJ*c.imI+a.imK*c.re - (d.re*b.imK - d.imI*b.imJ+d.imJ*b.imI - d.imK*b.re),
        d.re*a.re - d.imI*a.imI - d.imJ*a.imJ - d.imK*a.imK+(b.re*c.re+b.imI*c.imI+b.imJ*c.imJ+b.imK*c.imK),
        d.re*a.imI+d.imI*a.re+d.imJ*a.imK - d.imK*a.imJ+(-b.re*c.imI+b.imI*c.re - b.imJ*c.imK+b.imK*c.imJ),
        d.re*a.imJ - d.imI*a.imK+d.imJ*a.re+d.imK*a.imI+(-b.re*c.imJ+b.imI*c.imK+b.imJ*c.re - b.imK*c.imI),
        d.re*a.imK+d.imI*a.imJ - d.imJ*a.imI+d.imK*a.re+(-b.re*c.imK - b.imI*c.imJ+b.imJ*c.imI+b.imK*c.re)]:=by
    intro a b c d;ext k
    fin_cases k <;> simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
      Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> ring
  exact hq ⟨x 0,x 1,x 2,x 3⟩ ⟨x 4,x 5,x 6,x 7⟩ ⟨y 0,y 1,y 2,y 3⟩ ⟨y 4,y 5,y 6,y 7⟩
lemma bn (x:Octonion):octMul (coordinateAxis 0) x=x:=by
  ext a;rw [i1];fin_cases a <;> simp [coordinateAxis]
lemma l5 (x:Octonion):octMul x (coordinateAxis 0)=x:=by
  ext a;rw [i1];fin_cases a <;> simp [coordinateAxis]
lemma y3 (x y z:Octonion) :
    octMul (x+y) z=octMul x z+octMul y z:=by
  ext a;rw [i1,i1,i1];fin_cases a <;> simp [Pi.add_apply] <;> ring
lemma i4 (x y z:Octonion) :
    octMul x (y+z)=octMul x y+octMul x z:=by
  ext a;rw [i1,i1,i1];fin_cases a <;> simp [Pi.add_apply] <;> ring
lemma ar (c:ℝ) (x y:Octonion) :
    octMul (c•x) y=c•octMul x y:=by
  ext a;rw [i1,i1];fin_cases a <;> simp [Pi.smul_apply] <;> ring
lemma g9 (c:ℝ) (x y:Octonion) :
    octMul x (c•y)=c•octMul x y:=by
  ext a;rw [i1,i1];fin_cases a <;> simp [Pi.smul_apply] <;> ring
lemma d4 (x y:Octonion):dot x y=dot y x:=by
  simp only [dot];exact sum_congr rfl (fun _ _=>mul_comm _ _)
lemma e9 (x y z:Octonion):dot (x+y) z=dot x z+dot y z:=by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
lemma c6 (x y z:Octonion):dot x (y+z)=dot x y+dot x z:=by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]
lemma d8 (c:ℝ) (x y:Octonion):dot (c•x) y=c*dot x y:=by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
lemma b9 (c:ℝ) (x y:Octonion):dot x (c•y)=c*dot x y:=by
  rw [d4,d8,d4]
lemma cm (x:Octonion):0≤ dot x x :=
  sum_nonneg (fun _ _=>mul_self_nonneg _)
lemma c7 (u x y:Octonion) (hu0:u 0=0) :
    dot (octMul u x) y=-dot x (octMul u y):=by
  rw [i1,i1]
  simp [dot,sum_univ_eight,hu0]
  ring
lemma f9 (u x:Octonion) (hu0:u 0=0) :
    octMul u (octMul u x)=-(dot u u)•x:=by
  ext a
  rw [i1,i1]
  fin_cases a <;>
    simp [dot,sum_univ_eight,hu0] <;>
    ring
lemma n0 (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) :
    octMul a (octMul u y)+octMul u (octMul a y)=(-2*dot a u)•y:=by
  have h1:=f9 (a+u) y (by simp [ha0,hu0])
  have h2:=f9 a y ha0
  have h3:=f9 u y hu0
  have h0:dot (a+u) (a+u)=dot a a+2*dot a u+dot u u:=by
    rw [e9,c6,c6,d4 u a];ring
  rw [y3,y3,i4,i4,h2,h3,h0] at h1
  ext i
  have hi:=congr_fun h1 i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  linarith
lemma j1 (u x:Octonion) (hu0:u 0=0) :
    dot (octMul u x) (octMul u x)=dot u u*dot x x:=by
  rw [c7 u x (octMul u x) hu0,f9 u x hu0,
    b9]
  ring
lemma g5 (u x:Octonion) (hu0:u 0=0) (hx0:x 0=0) :
    (octMul u x) 0=-dot u x:=by
  rw [i1]
  simp [dot,sum_univ_eight,hu0,hx0]
  ring
lemma g8 (u x:Octonion) (hu0:u 0=0) (hx0:x 0=0) :
    dot u (octMul u x)=0:=by
  have h:=c7 u u x hu0
  have huu:octMul u u=-(dot u u)•coordinateAxis 0:=by
    have:=f9 u (coordinateAxis 0) hu0
    rwa [l5] at this
  rw [huu,d8] at h
  have hx:dot (coordinateAxis 0) x=x 0:=by
    simp [dot,coordinateAxis]
  rw [hx,hx0,mul_zero] at h
  linarith
noncomputable def j6 (u a y:Octonion):Octonion :=
  y - (dot y a/(1+dot a u))•(u+a)
noncomputable def u3 (a u y:Octonion):Octonion :=
  j6 u a y - octMul a (j6 u a (octMul u y))
lemma az (a u y:Octonion) (ha:dot a a=1)
    (hc:1+dot a u≠0):dot a (j6 u a y)=0:=by
  unfold j6
  rw [sub_eq_add_neg,c6,← neg_smul,b9,c6,ha,d4 a y]
  field_simp [hc]
  ring
lemma w9 (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) (hy0:y 0=0) :
    j6 u a y 0=0:=by
  simp [j6,ha0,hu0,hy0]
lemma z4 (a u y:Octonion) (ha:dot a a=1) (hu:dot u u=1)
    (huy:dot u y=0) (hc:1+dot a u≠0) :
    dot (j6 u a y) (j6 u a y)=dot y y:=by
  unfold j6
  have hua:dot (u+a) (u+a)=2+2*dot a u:=by
    rw [e9,c6,c6,ha,hu,d4 u a];ring
  rw [sub_eq_add_neg,e9,c6,c6,
    ← neg_smul,d8,b9,d8,b9,
    hua,c6,e9,d4 a y,d4 y u,huy]
  field_simp [hc]
  ring
lemma cl (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) (hy0:y 0=0)
    (ha:dot a a=1) (huy:dot u y=0) (hc:1+dot a u≠0) :
    u3 a u y 0=0:=by
  unfold u3
  simp only [Pi.sub_apply]
  have h1:j6 u a y 0=0:=w9 a u y ha0 hu0 hy0
  have h0:(octMul u y) 0=0:=by rw [g5 u y hu0 hy0,huy,neg_zero]
  have h2:j6 u a (octMul u y) 0=0:=w9 a u (octMul u y) ha0 hu0 h0
  have h3:dot a (j6 u a (octMul u y))=0 :=
    az a u (octMul u y) ha hc
  rw [h1,g5 a _ ha0 h2,h3]
  ring
lemma ck (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) (hy0:y 0=0)
    (ha:dot a a=1) (huy:dot u y=0) (hc:1+dot a u≠0) :
    dot a (u3 a u y)=0:=by
  unfold u3
  rw [sub_eq_add_neg,c6,az a u y ha hc]
  have h0:(octMul u y) 0=0:=by rw [g5 u y hu0 hy0,huy,neg_zero]
  have h2:j6 u a (octMul u y) 0=0:=w9 a u (octMul u y) ha0 hu0 h0
  have h3:dot a (octMul a (j6 u a (octMul u y)))=0:=g8 a _ ha0 h2
  rw [← neg_one_smul ℝ,b9,h3]
  ring
lemma cn (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) (ha:dot a a=1)
    (hu:dot u u=1) :
    u3 a u (octMul u y)=octMul a (u3 a u y):=by
  unfold u3
  rw [f9 u y hu0,hu,neg_one_smul]
  have h0:j6 u a (-y)=-j6 u a y:=by
    ext i;simp only [j6,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    have:dot (-y) a=-dot y a:=by
      rw [← neg_one_smul ℝ y,d8];ring
    rw [this];ring
  rw [h0,sub_eq_add_neg,sub_eq_add_neg,i4,
    ← neg_one_smul ℝ (j6 u a y),g9,
    ← neg_one_smul ℝ (octMul a (j6 u a (octMul u y))),g9,
    f9 a _ ha0,ha]
  ext i;simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul];ring
lemma bk (a u y:Octonion) (ha0:a 0=0) (hu0:u 0=0) (hy0:y 0=0)
    (ha:dot a a=1) (hu:dot u u=1) (huy:dot u y=0) (hc:1+dot a u≠0) :
    dot (u3 a u y) (u3 a u y) =
      2*(1+dot a u)*dot y y +
      2*((dot y a)^2+(dot y (octMul a u))^2)/(1+dot a u):=by
  set v:=j6 u a y
  set r2:=j6 u a (octMul u y)
  set w:=octMul a r2
  have hv2:dot v v=dot y y:=z4 a u y ha hu huy hc
  have h5:dot u (octMul u y)=0:=g8 u y hu0 hy0
  have hr2:dot r2 r2=dot y y:=by
    rw [z4 a u (octMul u y) ha hu h5 hc,j1 u y hu0,hu,one_mul]
  have hw2:dot w w=dot y y:=by
    rw [j1 a r2 ha0,ha,one_mul,hr2]
  have h1:dot y (octMul a (octMul u y))=-dot a u*dot y y:=by
    have h0:=n0 a u y ha0 hu0
    have h16:dot y (octMul u (octMul a y))=dot y (octMul a (octMul u y)):=by
      rw [d4,c7 u (octMul a y) y hu0,
        c7 a y (octMul u y) ha0,neg_neg,d4]
    have h11:=congr_arg (dot y) h0
    rw [c6,h16,b9] at h11
    linarith
  have h2:dot (u+a) (octMul a (octMul u y))=dot y a:=by
    rw [e9]
    have h6:dot a (octMul a (octMul u y))=0:=by
      apply g8 a _ ha0
      rw [g5 u y hu0 hy0,huy,neg_zero]
    have h10:dot u (octMul a (octMul u y))=dot y a:=by
      have h0:=congr_arg (dot u) (n0 a u y ha0 hu0)
      rw [c6,b9,huy,mul_zero] at h0
      have h3:dot u (octMul u (octMul a y))=-dot a y:=by
        rw [d4,c7 u (octMul a y) u hu0]
        have huu:octMul u u=-(dot u u)•coordinateAxis 0:=by
          have:=f9 u (coordinateAxis 0) hu0
          rwa [l5] at this
        rw [huu,hu,neg_one_smul,← neg_one_smul ℝ (coordinateAxis 0),b9,
          d4 (octMul a y) (coordinateAxis 0),
          show dot (coordinateAxis 0) (octMul a y)=(octMul a y) 0 by
            simp [dot,coordinateAxis],
          g5 a y ha0 hy0]
        ring
      rw [h3,d4 a y] at h0
      linarith
    rw [h6,h10,add_zero]
  have h3:dot v (octMul a (u+a))=dot y (octMul a u):=by
    rw [i4]
    have haa:octMul a a=-(dot a a)•coordinateAxis 0:=by
      have:=f9 a (coordinateAxis 0) ha0
      rwa [l5] at this
    rw [haa,ha,neg_one_smul,c6,← neg_one_smul ℝ (coordinateAxis 0),
      b9]
    have hv0:dot v (coordinateAxis 0)=0:=by
      rw [d4,show dot (coordinateAxis 0) v=v 0 by simp [dot,coordinateAxis]]
      exact w9 a u y ha0 hu0 hy0
    rw [hv0,mul_zero,add_zero]
    unfold v j6
    rw [sub_eq_add_neg,e9,← neg_smul,d8,e9]
    have h13:dot a (octMul a u)=0:=g8 a u ha0 hu0
    have h14:dot u (octMul a u)=0:=by
      have h:=c7 a u u ha0
      rw [d4] at h
      linarith
    rw [h14,h13,add_zero,mul_zero,add_zero]
  have h4:dot (octMul u y) a=dot y (octMul a u):=by
    rw [c7 u y a hu0]
    have h11:=congr_arg (dot y) (n0 a u (coordinateAxis 0) ha0 hu0)
    rw [l5,l5,c6,b9,
      d4 y (coordinateAxis 0),
      show dot (coordinateAxis 0) y=y 0 by simp [dot,coordinateAxis],hy0,mul_zero] at h11
    linarith
  have hvw:dot v w=-dot a u*dot y y -
      ((dot y a)^2+(dot y (octMul a u))^2)/(1+dot a u):=by
    have h15:w=octMul a (octMul u y) - (dot (octMul u y) a/(1+dot a u))•octMul a (u+a):=by
      unfold w r2 j6
      rw [sub_eq_add_neg,i4,← neg_smul,g9,neg_smul,← sub_eq_add_neg]
    rw [h15,sub_eq_add_neg,c6,← neg_smul,b9,h3,h4]
    have h12:dot v (octMul a (octMul u y)) =
        -dot a u*dot y y - (dot y a)^2/(1+dot a u):=by
      unfold v j6
      rw [sub_eq_add_neg,e9,← neg_smul,d8,h1,h2]
      ring
    rw [h12]
    ring
  change dot (v - w) (v - w)=_
  rw [sub_eq_add_neg,e9,c6,c6,
    ← neg_one_smul ℝ w,d8,b9,d8,b9,
    d4 w v,hv2,hw2,hvw]
  ring
noncomputable def i6 (u:Octonion):Matrix (Fin 8) (Fin 8) ℝ :=
  fun a b=>octMul u (coordinateAxis b) a
lemma k6 (u x:Octonion):(i6 u).mulVec x=octMul u x:=by
  have hx:x=∑ b:Fin 8,x b•coordinateAxis b:=by
    ext i;simp [coordinateAxis,Finset.sum_apply]
  conv_rhs=>rw [hx]
  have h0:∀ (s:Finset (Fin 8)),
      octMul u (∑ b∈s,x b•coordinateAxis b)=∑ b∈s,x b•octMul u (coordinateAxis b):=by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      ext a;rw [i1];fin_cases a <;> simp
    | cons b s hb ih =>
      rw [Finset.sum_cons,Finset.sum_cons,i4,g9,ih]
  rw [h0]
  ext a
  simp [mulVec,dotProduct,i6,mul_comm,Finset.sum_apply]
noncomputable def ay (u:Octonion):Matrix (Fin 8) (Fin 8) ℝ :=
  1 - Matrix.vecMulVec (coordinateAxis 0) (coordinateAxis 0) - Matrix.vecMulVec u u
private lemma bf:octMul (coordinateAxis 1) (coordinateAxis 2)=coordinateAxis 3:=by
  ext a;rw [i1];fin_cases a <;> simp [coordinateAxis]
private lemma bg:octMul (coordinateAxis 1) (coordinateAxis 4)=coordinateAxis 5:=by
  ext a;rw [i1];fin_cases a <;> simp [coordinateAxis]
private lemma bh:octMul (coordinateAxis 1) (coordinateAxis 6)=-coordinateAxis 7:=by
  ext a;rw [i1];fin_cases a <;> simp [coordinateAxis]
private lemma i5 (i j:Fin 8) :
    dot (coordinateAxis i) (coordinateAxis j)=if i=j then 1 else 0:=by
  by_cases hij:i=j
  · subst hij;simp [dot,coordinateAxis]
  · simp [dot,coordinateAxis,hij,Ne.symm hij]
private lemma ap {A:Octonion ≃ₗ[ℝ] Octonion}
    (hmul:∀ x y,A (octMul x y)=octMul (A x) (A y)) :
    A (coordinateAxis 0)=coordinateAxis 0:=by
  have h:=hmul (coordinateAxis 0) (A.symm (coordinateAxis 0))
  rw [bn,LinearEquiv.apply_symm_apply,l5] at h
  exact h.symm
lemma j0 {f:OctonionFlag} (hf:IsOctonionFlag f):f.1 0=0:=by
  rcases hf with ⟨A,hmul,hdot,hu,_⟩
  have h0:A (coordinateAxis 0)=coordinateAxis 0:=ap hmul
  have hd:=hdot (coordinateAxis 1) (coordinateAxis 0)
  rw [← hu,h0,i5] at hd
  have h1:dot f.1 (coordinateAxis 0)=f.1 0:=by simp [dot,coordinateAxis]
  rw [h1] at hd
  simpa using hd
lemma j2 {f:OctonionFlag} (hf:IsOctonionFlag f):dot f.1 f.1=1:=by
  rcases hf with ⟨A,_,hdot,hu,_⟩
  rw [hu,hdot,i5]
  simp only [↓reduceIte]
lemma y6 {f:OctonionFlag} (hf:IsOctonionFlag f) (i:Fin 3) (a b:Fin 8) :
    f.2 i a b=f.2 i b a:=by
  rcases hf with ⟨A,_,_,_,hP⟩
  rw [hP i a b,hP i b a];ring
lemma s7 {f:OctonionFlag} (hf:IsOctonionFlag f) (i j:Fin 3) :
    Matrix.of (f.2 i)*Matrix.of (f.2 j) =
      if i=j then Matrix.of (f.2 i) else 0:=by
  rcases hf with ⟨A,_,hdot,_,hP⟩
  ext a b
  simp only [mul_apply,of_apply,hP]
  set x:=fun k:Fin 3=>A (coordinateAxis (![2,4,6] k))
  set y:=fun k:Fin 3=>A (coordinateAxis (![3,5,7] k))
  have hxx:∀ k l:Fin 3,∑ c:Fin 8,x k c*x l c=if k=l then 1 else 0:=by
    intro k l
    change dot (x k) (x l)=_
    rw [hdot,i5]
    fin_cases k <;> fin_cases l <;> simp
  have hyy:∀ k l:Fin 3,∑ c:Fin 8,y k c*y l c=if k=l then 1 else 0:=by
    intro k l
    change dot (y k) (y l)=_
    rw [hdot,i5]
    fin_cases k <;> fin_cases l <;> simp
  have hxy:∀ k l:Fin 3,∑ c:Fin 8,x k c*y l c=0:=by
    intro k l
    change dot (x k) (y l)=0
    rw [hdot,i5]
    fin_cases k <;> fin_cases l <;> simp
  have hyx:∀ k l:Fin 3,∑ c:Fin 8,y k c*x l c=0:=by
    intro k l
    simpa [mul_comm] using hxy l k
  have h0 :
      ∑ c:Fin 8,(x i a*x i c+y i a*y i c)*(x j c*x j b+y j c*y j b) =
      x i a*x j b*(∑ c,x i c*x j c) +
      x i a*y j b*(∑ c,x i c*y j c) +
      y i a*x j b*(∑ c,y i c*x j c) +
      y i a*y j b*(∑ c,y i c*y j c):=by
    simp only [mul_sum]
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl (fun c _=>by ring)
  rw [h0,hxx,hyy,hxy,hyx]
  split_ifs with hij
  · subst hij;simp [hP];ring
  · simp
lemma co {f:OctonionFlag} (hf:IsOctonionFlag f) :
    ∑ i:Fin 3,Matrix.of (f.2 i)=ay f.1:=by
  rcases hf with ⟨A,hmul,hdot,hu,hP⟩
  have h0:A (coordinateAxis 0)=coordinateAxis 0:=ap hmul
  let M:Matrix (Fin 8) (Fin 8) ℝ:=Matrix.of (fun a k=>A (coordinateAxis k) a)
  have h1:Mᵀ*M=1:=by
    ext i j
    simp only [mul_apply,transpose_apply,M,of_apply,one_apply]
    change dot (A (coordinateAxis i)) (A (coordinateAxis j))=_
    rw [hdot,i5]
  have h2:M*Mᵀ=1:=mul_eq_one_comm.mp h1
  ext a b
  have hab:=congr_fun (congr_fun h2 a) b
  simp only [mul_apply,transpose_apply,M,of_apply,one_apply,
    sum_univ_eight] at hab
  simp only [Matrix.sum_apply,sum_univ_three,of_apply,ay,Matrix.sub_apply,
    one_apply,vecMulVec_apply,hP,hu,cons_val_zero,cons_val_one,
    cons_val]
  have h0a:A (coordinateAxis 0) a=coordinateAxis 0 a:=congr_fun h0 a
  have h0b:A (coordinateAxis 0) b=coordinateAxis 0 b:=congr_fun h0 b
  rw [h0a,h0b] at hab
  linarith
lemma o9 {f:OctonionFlag} (hf:IsOctonionFlag f) (i:Fin 3) :
    ∃ x:Octonion,dot x x=1∧(Matrix.of (f.2 i)).mulVec x=x ∧
      ∀ a b:Fin 8,f.2 i a b=x a*x b+(octMul f.1 x) a*(octMul f.1 x) b:=by
  rcases hf with ⟨A,hmul,hdot,hu,hP⟩
  refine ⟨A (coordinateAxis (![2,4,6] i)),?_,?_,?_⟩
  · rw [hdot,i5];simp only [↓reduceIte]
  · ext a
    simp only [mulVec,dotProduct,of_apply,hP]
    have h1:∑ c:Fin 8,(A (coordinateAxis (![2,4,6] i)) a*A (coordinateAxis (![2,4,6] i)) c +
        A (coordinateAxis (![3,5,7] i)) a*A (coordinateAxis (![3,5,7] i)) c) *
        A (coordinateAxis (![2,4,6] i)) c =
        A (coordinateAxis (![2,4,6] i)) a*dot (A (coordinateAxis (![2,4,6] i))) (A (coordinateAxis (![2,4,6] i))) +
        A (coordinateAxis (![3,5,7] i)) a*dot (A (coordinateAxis (![3,5,7] i))) (A (coordinateAxis (![2,4,6] i))):=by
      simp only [dot,mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun c _=>by ring)
    rw [h1,hdot,hdot,i5,i5]
    fin_cases i <;> simp
  · intro a b
    rw [hP i a b,hu,← hmul]
    fin_cases i
    · simp [bf]
    · simp [bg]
    · simp [bh]
lemma o0 {f:OctonionFlag} (hf:IsOctonionFlag f) (i:Fin 3) :
    Matrix.of (f.2 i)*i6 f.1=i6 f.1*Matrix.of (f.2 i):=by
  rcases o9 hf i with ⟨x,_,_,hP⟩
  have hu0:f.1 0=0:=j0 hf
  have hu1:dot f.1 f.1=1:=j2 hf
  have hJJ:octMul f.1 (octMul f.1 x)=-x:=by
    rw [f9 f.1 x hu0,hu1,neg_one_smul]
  ext a b
  have hL:(Matrix.of (f.2 i)*i6 f.1) a b =
      x a*dot x (octMul f.1 (coordinateAxis b)) +
      (octMul f.1 x) a*dot (octMul f.1 x) (octMul f.1 (coordinateAxis b)):=by
    simp only [mul_apply,of_apply,hP,i6,dot,mul_sum,← sum_add_distrib]
    exact sum_congr rfl (fun c _=>by ring)
  have hR:(i6 f.1*Matrix.of (f.2 i)) a b =
      (octMul f.1 x) a*x b+(octMul f.1 (octMul f.1 x)) a*(octMul f.1 x) b:=by
    have h0:∀ y:Octonion,∑ c:Fin 8,i6 f.1 a c*y c=(octMul f.1 y) a:=by
      intro y
      have:=congr_fun (k6 f.1 y) a
      simpa [mulVec,dotProduct] using this
    simp only [mul_apply,of_apply,hP]
    calc ∑ c:Fin 8,i6 f.1 a c*(x c*x b+octMul f.1 x c*octMul f.1 x b)
       =(∑ c,i6 f.1 a c*x c)*x b +
          (∑ c,i6 f.1 a c*octMul f.1 x c)*octMul f.1 x b:=by
            simp only [sum_mul,← sum_add_distrib]
            exact sum_congr rfl (fun c _=>by ring)
      _=(octMul f.1 x) a*x b+(octMul f.1 (octMul f.1 x)) a*(octMul f.1 x) b:=by
            rw [h0,h0]
  rw [hL,hR,hJJ]
  have hd1:dot x (octMul f.1 (coordinateAxis b))=-(octMul f.1 x) b:=by
    rw [← neg_eq_iff_eq_neg,← c7 f.1 x (coordinateAxis b) hu0]
    simp [dot,coordinateAxis]
  have hd2:dot (octMul f.1 x) (octMul f.1 (coordinateAxis b))=x b:=by
    rw [d4,c7 f.1 (coordinateAxis b) (octMul f.1 x) hu0,
      d4,hJJ,← neg_one_smul ℝ x,d8]
    have hxb:dot x (coordinateAxis b)=x b:=by simp [dot,coordinateAxis]
    rw [hxb];ring
  rw [hd1,hd2]
  simp only [Pi.neg_apply]
  ring
lemma n9 {f:OctonionFlag} (hf:IsOctonionFlag f) (i:Fin 3)
    (s:Octonion) (hs:dot s s=1)
    (hPs:(Matrix.of (f.2 i)).mulVec s=s) :
    ∀ a b:Fin 8,f.2 i a b=s a*s b+(octMul f.1 s) a*(octMul f.1 s) b:=by
  rcases o9 hf i with ⟨x,hx,_,hP⟩
  have hu0:f.1 0=0:=j0 hf
  have hu1:dot f.1 f.1=1:=j2 hf
  have hJJ:octMul f.1 (octMul f.1 x)=-x:=by
    rw [f9 f.1 x hu0,hu1,neg_one_smul]
  have h0:dot (octMul f.1 x) (octMul f.1 x)=1:=by
    rw [j1 f.1 x hu0,hu1,hx,mul_one]
  have h3:dot x (octMul f.1 x)=0:=by
    have h:=c7 f.1 x x hu0
    rw [d4] at h;linarith
  set c1:=dot x s
  set c2:=dot (octMul f.1 x) s
  have h1:s=c1•x+c2•octMul f.1 x:=by
    ext a
    have ha:=congr_fun hPs a
    simp only [mulVec,dotProduct,of_apply,hP,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,c1,c2,dot] at ha ⊢
    rw [← ha]
    simp only [sum_mul,← sum_add_distrib]
    exact sum_congr rfl (fun c _=>by ring)
  have h4:c1^2+c2^2=1:=by
    have:=hs
    rw [h1,e9,c6,c6,
      d8,b9,d8,b9,
      d8,b9,d8,b9,
      d4 (octMul f.1 x) x,hx,h0,h3] at this
    linarith
  have h2:octMul f.1 s=(-c2)•x+c1•octMul f.1 x:=by
    rw [h1,i4,g9,g9,hJJ]
    ext a;simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul];ring
  intro a b
  rw [hP a b,h2,h1]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (x a*x b+octMul f.1 x a*octMul f.1 x b)*(-h4)
abbrev bl:=Matrix (Fin 8) (Fin 8) ℝ
noncomputable def z5:bl ≃L[ℝ] (Fin 8→ Fin 8→ ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun:=fun M r c=>M r c
      invFun:=fun f=>Matrix.of f
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
noncomputable def a8 {n:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f:(Fin n→ ℝ)→ F) (x:Fin n→ ℝ) (a:Fin n):F :=
  fderiv ℝ f x (single a 1)
lemma m9 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m:WithTop ℕ∞} {A:E→ bl} :
    ContDiff ℝ m A↔∀ r c:Fin 8,ContDiff ℝ m (fun y=>A y r c):=by
  constructor
  · intro hA r c
    have h1:ContDiff ℝ m (fun y=>z5 (A y)):=z5.contDiff.comp hA
    exact (contDiff_pi.mp ((contDiff_pi.mp h1) r)) c
  · intro h
    have h1:ContDiff ℝ m (fun y=>z5 (A y)):=by
      erw [contDiff_pi];intro r;erw [contDiff_pi];intro c;exact h r c
    have h2:ContDiff ℝ m (fun y=>z5.symm (z5 (A y))):=z5.symm.contDiff.comp h1
    simpa using h2
lemma o5 {n:ℕ} {f g:(Fin n→ ℝ)→ ℝ} {x:Fin n→ ℝ}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (a:Fin n) :
    a8 (fun y=>f y*g y) x a=a8 f x a*g x+f x*a8 g x a:=by
  simp only [a8,fderiv_fun_mul hf hg,FunLike.coe_add,FunLike.coe_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
lemma cc {n:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:(Fin n→ ℝ)→ F} {x:Fin n→ ℝ}
    (hf:ContDiffAt ℝ 2 f x) (a b:Fin n) :
    a8 (fun y=>a8 f y b) x a=a8 (fun y=>a8 f y a) x b:=by
  have h1:∀ c:Fin n,
      a8 (fun y=>a8 f y c) x a=fderiv ℝ (fderiv ℝ f) x (single a 1) (single c 1):=by
    intro c
    have hd:DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num:(1:WithTop ℕ∞)+1≤ 2)).differentiableAt (by norm_num)
    simp only [a8]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2:a8 (fun y=>a8 f y a) x b =
      fderiv ℝ (fderiv ℝ f) x (single b 1) (single a 1):=by
    have hd:DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num:(1:WithTop ℕ∞)+1≤ 2)).differentiableAt (by norm_num)
    simp only [a8]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1 b,h2]
  exact hf.isSymmSndFDerivAt (by norm_num:minSmoothness ℝ 2≤ 2) (single a 1) (single b 1)
lemma h7 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v:E→ Octonion} (hu:Smooth u) (hv:Smooth v) :
    Smooth (fun y=>octMul (u y) (v y)):=by
  have hc:∀ k,Smooth (fun y=>u y k):=fun k=>(contDiff_pi.mp hu) k
  have hd:∀ k,Smooth (fun y=>v y k):=fun k=>(contDiff_pi.mp hv) k
  rw [Smooth,contDiff_pi];intro a
  simp only [i1]
  fin_cases a <;> dsimp <;> fun_prop
noncomputable abbrev z2 {n:ℕ} (g:(Fin n→ ℝ)→ OctonionFlag) (x:Fin n→ ℝ):Octonion:=(g x).1
noncomputable abbrev ba {n:ℕ} (g:(Fin n→ ℝ)→ OctonionFlag) (i:Fin 3) (x:Fin n→ ℝ):bl :=
  Matrix.of ((g x).2 i)
noncomputable abbrev cx {n:ℕ} (g:(Fin n→ ℝ)→ OctonionFlag) (x:Fin n→ ℝ):bl:=i6 (z2 g x)
lemma bz {n:ℕ} {g:(Fin n→ ℝ)→ OctonionFlag} (hg:Smooth g) (i:Fin 3) :
    Smooth (ba g i):=by
  rw [Smooth,m9];intro r c
  exact (contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp (smSnd.comp hg)) i)) r)) c
lemma v5 {n:ℕ} {f:(Fin n→ ℝ)→ ℝ} {x:Fin n→ ℝ}
    {k:Fin n} {t:ℝ} (hf:DifferentiableAt ℝ f (update x k t)) :
    HasDerivAt (fun s=>f (update x k s)) (a8 f (update x k t) k) t:=by
  have h0:HasDerivAt (fun s:ℝ=>update x k s) (single k (1:ℝ)) t:=by
    rw [hasDerivAt_pi]
    intro j
    by_cases hjk:j=k
    · subst hjk
      simp only [update_self,Pi.single_eq_same]
      exact hasDerivAt_id t
    · simp only [update_of_ne hjk,Pi.single_eq_of_ne hjk]
      exact hasDerivAt_const t (x j)
  exact hf.hasFDerivAt.comp_hasDerivAt t h0
lemma l0 {a b c d:ℝ} (hab:a≤ b) (hcd:c≤ d)
    {f:ℝ→ ℝ→ ℝ}
    (hf:ContinuousOn (uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b,∫ y in c..d,f x y)=∫ y in c..d,∫ x in a..b,f x y:=by
  rw [integral_of_le hab,integral_of_le hcd]
  simp_rw [integral_of_le hcd,integral_of_le hab]
  have h0:Integrable (uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod
       (volume.restrict (Set.Ioc c d))):=by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact integral_integral_swap h0
lemma e2 {n:ℕ} {f:(Fin n→ ℝ)→ ℝ} (hf:Smooth f) (k:Fin n) :
    Continuous (fun x=>a8 f x k):=by
  have h1:Smooth (fun x=>fderiv ℝ f x (single k (1:ℝ))) :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply smConst
  exact h1.continuous
lemma i3 {a b c d:ℝ} {f:ℝ→ ℝ→ ℝ}
    (hf:Continuous (uncurry f)) :
    (∫ x in a..b,∫ y in c..d,f x y)=∫ y in c..d,∫ x in a..b,f x y:=by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact l0 hab hcd hf.continuousOn
  · rw [integral_symm d c]
    simp_rw [integral_symm d c,integral_neg]
    exact congr_arg Neg.neg (l0 hab hdc hf.continuousOn)
  · rw [integral_symm b a]
    simp_rw [integral_symm b a,integral_neg]
    exact congr_arg Neg.neg (l0 hba hcd hf.continuousOn)
  · rw [integral_symm b a,integral_symm d c]
    simp_rw [integral_symm d c,integral_symm b a,
      integral_neg,neg_neg]
    exact l0 hba hdc hf.continuousOn
lemma j3 {n:ℕ} {f:(Fin n→ ℝ)→ ℝ} (hf:Smooth f)
    (x:Fin n→ ℝ) (k:Fin n) (a b:ℝ) :
    (∫ t in a..b,a8 f (update x k t) k) =
      f (update x k b) - f (update x k a):=by
  have hd:∀ t∈uIcc a b,
      HasDerivAt (fun s=>f (update x k s)) (a8 f (update x k t) k) t :=
    fun t _=>v5 (hf.differentiable (by simp) _)
  have hc:Continuous (fun t:ℝ=>a8 f (update x k t) k) :=
    (e2 hf k).comp (continuous_pi fun j=>by
      by_cases hjk:j=k
      · subst hjk
        have heq:(fun t:ℝ=>update x j t j)=id:=by ext t;simp
        rw [heq];exact continuous_id
      · have heq:(fun t:ℝ=>update x k t j)=fun _=>x j:=by
          ext t;exact update_of_ne hjk t x
        rw [heq];exact ctsConst)
  exact integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)
lemma af {a0 b0 a1 b1 a2 b2 a3 b3:ℝ} {f:R₄ → ℝ} (hf:Smooth f) :
    (∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x2 in a2..b2,∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 3) =
      ∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x2 in a2..b2,(f ![x0,x1,x2,b3] - f ![x0,x1,x2,a3]):=by
  refine integral_congr (fun x0 _=>integral_congr (fun x1 _ =>
    integral_congr (fun x2 _=>?_)))
  have h:=j3 hf ![x0,x1,x2,0] 3 a3 b3
  have heq:∀ s,update ![x0,x1,x2,0] 3 s=![x0,x1,x2,s]:=fun s=>by ext j;fin_cases j <;> simp
  simpa only [heq] using h
lemma ac {a0 b0 a1 b1 a2 b2 a3 b3:ℝ} {f:R₄ → ℝ} (hf:Smooth f) :
    (∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x2 in a2..b2,∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 2) =
      ∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x3 in a3..b3,(f ![x0,x1,b2,x3] - f ![x0,x1,a2,x3]):=by
  refine integral_congr (fun x0 _=>integral_congr (fun x1 _=>?_))
  have hc:Continuous (uncurry fun x2 x3=>a8 f ![x0,x1,x2,x3] 2) :=
    (e2 hf 2).comp (continuous_pi fun j=>by
      fin_cases j <;> [exact ctsConst;exact ctsConst;exact continuous_fst;exact continuous_snd])
  rw [i3 hc]
  refine integral_congr (fun x3 _=>?_)
  have h:=j3 hf ![x0,x1,0,x3] 2 a2 b2
  have heq:∀ s,update ![x0,x1,0,x3] 2 s=![x0,x1,s,x3]:=fun s=>by ext j;fin_cases j <;> simp
  simpa only [heq] using h
lemma z8 {a0 b0 a1 b1 a2 b2 a3 b3:ℝ} {f:R₄ → ℝ} (hf:Smooth f) :
    (∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x2 in a2..b2,∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 1) =
      ∫ x0 in a0..b0,∫ x2 in a2..b2,∫ x3 in a3..b3,(f ![x0,b1,x2,x3] - f ![x0,a1,x2,x3]):=by
  refine integral_congr (fun x0 _=>?_)
  have hc:Continuous (uncurry fun (p:ℝ × ℝ) (x3:ℝ)=>a8 f ![x0,p.1,p.2,x3] 1) :=
    (e2 hf 1).comp (continuous_pi fun j=>by
      fin_cases j
      · exact ctsConst
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd)
  have h0:Continuous (uncurry fun x1 x2=>∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 1) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc a3 b3
  rw [i3 h0]
  refine integral_congr (fun x2 _=>?_)
  have h1:Continuous (uncurry fun x1 x3=>a8 f ![x0,x1,x2,x3] 1) :=
    (e2 hf 1).comp (continuous_pi fun j=>by
      fin_cases j <;> [exact ctsConst;exact continuous_fst;exact ctsConst;exact continuous_snd])
  rw [i3 h1]
  refine integral_congr (fun x3 _=>?_)
  have h:=j3 hf ![x0,0,x2,x3] 1 a1 b1
  have heq:∀ s,update ![x0,0,x2,x3] 1 s=![x0,s,x2,x3]:=fun s=>by ext j;fin_cases j <;> simp
  simpa only [heq] using h
lemma ae {a0 b0 a1 b1 a2 b2 a3 b3:ℝ} {f:R₄ → ℝ} (hf:Smooth f) :
    (∫ x0 in a0..b0,∫ x1 in a1..b1,∫ x2 in a2..b2,∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 0) =
      ∫ x1 in a1..b1,∫ x2 in a2..b2,∫ x3 in a3..b3,(f ![b0,x1,x2,x3] - f ![a0,x1,x2,x3]):=by
  have hc4:Continuous (uncurry fun (p:(ℝ × ℝ) × ℝ) (x3:ℝ)=>a8 f ![p.1.1,p.1.2,p.2,x3] 0) :=
    (e2 hf 0).comp (continuous_pi fun j=>by
      fin_cases j
      · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd)
  have hc3:Continuous (uncurry fun (p:ℝ × ℝ) (x2:ℝ) =>
      ∫ x3 in a3..b3,a8 f ![p.1,p.2,x2,x3] 0) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc4 a3 b3
  have hc2:Continuous (uncurry fun x0 x1 =>
      ∫ x2 in a2..b2,∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 0) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hc3 a2 b2
  rw [i3 hc2]
  refine integral_congr (fun x1 _=>?_)
  have h0:Continuous (uncurry fun (p:ℝ × ℝ) (x3:ℝ)=>a8 f ![p.1,x1,p.2,x3] 0) :=
    (e2 hf 0).comp (continuous_pi fun j=>by
      fin_cases j
      · exact continuous_fst.comp continuous_fst
      · exact ctsConst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd)
  have h1:Continuous (uncurry fun x0 x2=>∫ x3 in a3..b3,a8 f ![x0,x1,x2,x3] 0) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) h0 a3 b3
  rw [i3 h1]
  refine integral_congr (fun x2 _=>?_)
  have h2:Continuous (uncurry fun x0 x3=>a8 f ![x0,x1,x2,x3] 0) :=
    (e2 hf 0).comp (continuous_pi fun j=>by
      fin_cases j <;> [exact continuous_fst;exact ctsConst;exact ctsConst;exact continuous_snd])
  rw [i3 h2]
  refine integral_congr (fun x3 _=>?_)
  have h:=j3 hf ![0,x1,x2,x3] 0 a0 b0
  have heq:∀ s,update ![0,x1,x2,x3] 0 s=![s,x1,x2,x3]:=fun s=>by ext j;fin_cases j <;> simp
  simpa only [heq] using h
lemma k3 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n:WithTop ℕ∞} {A:E→ p9} :
    ContDiff ℝ n A↔∀ r c:Fin 4,ContDiff ℝ n (fun x=>A x r c):=by
  constructor
  · intro h r c
    exact (ContinuousLinearMap.proj (R:=ℝ) c).contDiff.comp
      ((ContinuousLinearMap.proj (R:=ℝ) r).contDiff.comp (z6.contDiff.comp h))
  · intro h
    have h1:ContDiff ℝ n (fun x=>z6 (A x)) :=
      contDiff_pi.mpr (fun r=>contDiff_pi.mpr (fun c=>h r c))
    have heq:A=z6.symm∘(fun x=>z6 (A x)):=by ext x r c;rfl
    rw [heq]
    exact z6.symm.contDiff.comp h1
lemma bj {A B:p9} (hA:e6 A) (hB:e6 B):e6 (A*B):=by
  rw [← m1] at hA hB ⊢
  exact mul_mem hA hB
lemma hasDerivAt_update_pderiv' {n:ℕ} {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f:(Fin n→ ℝ)→ F} {x:Fin n→ ℝ} (hf:DifferentiableAt ℝ f x) (k:Fin n) :
    HasDerivAt (fun s:ℝ=>f (update x k s)) (a8 f x k) (x k):=by
  have h0:HasDerivAt (fun s:ℝ=>update x k s) (single k (1:ℝ)) (x k):=by
    rw [hasDerivAt_pi];intro j
    by_cases hjk:j=k
    · subst hjk;simp [update_self,Pi.single_eq_same];exact hasDerivAt_id _
    · simp [update_of_ne hjk,Pi.single_eq_of_ne hjk];exact hasDerivAt_const _ _
  have hfd:HasFDerivAt f (fderiv ℝ f x) (update x k (x k)):=by
    rw [update_eq_self];exact hf.hasFDerivAt
  exact hfd.comp_hasDerivAt (x k) h0
noncomputable def l8 (a b:Fin 4) (θ φ:ℝ):p9 :=
  Matrix.of fun r c =>
    if r=a∧c=a then (cos (θ/2):ℂ)
    else if r=a∧c=b then -(sin (θ/2):ℂ)*exp (-(φ:ℂ)*I)
    else if r=b∧c=a then (sin (θ/2):ℂ)*exp ((φ:ℂ)*I)
    else if r=b∧c=b then (cos (θ/2):ℂ)
    else if r=c then 1 else 0
lemma x4 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b:Fin 4) {θ φ:E→ ℝ} (hθ:Smooth θ) (hφ:Smooth φ) :
    Smooth (fun x=>l8 a b (θ x) (φ x)):=by
  rw [Smooth,k3]
  intro r c
  simp only [l8,of_apply]
  have h0:Smooth (fun x=>(cos (θ x/2):ℂ)) :=
    cOR.comp (contDiff_cos.comp (hθ.div_const 2))
  have h1:Smooth (fun x=>(sin (θ x/2):ℂ)) :=
    cOR.comp (contDiff_sin.comp (hθ.div_const 2))
  have h2:Smooth (fun x=>exp ((φ x:ℂ)*I)) :=
    contDiff_exp.comp ((cOR.comp hφ).mul smConst)
  have h3:Smooth (fun x=>exp (-(φ x:ℂ)*I)) :=
    contDiff_exp.comp (((cOR.comp hφ).neg).mul smConst)
  split_ifs
  · exact h0
  · exact h1.neg.mul h3
  · exact h1.mul h2
  · exact h0
  · exact smConst
  · exact smConst
lemma s4 (a b:Fin 4) (hab:a≠b) (θ φ:ℝ):e6 (l8 a b θ φ):=by
  intro i j
  have h0:exp (-(φ:ℂ)*I)*exp ((φ:ℂ)*I)=1:=by
    rw [← exp_add];simp
  have h1:star (exp ((φ:ℂ)*I))=exp (-(φ:ℂ)*I):=by
    simp only [star_def,← exp_conj,map_mul,conj_ofReal,conj_I];ring_nf
  have h3:star (exp (-(φ:ℂ)*I))=exp ((φ:ℂ)*I):=by
    simp only [star_def,← exp_conj,map_mul,map_neg,conj_ofReal,conj_I];ring_nf
  have h4:(cos (θ/2):ℂ)*(cos (θ/2):ℂ)+(sin (θ/2):ℂ)*(sin (θ/2):ℂ)=1:=by
    have h:=cos_sq_add_sin_sq (θ/2)
    have h2:((cos (θ/2)^2+sin (θ/2)^2:ℝ):ℂ)=1:=by rw [h];simp
    simpa [sq] using h2
  simp only [l8,of_apply]
  by_cases hia:i=a
  · rw [hia]
    rw [Finset.sum_eq_add a b hab]
    · by_cases hja:j=a
      · rw [hja]
        simp only [hab,hab.symm,and_self,false_and,↓reduceIte,
          star_def,map_mul,conj_ofReal]
        rw [← star_def,h1]
        calc (cos (θ/2):ℂ)*cos (θ/2) +
              sin (θ/2)*exp (-(φ:ℂ)*I)*(sin (θ/2)*exp ((φ:ℂ)*I))
           =(cos (θ/2):ℂ)*cos (θ/2) +
              (sin (θ/2):ℂ)*sin (θ/2)*(exp (-(φ:ℂ)*I)*exp ((φ:ℂ)*I)):=by ring
          _=1:=by rw [h0,mul_one,h4]
      · by_cases hjb:j=b
        · rw [hjb]
          simp only [hab,hab.symm,and_self,and_false,false_and,↓reduceIte,
            star_def,map_mul,conj_ofReal]
          rw [← star_def,h1];ring
        · simp [hab,hab.symm,hja,hjb,Ne.symm hja,Ne.symm hjb]
    · intro k _ ⟨hka,hkb⟩;simp [hab,hka,hkb]
    · exact fun h=>absurd (mem_univ a) h
    · exact fun h=>absurd (mem_univ b) h
  · by_cases hib:i=b
    · rw [hib]
      rw [Finset.sum_eq_add a b hab]
      · by_cases hja:j=a
        · rw [hja]
          simp only [hab,hab.symm,and_self,and_false,false_and,↓reduceIte,
            star_def,map_mul,map_neg,conj_ofReal]
          rw [← star_def,h3];ring
        · by_cases hjb:j=b
          · rw [hjb]
            simp only [hab.symm,and_self,and_false,false_and,↓reduceIte,
              star_def,map_mul,map_neg,conj_ofReal]
            rw [← star_def,h3]
            calc -sin (θ/2)*exp ((φ:ℂ)*I)*(-sin (θ/2)*exp (-(φ:ℂ)*I)) +
                  (cos (θ/2):ℂ)*cos (θ/2)
               =(cos (θ/2):ℂ)*cos (θ/2) +
                  (sin (θ/2):ℂ)*sin (θ/2)*(exp (-(φ:ℂ)*I)*exp ((φ:ℂ)*I)):=by ring
              _=1:=by rw [h0,mul_one,h4]
          · simp [hab.symm,hja,hjb,Ne.symm hja,Ne.symm hjb]
      · intro k _ ⟨hka,hkb⟩;simp [hab.symm,hka,hkb]
      · exact fun h=>absurd (mem_univ a) h
      · exact fun h=>absurd (mem_univ b) h
    · rw [sum_eq_single i]
      · simp [hia,hib]
      · intro k _ hki;simp [hia,hib,hki]
      · exact fun h=>absurd (mem_univ i) h
lemma ak (a b:Fin 4) (θ φ:ℝ):l8 a b θ (φ+2*pi)=l8 a b θ φ:=by
  have hp:exp (((φ+2*pi:ℝ):ℂ)*I)=exp ((φ:ℂ)*I):=by
    push_cast;rw [add_mul,exp_add,show (2:ℂ)*↑pi*I=2*pi*I by ring,
      exp_two_pi_mul_I,mul_one]
  have hn:exp (-((φ+2*pi:ℝ):ℂ)*I)=exp (-(φ:ℂ)*I):=by
    push_cast;rw [neg_add,add_mul,exp_add]
    have h1:exp (-(2*↑pi)*I)=1:=by
      have:-(2*(pi:ℂ))*I=-(2*pi*I):=by ring
      rw [this,exp_neg,exp_two_pi_mul_I,inv_one]
    rw [h1,mul_one]
  ext r c;simp only [l8,of_apply,hp,hn]
lemma bp (a b:Fin 4) (hab:a≠b) (φ:ℝ):l8 a b 0 φ=1:=by
  ext r c
  simp only [l8,of_apply,one_apply,zero_div,cos_zero,sin_zero,
    ofReal_one,ofReal_zero,neg_zero,zero_mul]
  by_cases hrc:r=c
  · rw [hrc,if_pos rfl]
    by_cases hca:c=a
    · rw [hca];simp
    · by_cases hcb:c=b
      · rw [hcb];simp [hab.symm]
      · simp [hca,hcb]
  · rw [if_neg hrc]
    by_cases hra:r=a
    · rw [hra] at hrc ⊢
      by_cases hcb:c=b
      · rw [hcb];simp [hab.symm]
      · simp [Ne.symm hrc,hcb,hab]
    · by_cases hrb:r=b
      · rw [hrb] at hrc ⊢
        by_cases hca:c=a
        · rw [hca];simp [hab,hab.symm]
        · simp [Ne.symm hrc,hca,hab.symm]
      · simp [hra,hrb]
lemma cj (a b:Fin 4) (hab:a≠b) (φ:ℝ) :
    l8 a b pi φ =
      l8 a b pi 0 *
        diagonal (fun j=>if j=a then exp ((φ:ℂ)*I)
                                  else if j=b then exp (-(φ:ℂ)*I) else 1):=by
  ext r c
  simp only [mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,↓reduceIte,l8,of_apply,cos_pi_div_two,sin_pi_div_two,
    ofReal_zero,ofReal_one,neg_zero,zero_mul,exp_zero,mul_one]
  by_cases hca:c=a
  · rw [hca]
    by_cases hra:r=a
    · rw [hra];simp
    · by_cases hrb:r=b
      · rw [hrb];simp [hab.symm]
      · simp [hra,hrb]
  · by_cases hcb:c=b
    · rw [hcb]
      by_cases hra:r=a
      · rw [hra];simp [hab.symm]
      · by_cases hrb:r=b
        · rw [hrb];simp [hab.symm]
        · simp [hra,hrb]
    · simp [hca,hcb]
noncomputable def o3 (x:Fin 2→ ℝ):p9 :=
  l8 1 2 (x 0) (x 1)
lemma aq:Smooth o3 :=
  x4 1 2 (contDiff_apply ℝ ℝ (0:Fin 2)) (contDiff_apply ℝ ℝ (1:Fin 2))
lemma o7 (x:Fin 2→ ℝ):e6 (o3 x) :=
  s4 1 2 (by decide) (x 0) (x 1)
lemma k7 {m k n:ℕ} (hk:k+1< n)
    {u:Fin m→ (Fin k→ ℝ)→ (Fin n→ ℝ)} (hu:∀ i,Smooth (u i)) :
    ∃ a:Fin n→ ℝ,(∑ j:Fin n,a j^2=1)∧0< a ⟨n - 1,by omega⟩ ∧
      ∀ (i:Fin m) (x:Fin k→ ℝ),u i x≠a:=by
  let U:Fin m→ (Fin n→ ℝ)→ (Fin n→ ℝ):=fun i y =>
    y ⟨k,by omega⟩•u i (fun j:Fin k=>y ⟨j.1,by omega⟩)
  have h12:∀ i,Smooth (U i):=fun i=>by
    refine (contDiff_apply ℝ ℝ (⟨k,by omega⟩:Fin n)).smul ((hu i).comp ?_)
    exact contDiff_pi.mpr fun j=>contDiff_apply ℝ ℝ (⟨j.1,by omega⟩:Fin n)
  let h3:Fin n→ ℝ:=single (⟨n - 1,by omega⟩:Fin n) (1:ℝ)
  have h6:h3≠0:=by
    intro h;have h1:=congr_fun h ⟨n - 1,by omega⟩;simp [h3] at h1
  have h15:∀ (i:Fin m) (y:Fin n→ ℝ),(fderiv ℝ (U i) y).det=0:=by
    intro i y
    have h14:∀ s:ℝ,U i (y+s•h3)=U i y:=fun s=>by
      have h16:(⟨k,by omega⟩:Fin n)≠⟨n - 1,by omega⟩:=by
        intro h;have:=congr_arg Fin.val h;dsimp at this;omega
      have h17:∀ j:Fin k,(⟨j.1,by omega⟩:Fin n)≠⟨n - 1,by omega⟩:=by
        intro j h;have:=congr_arg Fin.val h;dsimp at this;omega
      simp only [U,Pi.add_apply,Pi.smul_apply,h3,single_apply,
        h16,h17,↓reduceIte,smul_zero,add_zero]
    have h18:HasDerivAt (fun s:ℝ=>y+s•h3) h3 0:=by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const h3).const_add y
    have h13:=((h12 i).differentiable (by simp) y).hasFDerivAt
    rw [show y=y+(0:ℝ)•h3 by simp] at h13
    have h1:=h13.comp_hasDerivAt (0:ℝ) h18
    have h2:HasDerivAt (fun s:ℝ=>U i (y+s•h3)) 0 0:=by
      simp_rw [h14];exact hasDerivAt_const 0 _
    have h21:(fderiv ℝ (U i) y) h3=0:=by simpa using h1.unique h2
    change LinearMap.det (fderiv ℝ (U i) y:(Fin n→ ℝ) →ₗ[ℝ] (Fin n→ ℝ))=0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have h19:h3∈LinearMap.ker (fderiv ℝ (U i) y:(Fin n→ ℝ) →ₗ[ℝ] (Fin n→ ℝ)):=h21
    rw [hbot] at h19;exact h6 h19
  have h20:volume (⋃ i:Fin m,U i '' Set.univ)=0 :=
    measure_iUnion_null fun i =>
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ:=volume)
        (fun y _=>((h12 i).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
        (fun y _=>h15 i y)
  have h10:0< volume (Metric.ball h3 (1/2:ℝ)) :=
    isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  have h11:¬ Metric.ball h3 (1/2:ℝ)⊆⋃ i:Fin m,U i '' Set.univ:=by
    intro hsub
    have hle:=measure_mono (μ:=volume) hsub
    rw [h20] at hle;exact not_lt_of_ge hle h10
  rcases Set.not_subset.mp h11 with ⟨w,hw_ball,hw_nmem⟩
  have hwL:(1/2:ℝ)< w ⟨n - 1,by omega⟩:=by
    have hd:dist w h3< 1/2:=hw_ball
    have h0:dist (w ⟨n - 1,by omega⟩) (h3 ⟨n - 1,by omega⟩)< 1/2 :=
      lt_of_le_of_lt (dist_le_pi_dist w h3 ⟨n - 1,by omega⟩) hd
    rw [Real.dist_eq] at h0;simp only [h3,Pi.single_eq_same] at h0
    linarith [(abs_lt.mp h0).1]
  have h4:0< ∑ j:Fin n,w j^2:=by
    have h22:0< w ⟨n - 1,by omega⟩^2:=by nlinarith
    have hle:w ⟨n - 1,by omega⟩^2≤ ∑ j:Fin n,w j^2 :=
      single_le_sum (fun j _=>sq_nonneg (w j)) (mem_univ _)
    linarith
  set r:ℝ:=sqrt (∑ j:Fin n,w j^2)
  have h5:0< r:=sqrt_pos.mpr h4
  refine ⟨r⁻¹•w,?_,?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    have hsq:r^2=∑ j:Fin n,w j^2:=sq_sqrt h4.le
    rw [← hsq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 h5.ne')]
  · simp only [Pi.smul_apply,smul_eq_mul];exact mul_pos (inv_pos.mpr h5) (by linarith)
  · intro i x hux
    apply hw_nmem
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    let y:Fin n→ ℝ:=fun j =>
      if hj:j.1< k then x ⟨j.1,hj⟩
      else if j.1=k then r else 0
    refine ⟨y,Set.mem_univ _,?_⟩
    have hyk:y ⟨k,by omega⟩=r:=by simp [y]
    have hyx:(fun j:Fin k=>y ⟨j.1,by omega⟩)=x:=by ext j;simp [y,j.2]
    change y ⟨k,by omega⟩•u i (fun j:Fin k=>y ⟨j.1,by omega⟩)=w
    rw [hyk,hyx,hux,smul_smul,mul_inv_cancel₀ h5.ne',one_smul]
lemma l3 {k n:ℕ} (hk:k+1< n)
    {u:(Fin k→ ℝ)→ (Fin n→ ℝ)} (hu:Smooth u) :
    ∃ a:Fin n→ ℝ,(∑ j:Fin n,a j^2=1)∧∀ x:Fin k→ ℝ,u x≠a:=by
  obtain ⟨a,ha1,_,ha2⟩:=k7 (m:=1) hk (u:=fun _=>u) (fun _=>hu)
  exact ⟨a,ha1,ha2 0⟩
lemma t4 {k:ℕ} (hk:k+1< 7)
    {u:(Fin k→ ℝ)→ Octonion} (hu_sm:Smooth u)
    (_hu0:∀ x,u x 0=0) (hu1:∀ x,dot (u x) (u x)=1) :
    ∃ a₀:Octonion,a₀ 0=0∧dot a₀ a₀=1∧∀ x:Fin k→ ℝ,0< 1+dot a₀ (u x):=by
  let u7:(Fin k→ ℝ)→ (Fin 7→ ℝ):=fun x j=>u x j.succ
  have h1:Smooth u7 :=
    contDiff_pi.mpr fun j=>(contDiff_pi.mp hu_sm) j.succ
  obtain ⟨b,hb_norm,hb_avoid⟩:=l3 hk h1
  let a₀:Octonion:=fun j =>
    match j with
    | ⟨0,_⟩=>0
    | ⟨m+1,hm⟩=>-b ⟨m,by omega⟩
  have ha0:a₀ 0=0:=rfl
  have ha1:dot a₀ a₀=1:=by
    simp only [dot,Fin.sum_univ_succ,ha0,mul_zero,zero_add]
    have heq:∀ j:Fin 7,a₀ j.succ*a₀ j.succ=b j^2:=fun j=>by
      simp [a₀,Fin.succ,sq]
    simp_rw [heq];exact hb_norm
  refine ⟨a₀,ha0,ha1,fun x=>?_⟩
  have hsq:0≤ dot (a₀+u x) (a₀+u x):=sum_nonneg fun j _=>mul_self_nonneg _
  have h2:dot (a₀+u x) (a₀+u x)=2*(1+dot a₀ (u x)):=by
    rw [e9,c6,c6,ha1,hu1 x,d4 (u x) a₀];ring
  have hne:a₀+u x≠0:=by
    intro h0
    apply hb_avoid x
    ext j
    have hj:=congr_fun h0 j.succ
    simp only [Pi.add_apply,Pi.zero_apply,a₀,Fin.succ] at hj
    have hj':-b j+u x j.succ=0:=hj
    change u x j.succ=b j
    linarith
  have h3:0< dot (a₀+u x) (a₀+u x):=by
    have ⟨j,hj⟩:∃ j:Fin 8,(a₀+u x) j≠0:=by
      by_contra hall;push Not at hall;exact hne (funext hall)
    have hlt:0< (a₀+u x) j*(a₀+u x) j:=mul_self_pos.mpr hj
    have hle:(a₀+u x) j*(a₀+u x) j≤ dot (a₀+u x) (a₀+u x) :=
      single_le_sum (fun m _=>mul_self_nonneg _) (mem_univ j)
    linarith
  linarith
lemma m3 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T:ℝ} (hT:0< T) {K:Set E} (hK:IsCompact K)
    {P:ℝ→ E→ bl} (hP_sm:Smooth (uncurry P))
    (hP_sym:∀ t∈Icc (-1:ℝ) (T+1),∀ x∈K,(P t x)ᵀ=P t x)
    (hP_idem:∀ t∈Icc (-1:ℝ) (T+1),∀ x∈K,P t x*P t x=P t x)
    {s0:E→ Octonion} (hs0_sm:Smooth s0)
    (hs0_unit:∀ x∈K,dot (s0 x) (s0 x)=1)
    (hs0_in:∀ x∈K,(P 0 x).mulVec (s0 x)=s0 x)
    {G:E→ E} (hPG:∀ t x,P t (G x)=P t x) (hs0G:∀ x,s0 (G x)=s0 x) :
    ∃ s:ℝ→ E→ Octonion,
      Smooth (uncurry s) ∧
      (∀ t∈Icc (-1:ℝ) (T+1),∀ x∈K,dot (s t x) (s t x)=1) ∧
      (∀ t∈Icc (-1:ℝ) (T+1),∀ x∈K,(P t x).mulVec (s t x)=s t x) ∧
      (∀ x∈K,s 0 x=s0 x) ∧
      (∀ t x,s t (G x)=s t x):=by
  let h12:Set ℝ:=Icc (-1:ℝ) (T+1)
  have hIK:IsCompact (h12 ×ˢ K):=isCompact_Icc.prod hK
  have h19:∀ r c:Fin 8,UniformContinuousOn (fun p:ℝ × E=>P p.1 p.2 r c) (h12 ×ˢ K) :=
    fun r c=>hIK.uniformContinuousOn_of_continuous ((m9.mp hP_sm r c).continuous.continuousOn)
  have hex_δ:∀ r c:Fin 8,∃ δ:ℝ,0< δ ∧
      ∀ p₁∈h12 ×ˢ K,∀ p₂∈h12 ×ˢ K,dist p₁ p₂< δ→ |P p₁.1 p₁.2 r c - P p₂.1 p₂.2 r c|< 1/16:=by
    intro r c
    have huc:=Metric.uniformContinuousOn_iff.mp (h19 r c) (1/16) (by norm_num)
    rcases huc with ⟨δ,hδ_pos,hδ⟩
    exact ⟨δ,hδ_pos,fun p₁ hp₁ p₂ hp₂ hd=>by simpa [Real.dist_eq] using hδ p₁ hp₁ p₂ hp₂ hd⟩
  choose δf hδf_pos hδf using hex_δ
  let δ:ℝ:=Finset.univ.inf' Finset.univ_nonempty (fun rc:Fin 8 × Fin 8=>δf rc.1 rc.2)
  have hδ_pos:0< δ:=(Finset.lt_inf'_iff _).mpr fun rc _=>hδf_pos rc.1 rc.2
  have hδ_le:∀ r c:Fin 8,δ≤ δf r c:=fun r c=>Finset.inf'_le _ (mem_univ (r,c))
  obtain ⟨N0,hN0⟩:=exists_nat_gt ((T+1)/δ)
  let N:ℕ:=max N0 1
  have h4:(0:ℝ)< (N:ℝ):=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N0 1))
  have h22:(T+1)/(N:ℝ)< δ:=by
    have h31:(T+1)/δ< (N:ℝ):=lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    exact (div_lt_iff₀ h4).mpr (by have:=(div_lt_iff₀ hδ_pos).mp h31;linarith)
  have h15:∀ (P₁ P₂:bl) (v:Octonion),
      P₁ᵀ=P₁→ P₁*P₁=P₁→ P₂ᵀ=P₂→ P₂*P₂=P₂→ P₁.mulVec v=v →
      (∀ r c:Fin 8,|P₁ r c - P₂ r c|< 1/16) →
      (3/4:ℝ)*dot v v≤ dot (P₂.mulVec v) (P₂.mulVec v):=by
    intro P₁ P₂ v _ _ hP2s hP2i hP1v h16
    let w:=P₂.mulVec v
    have h32:dot w (v - w)=0:=by
      have h1:dot (P₂.mulVec v) v=dot (P₂.mulVec v) (P₂.mulVec v):=by
        simp only [dot,mulVec,dotProduct]
        have h33:∀ x y:Octonion,∑ r:Fin 8,(∑ c:Fin 8,P₂ r c*x c)*y r =
            ∑ c:Fin 8,x c*(∑ r:Fin 8,P₂ c r*y r):=fun x y=>by
          simp_rw [sum_mul,mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun c _=>sum_congr rfl fun r _=>?_
          have hs:P₂ r c=P₂ c r:=by
            have:=congr_fun (congr_fun hP2s c) r;simpa [transpose_apply] using this
          rw [hs];ring
        have hsq:P₂.mulVec (P₂.mulVec v)=P₂.mulVec v:=by rw [mulVec_mulVec,hP2i]
        calc ∑ r:Fin 8,(∑ c:Fin 8,P₂ r c*v c)*v r
           =∑ c:Fin 8,v c*(∑ r:Fin 8,P₂ c r*v r):=h33 v v
          _=∑ c:Fin 8,v c*(P₂.mulVec (P₂.mulVec v) c):=by
                refine sum_congr rfl fun c _=>?_;rw [hsq];rfl
          _=∑ c:Fin 8,v c*(∑ r:Fin 8,P₂ c r*(P₂.mulVec v) r):=rfl
          _=∑ r:Fin 8,(∑ c:Fin 8,P₂ r c*v c)*(P₂.mulVec v) r:=(h33 v (P₂.mulVec v)).symm
      rw [sub_eq_add_neg,c6,← neg_one_smul ℝ w,b9,h1];ring
    have h44:dot v v=dot w w+dot (v - w) (v - w):=by
      have h34:v=w+(v - w):=by abel
      conv_lhs=>rw [h34]
      rw [e9,c6,c6,d4 (v - w) w,h32];ring
    have h35:dot (v - w) (v - w)≤ (1/4:ℝ)*dot v v:=by
      have hvw:∀ r:Fin 8,(v - w) r=∑ c:Fin 8,(P₁ r c - P₂ r c)*v c:=fun r=>by
        have h1:v r=(P₁.mulVec v) r:=(congr_fun hP1v r).symm
        simp only [Pi.sub_apply,w,h1,mulVec,dotProduct,← sum_sub_distrib,sub_mul]
      have h43:∀ r:Fin 8,((v - w) r)^2≤ (1/32:ℝ)*dot v v:=fun r=>by
        rw [hvw r]
        have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin 8))
          (fun c=>P₁ r c - P₂ r c) (fun c=>v c)
        have h36:∑ c:Fin 8,(P₁ r c - P₂ r c)^2≤ 1/32:=by
          have h1:∀ c:Fin 8,(P₁ r c - P₂ r c)^2≤ (1/16:ℝ)^2:=fun c=>by
            have:=(h16 r c).le;rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) this 2
          calc ∑ c:Fin 8,(P₁ r c - P₂ r c)^2≤ ∑ _c:Fin 8,((1/16:ℝ)^2) :=
                Finset.sum_le_sum fun c _=>h1 c
            _=8*(1/16:ℝ)^2:=by simp
            _=1/32:=by norm_num
        have h37:0≤ dot v v:=sum_nonneg fun c _=>mul_self_nonneg _
        have h29:∑ c:Fin 8,v c^2=dot v v:=sum_congr rfl fun c _=>sq (v c)
        rw [h29] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right h36 h37)
      calc dot (v - w) (v - w)=∑ r:Fin 8,((v - w) r)^2:=sum_congr rfl fun r _=>(sq _).symm
        _≤ ∑ _r:Fin 8,((1/32:ℝ)*dot v v):=Finset.sum_le_sum fun r _=>h43 r
        _=8*((1/32:ℝ)*dot v v):=by simp
        _=(1/4:ℝ)*dot v v:=by ring
    linarith
  let h2:ℕ→ ℝ→ E→ Octonion:=fun m =>
    Nat.rec (fun _ x=>s0 x)
      (fun k ih t x=>(P (((k+1:ℕ):ℝ)*t/(N:ℝ)) x).mulVec (ih t x)) m
  have h20:∀ m:ℕ,Smooth (uncurry (h2 m)):=by
    intro m;induction m with
    | zero=>exact hs0_sm.comp smSnd
    | succ m ih =>
      have hPm:Smooth (fun p:ℝ × E=>P (((m+1:ℕ):ℝ)*p.1/(N:ℝ)) p.2) :=
        hP_sm.comp (((smConst.mul smFst).div_const (N:ℝ)).prodMk smSnd)
      rw [Smooth,contDiff_pi];intro r
      change Smooth (fun p:ℝ × E=>∑ c:Fin 8,P (((m+1:ℕ):ℝ)*p.1/(N:ℝ)) p.2 r c*h2 m p.1 p.2 c)
      exact ContDiff.sum fun c _=>((m9.mp hPm) r c).mul ((contDiff_pi.mp ih) c)
  have h23:∀ m t x,h2 m t (G x)=h2 m t x:=by
    intro m;induction m with
    | zero=>intro t x;exact hs0G x
    | succ m ih=>intro t x;simp only [h2,hPG,ih]
  have h14:∀ m,∀ x∈K,h2 m 0 x=s0 x:=by
    intro m;induction m with
    | zero=>intro x _;rfl
    | succ m ih=>intro x hx;simp only [h2,mul_zero,zero_div,ih x hx,hs0_in x hx]
  have h5:∀ m≤ N,∀ t∈h12,∀ x∈K,
      (P ((m:ℝ)*t/(N:ℝ)) x).mulVec (h2 m t x)=h2 m t x ∧
      (3/4:ℝ)^m≤ dot (h2 m t x) (h2 m t x):=by
    intro m hm
    induction m with
    | zero =>
      intro t _ x hx
      simp only [h2,Nat.cast_zero,zero_mul,zero_div,pow_zero]
      exact ⟨hs0_in x hx,(hs0_unit x hx).ge⟩
    | succ m ih =>
      intro t ht x hx
      have ⟨hPm_in,hPm_norm⟩:=ih (Nat.le_of_succ_le hm) t ht x hx
      set t1:ℝ:=(m:ℝ)*t/(N:ℝ)
      set t2:ℝ:=((m+1:ℕ):ℝ)*t/(N:ℝ)
      have h24:∀ u:ℝ,0≤ u→ u≤ 1→ u*t∈h12:=fun u hu0 hu1=>by
        rcases ht with ⟨htl,htr⟩
        constructor
        · by_cases h0:0≤ t
          · linarith [mul_nonneg hu0 h0]
          · have h1:u*t ≥ 1*t:=mul_le_mul_of_nonpos_right hu1 (le_of_not_ge h0)
            linarith
        · by_cases h0:0≤ t
          · have h1:u*t≤ 1*t:=mul_le_mul_of_nonneg_right hu1 h0
            linarith
          · have h1:u*t≤ 0:=mul_nonpos_of_nonneg_of_nonpos hu0 (le_of_not_ge h0)
            linarith
      have h25:t1∈h12:=by
        rw [show t1=((m:ℝ)/(N:ℝ))*t by ring]
        exact h24 _ (div_nonneg (Nat.cast_nonneg _) h4.le)
          ((div_le_one h4).mpr (by exact_mod_cast Nat.le_of_succ_le hm))
      have h17:t2∈h12:=by
        rw [show t2=(((m+1:ℕ):ℝ)/(N:ℝ))*t by ring]
        exact h24 _ (div_nonneg (Nat.cast_nonneg _) h4.le)
          ((div_le_one h4).mpr (by exact_mod_cast hm))
      have h38:dist (t1,x) (t2,x)< δ:=by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
        have h39:t1 - t2=-(t/(N:ℝ)):=by simp only [t1,t2];push_cast;ring
        rw [h39,abs_neg,abs_div,abs_of_pos h4]
        have h30:|t|≤ T+1:=abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right h30 h4.le) h22
      have h16:∀ r c:Fin 8,|P t1 x r c - P t2 x r c|< 1/16:=fun r c =>
        hδf r c (t1,x) ⟨h25,hx⟩ (t2,x) ⟨h17,hx⟩ (lt_of_lt_of_le h38 (hδ_le r c))
      have h40:=h15 (P t1 x) (P t2 x) (h2 m t x)
        (hP_sym t1 h25 x hx) (hP_idem t1 h25 x hx)
        (hP_sym t2 h17 x hx) (hP_idem t2 h17 x hx) hPm_in h16
      refine ⟨?_,?_⟩
      · change (P t2 x).mulVec ((P t2 x).mulVec (h2 m t x))=(P t2 x).mulVec (h2 m t x)
        rw [mulVec_mulVec,hP_idem t2 h17 x hx]
      · calc (3/4:ℝ)^(m+1)=(3/4:ℝ)*(3/4:ℝ)^m:=by ring
          _≤ (3/4:ℝ)*dot (h2 m t x) (h2 m t x):=by linarith
          _≤ dot (h2 (m+1) t x) (h2 (m+1) t x):=h40
  let h3:ℝ→ E→ Octonion:=h2 N
  let c:ℝ:=(3/4:ℝ)^N
  have h26:0< c:=by positivity
  let b:ContDiffBump (0:ℝ):=⟨c/2,c,by linarith,by linarith⟩
  let h6:ℝ→ E→ ℝ:=fun t x =>
    dot (h3 t x) (h3 t x)+(c/2)*b (dot (h3 t x) (h3 t x))
  have h10:∀ t x,c/2≤ h6 t x:=fun t x=>by
    have hnn:0≤ dot (h3 t x) (h3 t x):=sum_nonneg fun k _=>mul_self_nonneg _
    by_cases hle:dot (h3 t x) (h3 t x)≤ c/2
    · have hb1:b (dot (h3 t x) (h3 t x))=1 :=
        b.one_of_mem_closedBall (by
          simp only [mem_closedBall,dist_zero_right,norm_eq_abs,abs_of_nonneg hnn]
          exact hle)
      simp only [h6,hb1,mul_one];linarith
    · have hb0:0≤ b (dot (h3 t x) (h3 t x)):=b.nonneg
      simp only [h6];nlinarith
  have h13:∀ t∈h12,∀ x∈K,h6 t x=dot (h3 t x) (h3 t x):=fun t ht x hx=>by
    have hge:c≤ dot (h3 t x) (h3 t x):=(h5 N le_rfl t ht x hx).2
    have hb0:b (dot (h3 t x) (h3 t x))=0 :=
      b.zero_of_le_dist (by
        simp only [dist_zero_right,norm_eq_abs,abs_of_nonneg (le_trans h26.le hge)]
        exact hge)
    simp [h6,hb0]
  let s:ℝ→ E→ Octonion:=fun t x=>(sqrt (h6 t x))⁻¹•h3 t x
  have h11:Smooth (uncurry h3):=h20 N
  have h18:Smooth (fun p:ℝ × E=>dot (h3 p.1 p.2) (h3 p.1 p.2)):=by
    simp only [dot]
    exact ContDiff.sum fun k _=>((contDiff_pi.mp h11) k).mul ((contDiff_pi.mp h11) k)
  have h21:Smooth (uncurry h6) :=
    h18.add (smConst.mul (b.contDiff.comp h18))
  have h41:Smooth (uncurry s):=by
    have h27:Smooth (fun p:ℝ × E=>sqrt (h6 p.1 p.2)) :=
      h21.sqrt (fun p=>ne_of_gt (lt_of_lt_of_le (by linarith:0< c/2) (h10 p.1 p.2)))
    have h28:Smooth (fun p:ℝ × E=>(sqrt (h6 p.1 p.2))⁻¹) :=
      h27.inv (fun p=>ne_of_gt (sqrt_pos.mpr (lt_of_lt_of_le (by linarith:0< c/2) (h10 p.1 p.2))))
    exact h28.smul h11
  refine ⟨s,h41,?_,?_,?_,?_⟩
  · intro t ht x hx
    have hge:c≤ dot (h3 t x) (h3 t x):=(h5 N le_rfl t ht x hx).2
    have h42:0< dot (h3 t x) (h3 t x):=lt_of_lt_of_le h26 hge
    simp only [s,d8,b9,h13 t ht x hx]
    have hsq:sqrt (dot (h3 t x) (h3 t x))^2=dot (h3 t x) (h3 t x):=sq_sqrt h42.le
    have hne:sqrt (dot (h3 t x) (h3 t x))≠0:=sqrt_ne_zero'.mpr h42
    field_simp [hne];linarith
  · intro t ht x hx
    have hNt:(N:ℝ)*t/(N:ℝ)=t:=mul_div_cancel_left₀ t h4.ne'
    have hin:(P t x).mulVec (h3 t x)=h3 t x:=by
      simpa only [h3,hNt] using (h5 N le_rfl t ht x hx).1
    simp only [s,mulVec_smul,hin]
  · intro x hx
    have h0I:(0:ℝ)∈h12:=⟨by norm_num,by linarith⟩
    have hv0:h3 0 x=s0 x:=h14 N x hx
    simp only [s,h13 0 h0I x hx,hv0,hs0_unit x hx,sqrt_one,inv_one,one_smul]
  · intro t x
    simp only [s,h6,h3,h23 N t x]
noncomputable def bi (a₀:Octonion) (b:Fin 3→ Octonion) (v:Octonion) (j:Fin 3):ℂ :=
  ⟨dot (b j) v,dot (octMul a₀ (b j)) v⟩
lemma s8 {a₀:Octonion} (ha0:a₀ 0=0) (ha1:dot a₀ a₀=1) :
    ∃ b:Fin 3→ Octonion,
      (∀ i,b i 0=0∧dot a₀ (b i)=0) ∧
      (∀ i j,dot (b i) (b j)=if i=j then 1 else 0) ∧
      (∀ i j,dot (b i) (octMul a₀ (b j))=0):=by
  classical
  let e0:Octonion:=single 0 1
  have h30:dot e0 e0=1:=by simp [dot,e0,sum_univ_eight]
  have h3:dot e0 a₀=0:=by simp [dot,e0,sum_univ_eight,ha0]
  have h13:∀ (S:Finset Octonion),S.card≤ 6 →
      (∀ x∈S,dot x x=1)→ (∀ x∈S,∀ y∈S,x≠y→ dot x y=0) →
      ∃ w:Octonion,dot w w=1∧∀ x∈S,dot x w=0:=by
    intro S hcard hnorm horth
    have hlt:Module.finrank ℝ (Submodule.span ℝ (S:Set Octonion))< Module.finrank ℝ Octonion:=by
      have h1:Module.finrank ℝ (Submodule.span ℝ (S:Set Octonion))≤ S.card:=by
        simpa using finrank_span_le_card (S:Set Octonion)
      have h2:Module.finrank ℝ Octonion=8:=by simp [Octonion]
      omega
    have h21:Submodule.span ℝ (S:Set Octonion)≠⊤:=by
      intro htop;rw [htop,finrank_top] at hlt;exact lt_irrefl _ hlt
    obtain ⟨v,hv⟩:∃ v:Octonion,v ∉ Submodule.span ℝ (S:Set Octonion):=by
      by_contra hall;push Not at hall;apply h21
      exact eq_top_iff.mpr fun v _=>hall v
    let u:Octonion:=v - ∑ x∈S,(dot x v)•x
    have h22:∀ y∈S,dot y u=0:=fun y hy=>by
      simp only [u,sub_eq_add_neg,c6,← neg_one_smul ℝ (∑ x∈S,_),b9]
      have h35:dot y (∑ x∈S,(dot x v)•x)=dot y v:=by
        have h36:∀ (T:Finset Octonion),dot y (∑ x∈T,(dot x v)•x)=∑ x∈T,(dot x v)*dot y x:=by
          intro T;induction T using Finset.cons_induction with
          | empty=>simp [dot]
          | cons a T ha ih=>rw [Finset.sum_cons,Finset.sum_cons,c6,b9,ih]
        rw [h36 S,sum_eq_single y]
        · rw [hnorm y hy,mul_one]
        · intro x hx hxy;rw [horth y hy x hx hxy.symm,mul_zero]
        · intro hy';exact absurd hy hy'
      rw [h35];ring
    have h31:u≠0:=by
      intro hu0
      have h32:v=∑ x∈S,(dot x v)•x:=sub_eq_zero.mp hu0
      apply hv;rw [h32]
      exact Submodule.sum_mem _ fun x hx=>Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have h14:0< dot u u:=by
      have ⟨j,hj⟩:∃ j:Fin 8,u j≠0:=by
        by_contra hall;push Not at hall;exact h31 (funext hall)
      exact lt_of_lt_of_le (mul_self_pos.mpr hj) (single_le_sum (fun m _=>mul_self_nonneg _) (mem_univ j))
    let r:=sqrt (dot u u)
    have h28:0< r:=sqrt_pos.mpr h14
    refine ⟨r⁻¹•u,?_,fun x hx=>by rw [b9,h22 x hx,mul_zero]⟩
    rw [d8,b9]
    have hsq:r^2=dot u u:=sq_sqrt h14.le
    field_simp [h28.ne'];linarith
  have h4:∀ v:Octonion,v 0=0→ dot a₀ v=0→ dot v v=1 →
      (octMul a₀ v) 0=0∧dot a₀ (octMul a₀ v)=0∧dot (octMul a₀ v) (octMul a₀ v)=1∧dot v (octMul a₀ v)=0:=by
    intro v hv0 hva hv1
    refine ⟨by rw [g5 a₀ v ha0 hv0,hva,neg_zero],
      g8 a₀ v ha0 hv0,
      by rw [j1 a₀ v ha0,ha1,hv1,mul_one],?_⟩
    have h:=c7 a₀ v v ha0;rw [d4] at h;linarith
  have h29:e0≠a₀:=fun h=>by have:=congr_fun h 0;simp [e0,ha0] at this
  have ⟨b0,hb0_norm,hb0_orth⟩:=h13 {e0,a₀} (by simp [h29])
    (fun x hx=>by simp only [Finset.mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl <;> assumption)
    (fun x hx y hy hxy=>by
      simp only [Finset.mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h3
      · rw [d4];exact h3
      · exact absurd rfl hxy)
  have h10:b0 0=0:=by
    have h:=hb0_orth e0 (by simp);simpa [dot,e0,sum_univ_eight] using h
  have h11:dot a₀ b0=0:=hb0_orth a₀ (by simp)
  have ⟨hJb0_0,hJb0_a,hJb0_norm,hb0_Jb0⟩:=h4 b0 h10 h11 hb0_norm
  have h27:∀ x y:Octonion,dot x x=1→ dot x y=0→ x≠y:=fun x y hx hxy h=>by
    subst h;linarith
  let S1:Finset Octonion:={e0,a₀,b0,octMul a₀ b0}
  have h15:∀ x∈S1,∀ y∈S1,x≠y→ dot x y=0:=by
    intro x hx y hy hxy
    simp only [S1,Finset.mem_insert,mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx,hy] at hxy ⊢
    all_goals
      first
      | exact absurd rfl hxy
      | exact h3 | (rw [d4];exact h3)
      | (simp [dot,sum_univ_eight,h10,hJb0_0];done)
      | (rw [d4];simp [dot,e0,sum_univ_eight,h10,hJb0_0];done)
      | exact h11 | (rw [d4];exact h11) | exact hJb0_a | (rw [d4];exact hJb0_a)
      | exact hb0_Jb0 | (rw [d4];exact hb0_Jb0)
  have ⟨b1,hb1_norm,hb1_orth⟩:=h13 S1 (by
    calc S1.card≤ 4:=by
          exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (card_insert_le _ _) (by simp)))))
      _≤ 6:=by omega)
    (fun x hx=>by
      simp only [S1,Finset.mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    h15
  have h16:b1 0=0:=by
    have h:=hb1_orth e0 (by simp [S1]);simpa [dot,e0,sum_univ_eight] using h
  have h17:dot a₀ b1=0:=hb1_orth a₀ (by simp [S1])
  have h0:dot b0 b1=0:=hb1_orth b0 (by simp [S1])
  have h5:dot (octMul a₀ b0) b1=0:=hb1_orth (octMul a₀ b0) (by simp [S1])
  have ⟨hJb1_0,hJb1_a,hJb1_norm,hb1_Jb1⟩:=h4 b1 h16 h17 hb1_norm
  have h6:dot b0 (octMul a₀ b1)=0:=by
    have:=c7 a₀ b0 b1 ha0;linarith
  have h12:dot (octMul a₀ b0) (octMul a₀ b1)=0:=by
    have h1:=c7 a₀ (octMul a₀ b0) b1 ha0
    have h2:octMul a₀ (octMul a₀ b0)=-b0:=by rw [f9 a₀ b0 ha0,ha1,neg_one_smul]
    rw [h2,← neg_one_smul ℝ b0,d8,h0] at h1;linarith
  let S2:Finset Octonion:={e0,a₀,b0,octMul a₀ b0,b1,octMul a₀ b1}
  have h18:∀ x∈S2,∀ y∈S2,x≠y→ dot x y=0:=by
    intro x hx y hy hxy
    simp only [S2,Finset.mem_insert,mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy | hy <;> rw [hx,hy] at hxy ⊢
    all_goals
      first
      | exact absurd rfl hxy
      | exact h3 | (rw [d4];exact h3)
      | (simp [dot,sum_univ_eight,h10,hJb0_0,h16,hJb1_0];done)
      | (rw [d4];simp [dot,e0,sum_univ_eight,h10,hJb0_0,h16,hJb1_0];done)
      | exact h11 | (rw [d4];exact h11) | exact hJb0_a | (rw [d4];exact hJb0_a)
      | exact h17 | (rw [d4];exact h17) | exact hJb1_a | (rw [d4];exact hJb1_a)
      | exact hb0_Jb0 | (rw [d4];exact hb0_Jb0)
      | exact h0 | (rw [d4];exact h0)
      | exact h5 | (rw [d4];exact h5)
      | exact h6 | (rw [d4];exact h6)
      | exact h12 | (rw [d4];exact h12)
      | exact hb1_Jb1 | (rw [d4];exact hb1_Jb1)
  have ⟨b2,hb2_norm,hb2_orth⟩:=h13 S2 (by
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (card_insert_le _ _) (by simp))))))))))
    (fun x hx=>by
      simp only [S2,Finset.mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    h18
  have h33:b2 0=0:=by
    have h:=hb2_orth e0 (by simp [S2]);simpa [dot,e0,sum_univ_eight] using h
  have h34:dot a₀ b2=0:=hb2_orth a₀ (by simp [S2])
  have h19:dot b0 b2=0:=hb2_orth b0 (by simp [S2])
  have h23:dot (octMul a₀ b0) b2=0:=hb2_orth (octMul a₀ b0) (by simp [S2])
  have h20:dot b1 b2=0:=hb2_orth b1 (by simp [S2])
  have h24:dot (octMul a₀ b1) b2=0:=hb2_orth (octMul a₀ b1) (by simp [S2])
  have ⟨_,_,_,hb2_Jb2⟩:=h4 b2 h33 h34 hb2_norm
  have h25:dot b0 (octMul a₀ b2)=0:=by have:=c7 a₀ b0 b2 ha0;linarith
  have h26:dot b1 (octMul a₀ b2)=0:=by have:=c7 a₀ b1 b2 ha0;linarith
  refine ⟨fun i=>match i with | 0=>b0 | 1=>b1 | 2=>b2,?_,?_,?_⟩
  · intro i;fin_cases i <;> exact ⟨by assumption,by assumption⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> (dsimp only;first | rw [if_pos rfl] | rw [if_neg (by decide)])
    all_goals
      first
      | exact hb0_norm | exact hb1_norm | exact hb2_norm
      | exact h0 | (rw [d4];exact h0)
      | exact h19 | (rw [d4];exact h19)
      | exact h20 | (rw [d4];exact h20)
  · intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    all_goals
      first
      | exact hb0_Jb0 | exact hb1_Jb1 | exact hb2_Jb2
      | exact h6 | exact h25 | exact h26
      | (rw [d4];exact h5) | (rw [d4];exact h23) | (rw [d4];exact h24)
lemma cq {a₀:Octonion} (ha0:a₀ 0=0) (ha1:dot a₀ a₀=1)
    (b:Fin 3→ Octonion) (v:Octonion) (j:Fin 3) :
    bi a₀ b (octMul a₀ v) j=I*bi a₀ b v j:=by
  have h1:dot (b j) (octMul a₀ v)=-dot (octMul a₀ (b j)) v:=by
    linarith [c7 a₀ (b j) v ha0]
  have h2:dot (octMul a₀ (b j)) (octMul a₀ v)=dot (b j) v:=by
    have hsk:=c7 a₀ (octMul a₀ (b j)) v ha0
    have hsq:octMul a₀ (octMul a₀ (b j))=-(b j):=by
      rw [f9 a₀ (b j) ha0,ha1,neg_one_smul]
    rw [hsq,← neg_one_smul ℝ (b j),d8] at hsk;linarith
  apply Complex.ext
  · simp [bi,h1]
  · simp [bi,h2]
lemma bm {a₀:Octonion} (ha0:a₀ 0=0) (ha1:dot a₀ a₀=1)
    {b:Fin 3→ Octonion} (hb_T:∀ i,b i 0=0∧dot a₀ (b i)=0)
    (hb_or:∀ i j,dot (b i) (b j)=if i=j then 1 else 0)
    (hb_J:∀ i j,dot (b i) (octMul a₀ (b j))=0)
    {v:Octonion} (hv0:v 0=0) (hva:dot a₀ v=0)
    (hzero:∀ j:Fin 3,bi a₀ b v j=0):v=0:=by
  let e0:Octonion:=single 0 1
  let B:Fin 8→ Octonion:=fun r =>
    match r with
    | 0=>e0
    | 1=>a₀
    | 2=>b 0
    | 3=>octMul a₀ (b 0)
    | 4=>b 1
    | 5=>octMul a₀ (b 1)
    | 6=>b 2
    | 7=>octMul a₀ (b 2)
  have hJJ:∀ i j,dot (octMul a₀ (b i)) (octMul a₀ (b j))=if i=j then 1 else 0:=fun i j=>by
    have hsk:=c7 a₀ (octMul a₀ (b i)) (b j) ha0
    have hsq:octMul a₀ (octMul a₀ (b i))=-(b i):=by rw [f9 a₀ (b i) ha0,ha1,neg_one_smul]
    rw [hsq,← neg_one_smul ℝ (b i),d8,hb_or i j] at hsk;linarith
  have h3:∀ r c:Fin 8,dot (B r) (B c)=if r=c then 1 else 0:=by
    intro r c
    have h4:dot e0 e0=1:=by simp [dot,e0,sum_univ_eight]
    have h0:∀ x:Octonion,x 0=0→ dot e0 x=0:=fun x hx=>by simp [dot,e0,sum_univ_eight,hx]
    have h1:∀ x:Octonion,x 0=0→ dot x e0=0:=fun x hx=>by rw [d4];exact h0 x hx
    have hJ0:∀ i,(octMul a₀ (b i)) 0=0:=fun i=>by
      rw [g5 a₀ (b i) ha0 (hb_T i).1,(hb_T i).2,neg_zero]
    have hJa:∀ i,dot a₀ (octMul a₀ (b i))=0:=fun i=>g8 a₀ (b i) ha0 (hb_T i).1
    have h2:∀ i j,dot (octMul a₀ (b i)) (b j)=0:=fun i j=>by rw [d4];exact hb_J j i
    match r,c with
    | 0,0=>simpa [B] using h4
    | 0,1=>simpa [B] using h0 a₀ ha0
    | 0,2=>simpa [B] using h0 (b 0) (hb_T 0).1
    | 0,3=>simpa [B] using h0 _ (hJ0 0)
    | 0,4=>simpa [B] using h0 (b 1) (hb_T 1).1
    | 0,5=>simpa [B] using h0 _ (hJ0 1)
    | 0,6=>simpa [B] using h0 (b 2) (hb_T 2).1
    | 0,7=>simpa [B] using h0 _ (hJ0 2)
    | 1,0=>simpa [B] using h1 a₀ ha0
    | 1,1=>simpa [B] using ha1
    | 1,2=>simpa [B] using (hb_T 0).2
    | 1,3=>simpa [B] using hJa 0
    | 1,4=>simpa [B] using (hb_T 1).2
    | 1,5=>simpa [B] using hJa 1
    | 1,6=>simpa [B] using (hb_T 2).2
    | 1,7=>simpa [B] using hJa 2
    | 2,0=>simpa [B] using h1 (b 0) (hb_T 0).1
    | 2,1=>simpa [B,d4] using (hb_T 0).2
    | 2,2=>simpa [B] using hb_or 0 0
    | 2,3=>simpa [B] using hb_J 0 0
    | 2,4=>simpa [B] using hb_or 0 1
    | 2,5=>simpa [B] using hb_J 0 1
    | 2,6=>simpa [B] using hb_or 0 2
    | 2,7=>simpa [B] using hb_J 0 2
    | 3,0=>simpa [B] using h1 _ (hJ0 0)
    | 3,1=>simpa [B,d4] using hJa 0
    | 3,2=>simpa [B] using h2 0 0
    | 3,3=>simpa [B] using hJJ 0 0
    | 3,4=>simpa [B] using h2 0 1
    | 3,5=>simpa [B] using hJJ 0 1
    | 3,6=>simpa [B] using h2 0 2
    | 3,7=>simpa [B] using hJJ 0 2
    | 4,0=>simpa [B] using h1 (b 1) (hb_T 1).1
    | 4,1=>simpa [B,d4] using (hb_T 1).2
    | 4,2=>simpa [B] using hb_or 1 0
    | 4,3=>simpa [B] using hb_J 1 0
    | 4,4=>simpa [B] using hb_or 1 1
    | 4,5=>simpa [B] using hb_J 1 1
    | 4,6=>simpa [B] using hb_or 1 2
    | 4,7=>simpa [B] using hb_J 1 2
    | 5,0=>simpa [B] using h1 _ (hJ0 1)
    | 5,1=>simpa [B,d4] using hJa 1
    | 5,2=>simpa [B] using h2 1 0
    | 5,3=>simpa [B] using hJJ 1 0
    | 5,4=>simpa [B] using h2 1 1
    | 5,5=>simpa [B] using hJJ 1 1
    | 5,6=>simpa [B] using h2 1 2
    | 5,7=>simpa [B] using hJJ 1 2
    | 6,0=>simpa [B] using h1 (b 2) (hb_T 2).1
    | 6,1=>simpa [B,d4] using (hb_T 2).2
    | 6,2=>simpa [B] using hb_or 2 0
    | 6,3=>simpa [B] using hb_J 2 0
    | 6,4=>simpa [B] using hb_or 2 1
    | 6,5=>simpa [B] using hb_J 2 1
    | 6,6=>simpa [B] using hb_or 2 2
    | 6,7=>simpa [B] using hb_J 2 2
    | 7,0=>simpa [B] using h1 _ (hJ0 2)
    | 7,1=>simpa [B,d4] using hJa 2
    | 7,2=>simpa [B] using h2 2 0
    | 7,3=>simpa [B] using hJJ 2 0
    | 7,4=>simpa [B] using h2 2 1
    | 7,5=>simpa [B] using hJJ 2 1
    | 7,6=>simpa [B] using h2 2 2
    | 7,7=>simpa [B] using hJJ 2 2
  let M:bl:=Matrix.of fun r c=>B r c
  have h5:M*Mᵀ=1:=by
    ext r c
    simp only [mul_apply,transpose_apply,M,of_apply,one_apply]
    exact h3 r c
  have h6:Mᵀ*M=1:=mul_eq_one_comm.mp h5
  have hMv:M.mulVec v=0:=by
    ext r
    change dot (B r) v=0
    fin_cases r <;> dsimp only [B]
    · simp [dot,e0,sum_univ_eight,hv0]
    · exact hva
    · exact congr_arg Complex.re (hzero 0)
    · exact congr_arg Complex.im (hzero 0)
    · exact congr_arg Complex.re (hzero 1)
    · exact congr_arg Complex.im (hzero 1)
    · exact congr_arg Complex.re (hzero 2)
    · exact congr_arg Complex.im (hzero 2)
  calc v=(1:bl).mulVec v:=(Matrix.one_mulVec v).symm
    _=(Mᵀ*M).mulVec v:=by rw [h6]
    _=Mᵀ.mulVec (M.mulVec v):=(mulVec_mulVec v Mᵀ M).symm
    _=0:=by rw [hMv,Matrix.mulVec_zero]
def S3:Set C₂ :={z | normSq z.1+normSq z.2=1}
lemma j4:IsCompact S3:=by
  have hcl:IsClosed S3:=by
    have h0:Continuous (fun z:C₂=>normSq z.1+normSq z.2) :=
      (Complex.continuous_normSq.comp continuous_fst).add (Complex.continuous_normSq.comp continuous_snd)
    exact isClosed_eq h0 ctsConst
  have h3:S3⊆closedBall (0:C₂) 1:=by
    intro z hz
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    have h1:normSq z.1≤ 1:=by linarith [normSq_nonneg z.2,hz.out]
    have h2:normSq z.2≤ 1:=by linarith [normSq_nonneg z.1,hz.out]
    have hn:∀ w:ℂ,normSq w≤ 1→ ‖w‖≤ 1:=fun w hw=>by
      have hsq:‖w‖^2≤ 1^2:=by rw [sq_norm];linarith
      nlinarith [norm_nonneg w]
    exact max_le (hn z.1 h1) (hn z.2 h2)
  exact (isCompact_closedBall (0:C₂) 1).of_isClosed_subset hcl h3
noncomputable def e7 (a b t:ℝ):ℝ :=
  smoothTransition ((t - a)/(b - a))
lemma f4 (a b:ℝ):Smooth (e7 a b) :=
  smoothTransition.contDiff.comp ((smId.sub smConst).div_const (b - a))
lemma e4 {a b t:ℝ} (hab:a< b) (ht:t≤ a):e7 a b t=0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
lemma e3 {a b t:ℝ} (hab:a< b) (ht:b≤ t):e7 a b t=1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
lemma j9 (a b t:ℝ):0≤ e7 a b t :=
  smoothTransition.nonneg _
lemma j8 (a b t:ℝ):e7 a b t≤ 1 :=
  smoothTransition.le_one _
lemma u8 (x:ℝ):smoothTransition (1 - x)=1 - smoothTransition x:=by
  have hd:expNegInvGlue x+expNegInvGlue (1 - x)≠0:=(smoothTransition.pos_denom x).ne'
  simp only [smoothTransition,sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp [hd]
  ring
noncomputable def d7 (c t:ℝ):ℝ :=
  let s:=e7 (c/2) c t
  t*s+(c/2)*(1 - s)
lemma d6 (c:ℝ):Smooth (d7 c) :=
  (smId.mul (f4 (c/2) c)).add
    (smConst.mul (smConst.sub (f4 (c/2) c)))
lemma ca {c:ℝ} (hc:0< c) (t:ℝ):c/2≤ d7 c t:=by
  have hab:c/2< c:=by linarith
  have hs0:0≤ e7 (c/2) c t:=j9 _ _ _
  have hs1:e7 (c/2) c t≤ 1:=j8 _ _ _
  by_cases ht:t≤ c/2
  · simp only [d7,e4 hab ht,mul_zero,sub_zero,mul_one,zero_add,le_refl]
  · simp only [d7];nlinarith
lemma c8 {c:ℝ} (hc:0< c) (t:ℝ):0< d7 c t :=
  lt_of_lt_of_le (by linarith) (ca hc t)
lemma b4 {c t:ℝ} (hc:0< c) (ht:c≤ t):d7 c t=t:=by
  have hab:c/2< c:=by linarith
  simp only [d7,e3 hab ht,mul_one,sub_self,mul_zero,add_zero]
lemma w5 {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h:E × ℝ→ F} (hh:Smooth h) (hper:∀ x t,h (x,t+2*pi)=h (x,t))
    {x:E} {w:ℂ} (hw:w≠0) :
    ContDiffAt ℝ ∞ (fun p:E × ℂ=>h (p.1,arg p.2)) (x,w):=by
  have h0:∀ u:ℂ,u∈Complex.slitPlane→ ContDiffAt ℝ ∞ arg u:=fun u hu=>by
    have h6:ContDiffAt ℝ ∞ Complex.log u:=(Complex.contDiffAt_log hu).restrict_scalars ℝ
    have him:ContDiffAt ℝ ∞ (fun z:ℂ=>(Complex.log z).im) u :=
      cIM.contDiffAt.comp u h6
    simpa only [Complex.log_im] using him
  by_cases hslit:w∈Complex.slitPlane
  · exact hh.contDiffAt.comp (x,w) (contDiffAt_fst.prodMk ((h0 w hslit).comp (x,w) contDiffAt_snd))
  · have hre:w.re< 0:=by
      rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      rcases lt_or_eq_of_le hslit.1 with hlt | heq
      · exact hlt
      · exfalso;exact hw (Complex.ext heq hslit.2)
    have h1:-w∈Complex.slitPlane:=by
      rw [Complex.mem_slitPlane_iff];left;simp [hre]
    have h2:ContDiffAt ℝ ∞ (fun p:E × ℂ=>h (p.1,arg (-p.2)+pi)) (x,w) :=
      hh.contDiffAt.comp (x,w) (contDiffAt_fst.prodMk
        (((h0 (-w) h1).comp w contDiffAt_id.neg |>.comp (x,w) contDiffAt_snd).add contDiffAt_const))
    have hev:(fun p:E × ℂ=>h (p.1,arg p.2)) =ᶠ[nhds (x,w)]
        fun p:E × ℂ=>h (p.1,arg (-p.2)+pi):=by
      have h4:IsOpen {p:E × ℂ | p.2.re< 0} :=
        isOpen_lt (Complex.continuous_re.comp continuous_snd) ctsConst
      filter_upwards [h4.mem_nhds hre] with p hp
      have h5:p.2.re< 0:=hp
      rcases lt_trichotomy p.2.im 0 with him | him | him
      · have ha:=Complex.arg_neg_eq_arg_add_pi_of_im_neg him
        have h3:arg p.2+2*pi=arg (-p.2)+pi:=by linarith
        rw [← hper p.1 (arg p.2),h3]
      · have ha1:arg p.2=pi:=Complex.arg_eq_pi_iff.mpr ⟨h5,him⟩
        have ha2:arg (-p.2)=0:=Complex.arg_eq_zero_iff.mpr ⟨by simp;linarith,by simp [him]⟩
        rw [ha1,ha2,zero_add]
      · have ha:=Complex.arg_neg_eq_arg_sub_pi_of_im_pos him
        have h3:arg p.2=arg (-p.2)+pi:=by linarith
        rw [h3]
    exact h2.congr_of_eventuallyEq hev
lemma n6 {w:ℂ} (hw:‖w‖=1) (hre:0< w.re) :
    exp ((arctan (w.im/w.re):ℂ)*I)=w:=by
  have h2:w.re^2+w.im^2=1:=by
    have:=sq_norm w;rw [hw,one_pow,normSq_apply] at this;linarith
  have h1:1+(w.im/w.re)^2=(1/w.re)^2:=by
    field_simp [hre.ne'];linarith
  have h0:sqrt (1+(w.im/w.re)^2)=1/w.re:=by
    rw [h1,Real.sqrt_sq (by positivity)]
  rw [exp_mul_I,← ofReal_cos,← ofReal_sin,
    Real.cos_arctan,Real.sin_arctan,h0]
  apply Complex.ext
  · simp
  · simp;field_simp [hre.ne']
set_option maxHeartbeats 800000 in
lemma n3 {g:C₂ → ℂ} (hg:Smooth g)
    (hg_unit:∀ z∈S3,‖g z‖=1) :
    ∃ Θ:C₂ → ℝ,Smooth Θ ∧
      ∀ z∈S3,exp ((Θ z:ℂ)*I)=g z:=by
  let pN:C₂:=(1,0)
  let pS:C₂:=(-1,0)
  have hpN:pN∈S3:=by simp [S3,pN]
  have hpS:pS∈S3:=by simp [S3,pS]
  obtain ⟨r,hr_pos,hr⟩:=Metric.continuousAt_iff.mp (hg.continuous.continuousAt (x:=pS)) (1/2) (by norm_num)
  let δ:ℝ:=min (1/4) (r^2/8)
  have hδ_pos:0< δ:=lt_min (by norm_num) (by positivity)
  have hδ_le:δ≤ 1/4:=min_le_left _ _
  have h51:∀ z∈S3,z.1.re≤ -1+2*δ→ (1/2:ℝ)< (g z*star (g pS)).re:=by
    intro z hz hzr
    have h60:z.1.re^2+z.1.im^2+(z.2.re^2+z.2.im^2)=1:=by
      have h:=hz.out;simp only [normSq_apply] at h;linarith
    have hd1:normSq (z.1 - (-1:ℂ))≤ 4*δ:=by
      simp only [sub_neg_eq_add,normSq_apply,add_re,add_im,
        Complex.one_re,Complex.one_im,add_zero]
      nlinarith [sq_nonneg z.2.re,sq_nonneg z.2.im]
    have hd2:normSq z.2≤ 4*δ:=by
      simp only [normSq_apply]
      nlinarith [sq_nonneg (z.1.re+1),sq_nonneg z.1.im]
    have h4δ:4*δ< r^2:=by
      have:δ≤ r^2/8:=min_le_right _ _
      nlinarith
    have h29:dist z pS< r:=by
      rw [Prod.dist_eq,max_lt_iff]
      constructor
      · rw [Complex.dist_eq];have hsq:‖z.1 - (-1:ℂ)‖^2< r^2:=by rw [sq_norm];linarith
        nlinarith [norm_nonneg (z.1 - (-1:ℂ))]
      · rw [dist_zero_right];have hsq:‖z.2‖^2< r^2:=by rw [sq_norm];linarith
        nlinarith [norm_nonneg z.2]
    have hgd:‖g z - g pS‖< 1/2:=by simpa [Complex.dist_eq] using hr h29
    have h30:g z*star (g pS)=1+(g z - g pS)*star (g pS):=by
      have h1:g pS*star (g pS)=1:=by
        rw [star_def,mul_conj,← sq_norm,hg_unit pS hpS];simp
      linear_combination h1
    rw [h30,add_re,Complex.one_re]
    have hle:|((g z - g pS)*star (g pS)).re|≤ ‖(g z - g pS)*star (g pS)‖:=Complex.abs_re_le_norm _
    rw [norm_mul,norm_star,hg_unit pS hpS,mul_one] at hle
    linarith [(abs_le.mp hle).1]
  let wS:C₂ → ℂ:=fun z=>g z*star (g pS)
  let ΘS:C₂ → ℝ:=fun z=>arg (g pS)+arctan ((wS z).im/d7 (1/2) (wS z).re)
  have h31:Smooth wS:=hg.mul smConst
  have hΘS_sm:Smooth ΘS :=
    smConst.add (Real.contDiff_arctan.comp ((cIM.comp h31).div
      ((d6 (1/2)).comp (cRE.comp h31))
      (fun z=>(c8 (by norm_num:(0:ℝ)< 1/2) _).ne')))
  have hΘS_eq:∀ z∈S3,z.1.re≤ -1+2*δ→ exp ((ΘS z:ℂ)*I)=g z:=by
    intro z hz hzr
    have h52:(1/2:ℝ)< (wS z).re:=h51 z hz hzr
    have h36:‖wS z‖=1:=by simp [wS,hg_unit z hz,hg_unit pS hpS]
    have h37:exp ((arg (g pS):ℂ)*I)=g pS:=by
      have h:=norm_mul_exp_arg_mul_I (g pS);rw [hg_unit pS hpS] at h;simpa using h
    have h47:exp ((arctan ((wS z).im/d7 (1/2) (wS z).re):ℂ)*I)=wS z:=by
      rw [b4 (by norm_num) h52.le]
      exact n6 h36 (by linarith)
    simp only [ΘS,ofReal_add,add_mul,exp_add,h37,h47,wS]
    have h1:g pS*star (g pS)=1:=by
      rw [star_def,mul_conj,← sq_norm,hg_unit pS hpS];simp
    calc g pS*(g z*star (g pS))=g z*(g pS*star (g pS)):=by ring
      _=g z:=by rw [h1,mul_one]
  let KN:Set C₂ :={z∈S3 | -1+δ≤ z.1.re}
  have hKN:IsCompact KN:=j4.of_isClosed_subset
    (j4.isClosed.inter (isClosed_le ctsConst (Complex.continuous_re.comp continuous_fst)))
    (fun _ h=>h.1)
  let seg:ℝ→ C₂ → C₂ :=fun t z=>(1 - t)•pN+t•z
  have h17:Smooth (uncurry seg) :=
    ((smConst.sub smFst).smul smConst).add (smFst.smul smSnd)
  have h38:∀ t∈Icc (0:ℝ) 1,∀ z∈KN,
      δ/2≤ normSq (seg t z).1+normSq (seg t z).2:=by
    intro t ht z ⟨hz,hzr⟩
    have h60:z.1.re^2+z.1.im^2+(z.2.re^2+z.2.im^2)=1:=by
      have h:=hz.out;simp only [normSq_apply] at h;linarith
    have heq:normSq (seg t z).1+normSq (seg t z).2 =
        (1 - t)^2+t^2+2*t*(1 - t)*z.1.re:=by
      simp only [seg,pN,normSq_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        add_re,add_im,real_smul,mul_re,mul_im,
        ofReal_re,ofReal_im,Complex.one_re,Complex.one_im,zero_re,zero_im]
      nlinarith
    rw [heq]
    have h1:2*t*(1 - t)*(-1+δ)≤ 2*t*(1 - t)*z.1.re :=
      mul_le_mul_of_nonneg_left hzr (by nlinarith [ht.1,ht.2])
    nlinarith [sq_nonneg (1 - 2*t),hδ_le]
  let γ:ℝ→ C₂ → C₂ :=fun t z =>
    (sqrt (d7 (δ/2) (normSq (seg t z).1+normSq (seg t z).2)))⁻¹•seg t z
  have hγ_sm:Smooth (uncurry γ):=by
    have h39:Smooth (fun p:ℝ × C₂  =>
        normSq (seg p.1 p.2).1+normSq (seg p.1 p.2).2):=by
      have heq:(fun p:ℝ × C₂ =>normSq (seg p.1 p.2).1+normSq (seg p.1 p.2).2) =
          fun p=>(seg p.1 p.2).1.re*(seg p.1 p.2).1.re+(seg p.1 p.2).1.im*(seg p.1 p.2).1.im +
                   ((seg p.1 p.2).2.re*(seg p.1 p.2).2.re+(seg p.1 p.2).2.im*(seg p.1 p.2).2.im):=by
        ext p;simp [normSq_apply]
      rw [heq]
      have h1:=smFst.comp h17;have h2:=smSnd.comp h17
      exact (((cRE.comp h1).mul (cRE.comp h1)).add
        ((cIM.comp h1).mul (cIM.comp h1))).add
        (((cRE.comp h2).mul (cRE.comp h2)).add
        ((cIM.comp h2).mul (cIM.comp h2)))
    have h40:=(d6 (δ/2)).comp h39
    exact ((h40.sqrt (fun p=>(c8 (by linarith) _).ne')).inv
      (fun p=>(sqrt_pos.mpr (c8 (by linarith) _)).ne')).smul h17
  have hγ_S3:∀ t∈Icc (0:ℝ) 1,∀ z∈KN,γ t z∈S3:=by
    intro t ht z hz
    have hlb:=h38 t ht z hz
    have h23:0< normSq (seg t z).1+normSq (seg t z).2:=lt_of_lt_of_le (by linarith) hlb
    simp only [S3,mem_ofPred_eq,γ,Prod.smul_fst,Prod.smul_snd,real_smul,
      normSq_mul,normSq_ofReal,b4 (by linarith:0< δ/2) hlb]
    have hsq:sqrt (normSq (seg t z).1+normSq (seg t z).2)^2 =
        normSq (seg t z).1+normSq (seg t z).2:=sq_sqrt h23.le
    have hne:sqrt (normSq (seg t z).1+normSq (seg t z).2)≠0:=sqrt_ne_zero'.mpr h23
    field_simp [hne];linarith
  have hγ_0:∀ z∈KN,γ 0 z=pN:=fun z hz=>by
    have hs:seg 0 z=pN:=by simp [seg]
    have h1:normSq pN.1+normSq pN.2=1:=hpN
    simp only [γ,hs,h1,b4 (by linarith:0< δ/2) (by linarith:δ/2≤ 1),
      sqrt_one,inv_one,one_smul]
  have hγ_1:∀ z∈KN,γ 1 z=z:=fun z hz=>by
    have hs:seg 1 z=z:=by simp [seg]
    have h1:normSq z.1+normSq z.2=1:=hz.1
    simp only [γ,hs,h1,b4 (by linarith:0< δ/2) (by linarith:δ/2≤ 1),
      sqrt_one,inv_one,one_smul]
  have hgγ_uc:UniformContinuousOn (fun p:ℝ × C₂ =>g (γ p.1 p.2)) (Icc (0:ℝ) 1 ×ˢ KN) :=
    (isCompact_Icc.prod hKN).uniformContinuousOn_of_continuous ((hg.comp hγ_sm).continuous.continuousOn)
  rcases Metric.uniformContinuousOn_iff.mp hgγ_uc (1/2) (by norm_num) with ⟨ε,hε_pos,hε⟩
  obtain ⟨N0,hN0⟩:=exists_nat_gt (1/ε)
  let N:ℕ:=max N0 1
  have h10:(0:ℝ)< (N:ℝ):=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N0 1))
  have h32:(1:ℝ)/(N:ℝ)< ε:=by
    have h53:1/ε< (N:ℝ):=lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 1)
    exact (div_lt_iff₀ h10).mpr (by have:=(div_lt_iff₀ hε_pos).mp h53;linarith)
  let h6:ℕ→ C₂ → ℂ:=fun m z =>
    g (γ (((m+1:ℕ):ℝ)/(N:ℝ)) z)*star (g (γ ((m:ℝ)/(N:ℝ)) z))
  let ΘN:C₂ → ℝ:=fun z =>
    arg (g pN)+∑ m∈Finset.range N,arctan ((h6 m z).im/d7 (1/2) (h6 m z).re)
  have hγ_t:∀ t:ℝ,Smooth (γ t):=fun t=>by
    have heq:γ t=uncurry γ∘fun z:C₂=>(t,z):=rfl
    rw [heq];exact hγ_sm.comp (smConst.prodMk smId)
  have h16:∀ m:ℕ,Smooth (h6 m):=fun m=>by
    have h1:Smooth (fun z=>g (γ (((m+1:ℕ):ℝ)/(N:ℝ)) z)):=hg.comp (hγ_t _)
    have h2:Smooth (fun z=>star (g (γ ((m:ℝ)/(N:ℝ)) z))) :=
      cCJ.comp (hg.comp (hγ_t _))
    exact h1.mul h2
  have hΘN_sm:Smooth ΘN :=
    smConst.add (ContDiff.sum fun m _=>Real.contDiff_arctan.comp
      ((cIM.comp (h16 m)).div
        ((d6 (1/2)).comp (cRE.comp (h16 m)))
        (fun z=>(c8 (by norm_num:(0:ℝ)< 1/2) _).ne')))
  have hΘN_eq:∀ z∈KN,exp ((ΘN z:ℂ)*I)=g z:=by
    intro z hz
    have h33:∀ m< N,exp ((arctan ((h6 m z).im/d7 (1/2) (h6 m z).re):ℂ)*I) =
        h6 m z:=fun m hm=>by
      set t1:ℝ:=(m:ℝ)/(N:ℝ)
      set t2:ℝ:=((m+1:ℕ):ℝ)/(N:ℝ)
      have ht1:t1∈Icc (0:ℝ) 1:=⟨div_nonneg (Nat.cast_nonneg _) h10.le,
        (div_le_one h10).mpr (by exact_mod_cast hm.le)⟩
      have ht2:t2∈Icc (0:ℝ) 1:=⟨div_nonneg (Nat.cast_nonneg _) h10.le,
        (div_le_one h10).mpr (by exact_mod_cast Nat.succ_le_of_lt hm)⟩
      have h29:dist (t2,z) (t1,z)< ε:=by
        rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
        have hd:t2 - t1=1/(N:ℝ):=by simp only [t1,t2];push_cast;ring
        rw [hd,abs_of_pos (by positivity)];exact h32
      have hgd:‖g (γ t2 z) - g (γ t1 z)‖< 1/2:=by
        simpa [Complex.dist_eq] using hε (t2,z) ⟨ht2,hz⟩ (t1,z) ⟨ht1,hz⟩ h29
      have hu1:‖g (γ t1 z)‖=1:=hg_unit _ (hγ_S3 t1 ht1 z hz)
      have hu2:‖g (γ t2 z)‖=1:=hg_unit _ (hγ_S3 t2 ht2 z hz)
      have hre:(1/2:ℝ)< (h6 m z).re:=by
        have h30:h6 m z=1+(g (γ t2 z) - g (γ t1 z))*star (g (γ t1 z)):=by
          have h1:g (γ t1 z)*star (g (γ t1 z))=1:=by
            rw [star_def,mul_conj,← sq_norm,hu1];simp
          simp only [h6,t1,t2];linear_combination h1
        rw [h30,add_re,Complex.one_re]
        have hle:=Complex.abs_re_le_norm ((g (γ t2 z) - g (γ t1 z))*star (g (γ t1 z)))
        rw [norm_mul,norm_star,hu1,mul_one] at hle
        linarith [(abs_le.mp hle).1]
      rw [b4 (by norm_num) hre.le]
      have h26:‖h6 m z‖=1:=by
        simp only [h6,norm_mul,norm_star]
        change ‖g (γ t2 z)‖*‖g (γ t1 z)‖=1
        rw [hu2,hu1,mul_one]
      exact n6 h26 (by linarith)
    have h54:∀ k≤ N,
        g pN*∏ m∈Finset.range k,h6 m z=g (γ ((k:ℝ)/(N:ℝ)) z):=by
      intro k hk;induction k with
      | zero=>simp [hγ_0 z hz]
      | succ k ih =>
        rw [Finset.prod_range_succ,← mul_assoc,ih (Nat.le_of_succ_le hk)]
        have ht:(k:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1:=⟨div_nonneg (Nat.cast_nonneg _) h10.le,
          (div_le_one h10).mpr (by exact_mod_cast (Nat.le_of_succ_le hk))⟩
        have h1:g (γ ((k:ℝ)/(N:ℝ)) z)*star (g (γ ((k:ℝ)/(N:ℝ)) z))=1:=by
          rw [star_def,mul_conj,← sq_norm,hg_unit _ (hγ_S3 _ ht z hz)];simp
        simp only [h6]
        calc g (γ ((k:ℝ)/(N:ℝ)) z)*(g (γ (((k+1:ℕ):ℝ)/(N:ℝ)) z)*star (g (γ ((k:ℝ)/(N:ℝ)) z)))
           =g (γ (((k+1:ℕ):ℝ)/(N:ℝ)) z)*(g (γ ((k:ℝ)/(N:ℝ)) z)*star (g (γ ((k:ℝ)/(N:ℝ)) z))):=by ring
          _=g (γ (((k+1:ℕ):ℝ)/(N:ℝ)) z):=by rw [h1,mul_one]
    have h41:exp ((arg (g pN):ℂ)*I)=g pN:=by
      have h:=norm_mul_exp_arg_mul_I (g pN);rw [hg_unit pN hpN] at h;simpa using h
    simp only [ΘN,ofReal_add,ofReal_sum,add_mul,sum_mul,
      exp_add,Complex.exp_sum,h41]
    rw [Finset.prod_congr rfl (fun m hm=>h33 m (Finset.mem_range.mp hm)),
      h54 N le_rfl,div_self h10.ne',hγ_1 z hz]
  let A:Set C₂ :={z∈S3 | -1+δ≤ z.1.re∧z.1.re≤ -1+2*δ}
  have h5:0< 1 - (-1+δ)^2:=by nlinarith [hδ_pos,hδ_le]
  let z0:C₂:=(⟨-1+δ,0⟩,⟨sqrt (1 - (-1+δ)^2),0⟩)
  have h18:z0∈A:=by
    refine ⟨?_,le_rfl,by linarith⟩
    simp only [S3,mem_ofPred_eq,z0,normSq_apply,mul_zero,add_zero]
    rw [Real.mul_self_sqrt h5.le];ring
  have h27:∀ z∈A,JoinedIn A z z0:=by
    intro z ⟨hzS,hzl,hzr⟩
    have h11:0< 1 - z.1.re^2:=by nlinarith [hδ_pos,hδ_le]
    let r_z:ℝ:=sqrt (1 - z.1.re^2)
    let r_0:ℝ:=sqrt (1 - (-1+δ)^2)
    have h42:0< r_z:=sqrt_pos.mpr h11
    have h14:0< r_0:=sqrt_pos.mpr h5
    let z1:C₂:=(⟨-1+δ,(r_0/r_z)*z.1.im⟩,⟨(r_0/r_z)*z.2.re,(r_0/r_z)*z.2.im⟩)
    have h19:z.1.im^2+z.2.re^2+z.2.im^2=1 - z.1.re^2:=by
      have h:=hzS.out;simp only [normSq_apply] at h;linarith
    have h34:z1∈A:=by
      refine ⟨?_,le_rfl,by linarith⟩
      simp only [S3,mem_ofPred_eq,z1,normSq_apply]
      have h1:(r_0/r_z)^2*(z.1.im^2+z.2.re^2+z.2.im^2)=1 - (-1+δ)^2:=by
        rw [h19,div_pow,sq_sqrt h5.le,sq_sqrt h11.le,div_mul_cancel₀ _ h11.ne']
      linear_combination h1
    have h12:∀ {f1 f2:unitInterval→ ℝ},Continuous f1→ Continuous f2 →
        Continuous (fun t=>(⟨f1 t,f2 t⟩:ℂ)):=fun {f1 f2} hf1 hf2=>by
      have heq:(fun t=>(⟨f1 t,f2 t⟩:ℂ))=fun t=>(f1 t:ℂ)+(f2 t:ℂ)*I:=by
        ext t;apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp hf1).add ((Complex.continuous_ofReal.comp hf2).mul ctsConst)
    have h48:JoinedIn A z z1:=by
      let x_t:ℝ→ ℝ:=fun t=>(1 - t)*z.1.re+t*(-1+δ)
      let sc:ℝ→ ℝ:=fun t=>sqrt (1 - x_t t^2)/r_z
      let p1:ℝ→ C₂:=fun t=>(⟨x_t t,sc t*z.1.im⟩,⟨sc t*z.2.re,sc t*z.2.im⟩)
      have h28:∀ t:unitInterval,-1+δ≤ x_t t∧x_t t≤ -1+2*δ:=fun t=>by
        simp only [x_t];constructor <;> nlinarith [t.2.1,t.2.2]
      have h35:Continuous (fun t:unitInterval=>p1 t):=by
        have hxt:Continuous (fun t:unitInterval=>x_t t) :=
          ((ctsConst.sub continuous_subtype_val).mul ctsConst).add (continuous_subtype_val.mul ctsConst)
        have hsc:Continuous (fun t:unitInterval=>sc t) :=
          (Real.continuous_sqrt.comp (ctsConst.sub (hxt.pow 2))).div_const r_z
        exact (h12 hxt (hsc.mul ctsConst)).prodMk
          (h12 (hsc.mul ctsConst) (hsc.mul ctsConst))
      refine ⟨⟨⟨fun t=>p1 t,h35⟩,?_,?_⟩,fun t=>?_⟩
      · ext <;> simp [p1,x_t,sc,r_z,div_self h42.ne']
      · ext <;> simp [p1,x_t,sc,z1,r_0]
      · change p1 t∈A
        have hxb:=h28 t
        have h23:0< 1 - x_t t^2:=by nlinarith [hδ_pos,hδ_le]
        refine ⟨?_,hxb.1,hxb.2⟩
        simp only [S3,mem_ofPred_eq,p1,normSq_apply]
        have h1:sc t^2*(z.1.im^2+z.2.re^2+z.2.im^2)=1 - x_t t^2:=by
          simp only [sc,r_z];rw [h19,div_pow,sq_sqrt h23.le,sq_sqrt h11.le,
            div_mul_cancel₀ _ h11.ne']
        linear_combination h1
    have h15:∀ (w₁ w₂:C₂),w₁∈S3→ w₂∈S3→ w₁.1.re=-1+δ→ w₂.1.re=-1+δ →
        (w₁.1.im*w₂.1.im+w₁.2.re*w₂.2.re+w₁.2.im*w₂.2.im)≠-(1 - (-1+δ)^2) →
        JoinedIn A w₁ w₂:=by
      intro w₁ w₂ hw1 hw2 hre1 hre2 hna
      let v1:Fin 3→ ℝ:=![w₁.1.im,w₁.2.re,w₁.2.im]
      let v2:Fin 3→ ℝ:=![w₂.1.im,w₂.2.re,w₂.2.im]
      have hv1:v1 0^2+v1 1^2+v1 2^2=1 - (-1+δ)^2:=by
        have h:=hw1.out;simp only [normSq_apply,hre1] at h
        simp only [v1,cons_val_zero,cons_val_one,cons_val];linarith
      have hv2:v2 0^2+v2 1^2+v2 2^2=1 - (-1+δ)^2:=by
        have h:=hw2.out;simp only [normSq_apply,hre2] at h
        simp only [v2,cons_val_zero,cons_val_one,cons_val];linarith
      let mix:ℝ→ Fin 3→ ℝ:=fun t j=>(1 - t)*v1 j+t*v2 j
      have h20:∀ t:unitInterval,0< mix t 0^2+mix t 1^2+mix t 2^2:=fun t=>by
        have h61:v1 0*v2 0+v1 1*v2 1+v1 2*v2 2 > -(1 - (-1+δ)^2):=by
          have hge:-(1 - (-1+δ)^2)≤ v1 0*v2 0+v1 1*v2 1+v1 2*v2 2:=by
            nlinarith [sq_nonneg (v1 0+v2 0),sq_nonneg (v1 1+v2 1),sq_nonneg (v1 2+v2 2)]
          exact lt_of_le_of_ne hge (by simpa [v1,v2] using hna.symm)
        have h62:mix t 0^2+mix t 1^2+mix t 2^2 =
            ((1 - t)^2+t^2)*(1 - (-1+δ)^2)+2*t*(1 - t)*(v1 0*v2 0+v1 1*v2 1+v1 2*v2 2):=by
          simp only [mix];linear_combination (1 - (t:ℝ))^2*hv1+(t:ℝ)^2*hv2
        rw [h62]
        by_cases h0:(t:ℝ)=0
        · rw [h0];nlinarith [h5]
        · by_cases h1:(t:ℝ)=1
          · rw [h1];nlinarith [h5]
          · have ht0:0< (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm h0)
            have ht1:(t:ℝ)< 1:=lt_of_le_of_ne t.2.2 h1
            have h59:2*(t:ℝ)*(1 - t)*(-(1 - (-1+δ)^2)) <
                2*(t:ℝ)*(1 - t)*(v1 0*v2 0+v1 1*v2 1+v1 2*v2 2) :=
              mul_lt_mul_of_pos_left h61 (by nlinarith)
            nlinarith [sq_nonneg (1 - 2*(t:ℝ))]
      let sc:ℝ→ ℝ:=fun t=>r_0/sqrt (mix t 0^2+mix t 1^2+mix t 2^2)
      let p:ℝ→ C₂:=fun t=>(⟨-1+δ,sc t*mix t 0⟩,⟨sc t*mix t 1,sc t*mix t 2⟩)
      have h43:Continuous (fun t:unitInterval=>p t):=by
        have hm:∀ j:Fin 3,Continuous (fun t:unitInterval=>mix t j):=fun j =>
          ((ctsConst.sub continuous_subtype_val).mul ctsConst).add (continuous_subtype_val.mul ctsConst)
        have hsc:Continuous (fun t:unitInterval=>sc t) :=
          ctsConst.div (Real.continuous_sqrt.comp (((hm 0).pow 2).add ((hm 1).pow 2) |>.add ((hm 2).pow 2)))
            (fun t=>(sqrt_pos.mpr (h20 t)).ne')
        exact (h12 ctsConst (hsc.mul (hm 0))).prodMk
          (h12 (hsc.mul (hm 1)) (hsc.mul (hm 2)))
      refine ⟨⟨⟨fun t=>p t,h43⟩,?_,?_⟩,fun t=>?_⟩
      · have h0:sqrt (mix 0 0^2+mix 0 1^2+mix 0 2^2)=r_0:=by
          simp only [mix,sub_zero,one_mul,zero_mul,add_zero,hv1,r_0]
        have h63:sc 0=1:=by simp only [sc,h0,div_self h14.ne']
        apply Prod.ext <;> apply Complex.ext <;>
          simp [p,h63,mix,v1,hre1]
      · have h1:sqrt (mix 1 0^2+mix 1 1^2+mix 1 2^2)=r_0:=by
          simp only [mix,sub_self,zero_mul,one_mul,zero_add,hv2,r_0]
        have h64:sc 1=1:=by simp only [sc,h1,div_self h14.ne']
        apply Prod.ext <;> apply Complex.ext <;>
          simp [p,h64,mix,v2,hre2]
      · change p t∈A
        refine ⟨?_,le_rfl,by linarith⟩
        simp only [S3,mem_ofPred_eq,p,normSq_apply]
        have h23:=h20 t
        have hsq:sc t^2*(mix t 0^2+mix t 1^2+mix t 2^2)=1 - (-1+δ)^2:=by
          simp only [sc,r_0];rw [div_pow,sq_sqrt h5.le,sq_sqrt h23.le,
            div_mul_cancel₀ _ h23.ne']
        linear_combination hsq
    have h49:JoinedIn A z1 z0:=by
      by_cases hna:z1.1.im*z0.1.im+z1.2.re*z0.2.re+z1.2.im*z0.2.im≠-(1 - (-1+δ)^2)
      · exact h15 z1 z0 h34.1 h18.1 rfl rfl hna
      · push Not at hna
        let h21:C₂:=(⟨-1+δ,r_0⟩,0)
        have h46:h21∈S3:=by
          simp only [S3,mem_ofPred_eq,h21,normSq_apply,r_0,zero_re,zero_im,
            mul_zero,add_zero]
          rw [Real.mul_self_sqrt h5.le];ring
        have h44:z1.1.im=0:=by
          have h1:z1.2.re*r_0=-(1 - (-1+δ)^2):=by simpa [z0,r_0] using hna
          have h2:z1.2.re=-r_0:=by
            have:z1.2.re*r_0=-r_0*r_0:=by rw [h1,neg_mul,Real.mul_self_sqrt h5.le]
            exact mul_right_cancel₀ h14.ne' this
          have h3:=h34.1.out
          simp only [normSq_apply,z1] at h3
          have h4:z1.2.re^2=1 - (-1+δ)^2:=by rw [h2,neg_sq,sq_sqrt h5.le]
          change (-1+δ)*(-1+δ)+z1.1.im*z1.1.im+(z1.2.re*z1.2.re+z1.2.im*z1.2.im)=1 at h3
          nlinarith [sq_nonneg z1.1.im,sq_nonneg z1.2.im]
        have h1:JoinedIn A z1 h21:=h15 z1 h21 h34.1 h46 rfl rfl (by
          simp only [h21,h44,zero_re,zero_im,mul_zero,zero_mul,add_zero]
          linarith [h5])
        have h2:JoinedIn A h21 z0:=h15 h21 z0 h46 h18.1 rfl rfl (by
          simp only [h21,z0,zero_re,zero_im,mul_zero,zero_mul,add_zero]
          linarith [h5])
        exact h1.trans h2
    exact h48.trans h49
  have h45:IsPreconnected A :=
    (IsPathConnected.isConnected ⟨z0,h18,fun z hz=>(h27 z hz).symm⟩).isPreconnected
  have h13:∀ z∈A,∃ k:ℤ,ΘN z - ΘS z=(k:ℝ)*(2*pi):=by
    intro z hz
    have h1:=hΘN_eq z ⟨hz.1,hz.2.1⟩
    have h2:=hΘS_eq z hz.1 hz.2.2
    have h55:exp (((ΘN z - ΘS z:ℝ):ℂ)*I)=1:=by
      rw [ofReal_sub,sub_mul,exp_sub,h1,h2,div_self]
      intro h0;have:=hg_unit z hz.1;rw [h0,norm_zero] at this;norm_num at this
    rcases exp_eq_one_iff.mp h55 with ⟨k,hk⟩
    refine ⟨k,?_⟩
    have h30:=congr_arg (fun w:ℂ=>(w/I).re) hk
    simp only [mul_div_cancel_right₀ _ I_ne_zero,ofReal_re] at h30
    have h68:((k:ℂ)*(2*(pi:ℂ)*I)/I).re=(k:ℝ)*(2*pi):=by
      have:(k:ℂ)*(2*(pi:ℂ)*I)/I=Complex.ofReal ((k:ℝ)*(2*pi)):=by
        field_simp [I_ne_zero];push_cast;ring
      rw [this,ofReal_re]
    linarith
  obtain ⟨k0,hk0⟩:=h13 z0 h18
  have h22:∀ z∈A,ΘN z - ΘS z=(k0:ℝ)*(2*pi):=by
    let D:C₂ → ℝ:=fun z=>ΘN z - ΘS z
    have h24:Continuous D:=hΘN_sm.continuous.sub hΘS_sm.continuous
    let U:Set C₂ :={z | |D z - (k0:ℝ)*(2*pi)|< pi}
    let V:Set C₂ :={z | pi< |D z - (k0:ℝ)*(2*pi)|}
    have hU:IsOpen U:=isOpen_lt (continuous_abs.comp (h24.sub ctsConst)) ctsConst
    have hV:IsOpen V:=isOpen_lt ctsConst (continuous_abs.comp (h24.sub ctsConst))
    have h56:A⊆U ∪ V:=fun z hz=>by
      rcases h13 z hz with ⟨k,hk⟩
      have h25:D z - (k0:ℝ)*(2*pi)=((k - k0:ℤ):ℝ)*(2*pi):=by
        simp only [D,hk];push_cast;ring
      by_cases heq:k=k0
      · left;simp only [U,mem_ofPred_eq,h25,heq,sub_self,Int.cast_zero,zero_mul,abs_zero,pi_pos]
      · right
        have h1:(1:ℝ)≤ |((k - k0:ℤ):ℝ)|:=by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr heq)
        simp only [V,mem_ofPred_eq,h25,abs_mul,abs_of_pos (by linarith [pi_pos]:0< 2*pi)]
        nlinarith [pi_pos]
    have h57:A ∩ (U ∩ V)=∅:=by
      ext z;simp only [Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false,not_and,U,V,mem_ofPred_eq]
      intro _ h1 h2;linarith
    have h58:z0∈A ∩ U:=⟨h18,by simp [U,D,hk0,pi_pos]⟩
    have h65:A⊆U:=fun z hz=>by
      rcases h56 hz with hu | hv
      · exact hu
      · exfalso
        have hne:=h45 U V hU hV h56 ⟨z0,h58⟩ ⟨z,hz,hv⟩
        rw [h57] at hne
        exact hne.ne_empty rfl
    intro z hz
    rcases h13 z hz with ⟨k,hk⟩
    have hu:|D z - (k0:ℝ)*(2*pi)|< pi:=h65 hz
    have h25:D z - (k0:ℝ)*(2*pi)=((k - k0:ℤ):ℝ)*(2*pi):=by
      simp only [D,hk];push_cast;ring
    by_contra hne
    have h66:k≠k0:=fun heq=>hne (by rw [hk,heq])
    have h1:(1:ℝ)≤ |((k - k0:ℤ):ℝ)|:=by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h66)
    rw [h25,abs_mul,abs_of_pos (by linarith [pi_pos]:0< 2*pi)] at hu
    nlinarith [pi_pos]
  let β:C₂ → ℝ:=fun z=>e7 (-1+δ) (-1+2*δ) z.1.re
  let Θ:C₂ → ℝ:=fun z=>β z*ΘN z+(1 - β z)*(ΘS z+(k0:ℝ)*(2*pi))
  have hβ_sm:Smooth β:=(f4 _ _).comp (cRE.comp smFst)
  refine ⟨Θ,(hβ_sm.mul hΘN_sm).add ((smConst.sub hβ_sm).mul (hΘS_sm.add smConst)),fun z hz=>?_⟩
  have h50:∀ w∈S3,w.1.re≤ -1+2*δ →
      exp (((ΘS w+(k0:ℝ)*(2*pi):ℝ):ℂ)*I)=g w:=fun w hw hwr=>by
    rw [ofReal_add,add_mul,exp_add,hΘS_eq w hw hwr]
    have h67:exp ((((k0:ℝ)*(2*pi):ℝ):ℂ)*I)=1:=by
      rw [show (((k0:ℝ)*(2*pi):ℝ):ℂ)*I=(k0:ℂ)*(2*pi*I) by push_cast;ring]
      exact Complex.exp_int_mul_two_pi_mul_I k0
    rw [h67,mul_one]
  by_cases h1:z.1.re≤ -1+δ
  · have hb0:β z=0:=e4 (by linarith) h1
    simp only [Θ,hb0,zero_mul,sub_zero,one_mul,zero_add]
    exact h50 z hz (by linarith)
  · by_cases h2:-1+2*δ≤ z.1.re
    · have hb1:β z=1:=e3 (by linarith) h2
      simp only [Θ,hb1,one_mul,sub_self,zero_mul,add_zero]
      exact hΘN_eq z ⟨hz,by linarith⟩
    · have hzA:z∈A:=⟨hz,by linarith,by linarith⟩
      have heq:ΘS z+(k0:ℝ)*(2*pi)=ΘN z:=by linarith [h22 z hzA]
      have hΘeq:Θ z=ΘN z:=by simp only [Θ,heq];ring
      rw [hΘeq]
      exact hΘN_eq z ⟨hz,by linarith⟩
noncomputable def ω3:ℂ:=⟨-1/2,sqrt 3/2⟩
lemma ω3_sq_eq_star:ω3^2=star ω3:=by
  have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω3,sq] <;> linarith
lemma ω3_cube:ω3^3=1:=by
  have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω3,pow_succ,pow_zero,one_mul,mul_re,mul_im,Complex.one_re]
    linear_combination (3/8:ℝ)*h3
  · simp only [ω3,pow_succ,pow_zero,one_mul,mul_re,mul_im,Complex.one_im]
    linear_combination -(sqrt 3/8)*h3
lemma ω3_norm:‖ω3‖=1:=by
  have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
  have hsq:normSq ω3=1:=by simp [ω3,normSq_apply];linarith
  have hn:‖ω3‖^2=1:=by rw [sq_norm,hsq]
  nlinarith [norm_nonneg ω3]
lemma ω3_sum:1+ω3+ω3^2=0:=by
  rw [ω3_sq_eq_star]
  exact Complex.ext (by simp [ω3];ring) (by simp [ω3])
def p5:Equiv.Perm (Fin 3) :=
  Equiv.swap (0:Fin 3) 1*Equiv.swap 0 2
lemma ce:Equiv.Perm.sign p5=1:=by
  simp [p5]
lemma bu :
    m0 p5 0=1∧m0 p5 1=2∧m0 p5 2=0∧m0 p5 3=3:=by
  decide
noncomputable def ch:p9 :=
  Matrix.of fun r c =>
    if r.val< 3∧c.val< 3 then ((sqrt 3:ℂ)⁻¹)*ω3^(r.val*c.val)
    else if r=3∧c=3 then 1 else 0
lemma bo :
    diagonal ![1,ω3,ω3^2,1]*ch=Matrix.of (fun r c=>ch r (m0 p5 c)):=by
  have hω3:ω3^3=1:=ω3_cube
  have hω6:ω3^6=1:=by rw [show (6:ℕ)=3*2 by rfl,pow_mul,hω3,one_pow]
  ext r c
  simp only [mul_apply,diagonal_apply,of_apply,sum_univ_four]
  fin_cases r <;> fin_cases c <;>
    simp [bu,ch] <;>
    (ring_nf;try simp [hω3,hω6])
noncomputable def e8 (z:C₂):p9 :=
  Matrix.of fun r c =>
    if r=0∧c=0 then 1
    else if r=1∧c=1 then z.1
    else if r=1∧c=2 then -star z.2
    else if r=2∧c=1 then z.2
    else if r=2∧c=2 then star z.1
    else if r=3∧c=3 then 1
    else 0
lemma u4:Smooth e8:=by
  rw [Smooth,k3];intro r c
  simp only [e8,of_apply]
  split_ifs
  · exact smConst
  · exact smFst
  · exact (cCJ.comp smSnd).neg
  · exact smSnd
  · exact cCJ.comp smFst
  · exact smConst
  · exact smConst
lemma i2 {z:C₂} (hz:z∈S3):e6 (e8 z):=by
  intro i j
  have h1:star z.1*z.1+star z.2*z.2=1:=by
    have h:=hz.out
    have hc:∀ w:ℂ,star w*w=(normSq w:ℂ):=fun w=>by
      rw [mul_comm,star_def,mul_conj]
    rw [hc z.1,hc z.2,← ofReal_add,h,ofReal_one]
  have h2:z.1*star z.1+z.2*star z.2=1:=by simpa [mul_comm] using h1
  simp only [star_def] at h1 h2
  fin_cases i <;> fin_cases j <;> simp [sum_univ_four,e8] <;>
    first | exact h1 | exact h2 | linear_combination h2 | ring
lemma m6 (lam:ℂ) (z:C₂) :
    e8 (lam*z.1,lam*z.2)=e8 z*diagonal ![1,lam,star lam,1]:=by
  ext r c
  simp only [mul_apply,diagonal_apply]
  fin_cases r <;> fin_cases c <;> simp [e8] <;> ring
lemma z9 (θ φ:ℝ) :
    e8 ((cos (θ/2):ℂ),(sin (θ/2):ℂ)*exp ((φ:ℂ)*I)) =
    o3 ![θ,φ]:=by
  have h0:(starRingEnd ℂ) (exp ((φ:ℂ)*I))=exp (-((φ:ℂ)*I)):=by
    rw [← exp_conj,map_mul,conj_ofReal,conj_I];ring_nf
  have h1:(starRingEnd ℂ) (Complex.cos ((θ:ℂ)/2))=Complex.cos ((θ:ℂ)/2):=by
    rw [show (θ:ℂ)/2=((θ/2:ℝ):ℂ) by push_cast;rfl,← ofReal_cos,conj_ofReal]
  have h2:(starRingEnd ℂ) (Complex.sin ((θ:ℂ)/2))=Complex.sin ((θ:ℂ)/2):=by
    rw [show (θ:ℂ)/2=((θ/2:ℝ):ℂ) by push_cast;rfl,← ofReal_sin,conj_ofReal]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [e8,o3,l8,h0,h1,h2]
noncomputable def l2 (k:ℤ) (w:ℂ):ℂ :=
  if 0≤ k then w^k.natAbs else star (w^k.natAbs)
lemma u5 (k:ℤ):Smooth (l2 k):=by
  by_cases hk:0≤ k
  · have h:l2 k=fun w=>w^k.natAbs:=funext fun w=>by simp [l2,hk]
    rw [h];exact smId.pow k.natAbs
  · have h:l2 k=fun w=>star (w^k.natAbs):=funext fun w=>by simp [l2,hk]
    rw [h];exact cCJ.comp (smId.pow k.natAbs)
lemma w6 (k:ℤ) (a b:ℂ):l2 k (a*b)=l2 k a*l2 k b:=by
  by_cases hk:0≤ k <;> simp [l2,hk,mul_pow,star_mul']
lemma o8 (k:ℤ) (r:ℝ):l2 k (r:ℂ)=((r^k.natAbs:ℝ):ℂ):=by
  by_cases hk:0≤ k <;> simp [l2,hk]
lemma p0 (k:ℤ) (w:ℂ):normSq (l2 k w)=normSq w^k.natAbs:=by
  by_cases hk:0≤ k <;> simp [l2,hk,normSq_conj]
lemma y8 (k:ℤ) (α:ℝ) :
    l2 k (exp ((α:ℂ)*I))=exp ((((k:ℝ)*α:ℝ):ℂ)*I):=by
  by_cases hk:0≤ k
  · have h0:(k.natAbs:ℂ)=(k:ℂ):=by rw [← Int.cast_natCast,Int.natAbs_of_nonneg hk]
    simp only [l2,hk,↓reduceIte,← exp_nat_mul]
    congr 1;push_cast;rw [h0];ring
  · have h0:(k.natAbs:ℝ)=-(k:ℝ):=by
      have hZ:(k.natAbs:ℤ)=-k:=Int.ofNat_natAbs_of_nonpos (le_of_not_ge hk)
      have hR:=congr_arg (Int.cast (R:=ℝ)) hZ
      simpa using hR
    simp only [l2,hk,↓reduceIte,← exp_nat_mul,star_def,← exp_conj,
      map_mul,conj_ofReal,conj_I,map_natCast]
    congr 1;push_cast;rw [show (k.natAbs:ℂ)=((k.natAbs:ℝ):ℂ) by push_cast;rfl,h0];push_cast;ring
noncomputable def k9 (k:ℤ) (w:ℂ):ℂ :=
  l2 k w/((sqrt (d7 (1/32) (normSq w))^k.natAbs:ℝ):ℂ)
lemma n4 (k:ℤ):Smooth (k9 k):=by
  have h0:Smooth (fun w:ℂ=>normSq w):=by
    have heq:(fun w:ℂ=>normSq w)=fun w=>w.re*w.re+w.im*w.im:=by
      ext w;simp [normSq_apply]
    rw [heq];exact (cRE.mul cRE).add (cIM.mul cIM)
  have heq:k9 k=fun w:ℂ =>
      l2 k w*(((sqrt (d7 (1/32) (normSq w))^k.natAbs)⁻¹:ℝ):ℂ):=by
    ext w;simp [k9,div_eq_mul_inv]
  rw [heq]
  refine (u5 k).mul (cOR.comp ?_)
  exact ((((d6 (1/32)).comp h0).sqrt
    (fun w=>(c8 (by norm_num) _).ne')).pow k.natAbs).inv
    (fun w=>pow_ne_zero _ (sqrt_pos.mpr (c8 (by norm_num) _)).ne')
lemma w3 (k:ℤ) (α:ℝ) (w:ℂ) :
    k9 k (exp ((α:ℂ)*I)*w) =
    exp ((((k:ℝ)*α:ℝ):ℂ)*I)*k9 k w:=by
  have hn:normSq (exp ((α:ℂ)*I))=1:=by
    rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  simp only [k9,w6,y8,normSq_mul,hn,one_mul];ring
lemma n5 (k:ℤ) {w:ℂ} (hw:1/32≤ normSq w) :
    k9 k w=l2 k (w/(‖w‖:ℂ)):=by
  have hpf:d7 (1/32) (normSq w)=normSq w:=b4 (by norm_num) hw
  have hne:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr (by
    have h0:0< normSq w:=by linarith
    rw [norm_def];exact (sqrt_pos.mpr h0).ne')
  have h2:l2 k (w/(‖w‖:ℂ))=l2 k w/((‖w‖^k.natAbs:ℝ):ℂ):=by
    have h3:w/(‖w‖:ℂ)*(‖w‖:ℂ)=w:=div_mul_cancel₀ w hne
    have h1:=congr_arg (l2 k) h3
    rw [w6,o8] at h1
    exact (eq_div_iff (by exact_mod_cast pow_ne_zero k.natAbs (ofReal_ne_zero.mp hne))).mpr h1
  rw [h2];simp only [k9,hpf,norm_def]
lemma r9 (k:ℤ) {w:ℂ} (hw:1/32≤ normSq w) :
    normSq (k9 k w)=1:=by
  have h0:0< normSq w:=by linarith
  have hpf:d7 (1/32) (normSq w)=normSq w:=b4 (by norm_num) hw
  simp only [k9,hpf,map_div₀,p0,normSq_ofReal,← sq,← pow_mul]
  have hsq:sqrt (normSq w)^(k.natAbs*2)=normSq w^k.natAbs:=by
    rw [mul_comm,pow_mul,sq_sqrt h0.le]
  rw [hsq,div_self (pow_ne_zero _ h0.ne')]
lemma s5 (k:ℤ) {z₁ z₂:ℂ} (h1:1/32≤ normSq z₁) (h2:1/32≤ normSq z₂) :
    k9 k z₁*exp ((((k:ℝ)*arg (z₂*star z₁):ℝ):ℂ)*I)=k9 k z₂:=by
  have h4:z₁≠0:=fun h0=>by simp [h0] at h1;linarith
  have h5:z₂≠0:=fun h0=>by simp [h0] at h2;linarith
  have h3:z₁/(‖z₁‖:ℂ)*exp ((arg (z₂*star z₁):ℂ)*I)=z₂/(‖z₂‖:ℂ):=by
    have h10:=norm_mul_exp_arg_mul_I (z₂*star z₁)
    have h13:‖z₂*star z₁‖=‖z₂‖*‖z₁‖:=by simp
    have h14:z₁*star z₁=((‖z₁‖^2:ℝ):ℂ):=by rw [star_def,mul_conj,sq_norm]
    have h11:(‖z₁‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h4)
    have h15:(‖z₂‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h5)
    rw [h13] at h10
    have h16:(‖z₂‖:ℂ)*(‖z₁‖:ℂ)*exp ((arg (z₂*star z₁):ℂ)*I)=z₂*star z₁:=by
      simpa [ofReal_mul] using h10
    have h12:z₁*((‖z₂‖:ℂ)*(‖z₁‖:ℂ)*exp ((arg (z₂*star z₁):ℂ)*I)) =
        z₂*((‖z₁‖:ℂ)*(‖z₁‖:ℂ)):=by
      rw [h16];calc z₁*(z₂*star z₁)=z₂*(z₁*star z₁):=by ring
        _=z₂*((‖z₁‖:ℂ)*(‖z₁‖:ℂ)):=by rw [h14];push_cast;ring
    have h6:z₁*exp ((arg (z₂*star z₁):ℂ)*I)*(‖z₂‖:ℂ)=z₂*(‖z₁‖:ℂ):=by
      apply mul_right_cancel₀ h11;linear_combination h12
    rw [div_mul_eq_mul_div,div_eq_div_iff h11 h15];exact h6
  rw [n5 k h1,n5 k h2,← y8,← w6,h3]
noncomputable def f5 (w:ℂ) (u v:Octonion):Octonion :=
  w.re•v+w.im•octMul u v
lemma w7 (w₁ w₂:ℂ) {u:Octonion} (hu0:u 0=0) (hu1:dot u u=1) (v:Octonion) :
    f5 (w₁*w₂) u v=f5 w₁ u (f5 w₂ u v):=by
  simp only [f5,mul_re,mul_im,i4,g9,
    f9 _ _ hu0,hu1,neg_one_smul]
  ext k;simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul];ring
lemma s1 (w:ℂ) {u v:Octonion} (hu0:u 0=0) (hu1:dot u u=1) (hv1:dot v v=1) :
    dot (f5 w u v) (f5 w u v)=normSq w:=by
  have hJv:dot (octMul u v) (octMul u v)=1:=by rw [j1 _ _ hu0,hu1,hv1,mul_one]
  have h0:dot v (octMul u v)=0:=by
    have:=c7 u v v hu0;rw [d4] at this;linarith
  simp only [f5,e9,c6,d8,b9,
    d4 (octMul u v) v,hv1,hJv,h0,normSq_apply]
  ring
lemma u9 (w:ℂ) {P:bl} {u v:Octonion}
    (hcomm:P*i6 u=i6 u*P) (hv:P.mulVec v=v) :
    P.mulVec (f5 w u v)=f5 w u v:=by
  have hJv:P.mulVec (octMul u v)=octMul u v:=by
    have h1:(P*i6 u).mulVec v=(i6 u*P).mulVec v:=by rw [hcomm]
    rw [← mulVec_mulVec,← mulVec_mulVec,hv] at h1
    simpa [k6] using h1
  simp only [f5,mulVec_add,mulVec_smul,hv,hJv]
lemma x7 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w:E→ ℂ} {u v:E→ Octonion}
    (hw:Smooth w) (hu:Smooth u) (hv:Smooth v) :
    Smooth (fun x=>f5 (w x) (u x) (v x)) :=
  ((cRE.comp hw).smul hv).add
    ((cIM.comp hw).smul (h7 hu hv))
noncomputable def f8 (z:C₂):ℝ:=normSq z.1+normSq z.2
noncomputable def i7 (r:ℝ):ℝ:=pi*e7 (1/4) (3/4) r
noncomputable def h8 (z:C₂):C₂ :=
  let r:=normSq z.2
  ((((cos (i7 r/2)/sqrt (d7 (1/8) (1 - r))):ℝ):ℂ)*z.1,
   (((sin (i7 r/2)/sqrt (d7 (1/8) r)):ℝ):ℂ)*z.2)
noncomputable def l7 (h:ℝ) (z:C₂):C₂ :=
  (1 - e7 0 1 h)•z+e7 0 1 h•h8 z
noncomputable def p6 (h:ℝ) (z:C₂):C₂ :=
  (sqrt (d7 (1/2) (f8 (l7 h z))))⁻¹•l7 h z
lemma j7:Smooth f8:=by
  have heq:f8=fun z=>z.1.re*z.1.re+z.1.im*z.1.im+(z.2.re*z.2.re+z.2.im*z.2.im):=by
    ext z;simp [f8,normSq_apply]
  rw [heq]
  exact (((cRE.comp smFst).mul (cRE.comp smFst)).add
    ((cIM.comp smFst).mul (cIM.comp smFst))).add
    (((cRE.comp smSnd).mul (cRE.comp smSnd)).add
    ((cIM.comp smSnd).mul (cIM.comp smSnd)))
lemma y7:Smooth h8:=by
  have h0:Smooth (fun z:C₂=>normSq z.2):=by
    have heq:(fun z:C₂=>normSq z.2)=fun z=>z.2.re*z.2.re+z.2.im*z.2.im:=by
      ext z;simp [normSq_apply]
    rw [heq];exact ((cRE.comp smSnd).mul (cRE.comp smSnd)).add
      ((cIM.comp smSnd).mul (cIM.comp smSnd))
  have hρ:Smooth i7:=smConst.mul (f4 _ _)
  have hc:Smooth (fun r:ℝ=>cos (i7 r/2)/sqrt (d7 (1/8) (1 - r))) :=
    (contDiff_cos.comp (hρ.div_const 2)).div
      (((d6 (1/8)).comp (smConst.sub smId)).sqrt
        (fun r=>(c8 (by norm_num) _).ne'))
      (fun r=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')
  have hd:Smooth (fun r:ℝ=>sin (i7 r/2)/sqrt (d7 (1/8) r)) :=
    (contDiff_sin.comp (hρ.div_const 2)).div
      (((d6 (1/8)).comp smId).sqrt
        (fun r=>(c8 (by norm_num) _).ne'))
      (fun r=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')
  exact ((cOR.comp (hc.comp h0)).mul smFst).prodMk
    ((cOR.comp (hd.comp h0)).mul smSnd)
lemma ax (r:ℝ):0≤ i7 r∧i7 r≤ pi :=
  ⟨mul_nonneg pi_pos.le (j9 _ _ _),
   mul_le_of_le_one_right pi_pos.le (j8 _ _ _)⟩
lemma o1 {z:C₂} (hz:z∈S3):h8 z∈S3:=by
  set r:ℝ:=normSq z.2
  have hr1:normSq z.1=1 - r:=by linarith [hz.out]
  have h1:(cos (i7 r/2)/sqrt (d7 (1/8) (1 - r)))^2*(1 - r)=cos (i7 r/2)^2:=by
    by_cases h34:3/4≤ r
    · have hρp:i7 r=pi:=by simp only [i7,e3 (by norm_num:(1/4:ℝ)< 3/4) h34,mul_one]
      simp [hρp,cos_pi_div_two]
    · push Not at h34
      have hpf:d7 (1/8) (1 - r)=1 - r:=b4 (by norm_num) (by linarith)
      have h0:0< 1 - r:=by linarith
      simp only [hpf,div_pow,sq_sqrt h0.le,div_mul_cancel₀ _ h0.ne']
  have h2:(sin (i7 r/2)/sqrt (d7 (1/8) r))^2*r=sin (i7 r/2)^2:=by
    by_cases h14:r≤ 1/4
    · have hρ0:i7 r=0:=by simp only [i7,e4 (by norm_num:(1/4:ℝ)< 3/4) h14,mul_zero]
      simp [hρ0]
    · push Not at h14
      have hpf:d7 (1/8) r=r:=b4 (by norm_num) (by linarith)
      have h0:0< r:=by linarith
      simp only [hpf,div_pow,sq_sqrt h0.le,div_mul_cancel₀ _ h0.ne']
  simp only [S3,mem_ofPred_eq,h8,normSq_mul,normSq_ofReal,← sq,hr1]
  rw [h1,h2,cos_sq_add_sin_sq]
lemma al:Smooth (uncurry p6):=by
  have h0:Smooth (uncurry l7) :=
    ((smConst.sub ((f4 0 1).comp smFst)).smul smSnd).add
      (((f4 0 1).comp smFst).smul (y7.comp smSnd))
  exact (((d6 (1/2)).comp (j7.comp h0)).sqrt
    (fun p=>(c8 (by norm_num) _).ne') |>.inv
    (fun p=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')).smul h0
lemma cf (h:ℝ) {z:C₂} (hz:z∈S3):p6 h z∈S3:=by
  set lam:ℝ:=e7 0 1 h
  have h6:0≤ lam:=j9 _ _ _
  have h10:lam≤ 1:=j8 _ _ _
  have ⟨h0,h1⟩:=ax (normSq z.2)
  have hc0:0≤ cos (i7 (normSq z.2)/2)/sqrt (d7 (1/8) (1 - normSq z.2)) :=
    div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩) (sqrt_nonneg _)
  have hd0:0≤ sin (i7 (normSq z.2)/2)/sqrt (d7 (1/8) (normSq z.2)) :=
    div_nonneg (sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩) (sqrt_nonneg _)
  have hψz:normSq (h8 z).1+normSq (h8 z).2=1:=o1 hz
  have hz1:normSq z.1+normSq z.2=1:=hz.out
  have hre:0≤ (z.1*star (h8 z).1+z.2*star (h8 z).2).re:=by
    have h4:∀ (a:ℝ) (w:ℂ),(w*star ((a:ℂ)*w)).re=a*normSq w:=fun a w=>by
      rw [star_mul',star_def,conj_ofReal,← mul_assoc,mul_comm w (a:ℂ),mul_assoc,
        mul_conj,← ofReal_mul,ofReal_re]
    simp only [h8,add_re,h4]
    exact add_nonneg (mul_nonneg hc0 (normSq_nonneg _)) (mul_nonneg hd0 (normSq_nonneg _))
  have h5:f8 (l7 h z)=(1 - lam)^2+lam^2+2*lam*(1 - lam)*(z.1*star (h8 z).1+z.2*star (h8 z).2).re:=by
    simp only [f8,l7,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul,
      normSq_apply,add_re,add_im,mul_re,mul_im,
      ofReal_re,ofReal_im,star_def,Complex.conj_re,Complex.conj_im]
    simp only [normSq_apply] at hψz hz1
    linear_combination (1 - lam)^2*hz1+lam^2*hψz
  have hlb:1/2≤ f8 (l7 h z):=by
    have h2:0≤ 2*lam*(1 - lam)*(z.1*star (h8 z).1+z.2*star (h8 z).2).re :=
      mul_nonneg (by nlinarith) hre
    rw [h5];nlinarith [sq_nonneg (1 - 2*lam),h2]
  have h3:0< f8 (l7 h z):=lt_of_lt_of_le (by norm_num) hlb
  simp only [S3,mem_ofPred_eq,p6,Prod.smul_fst,Prod.smul_snd,real_smul,
    normSq_mul,normSq_ofReal,b4 (by norm_num:(0:ℝ)< 1/2) hlb]
  have hsq:sqrt (f8 (l7 h z))^2=f8 (l7 h z):=sq_sqrt h3.le
  have hne:sqrt (f8 (l7 h z))≠0:=sqrt_ne_zero'.mpr h3
  simp only [f8] at hsq hne ⊢;field_simp [hne];linarith
lemma ad {z:C₂} (hz:z∈S3):p6 0 z=z:=by
  have h0:l7 0 z=z:=by simp [l7,e4 zero_lt_one le_rfl]
  simp only [p6,h0,show f8 z=1 from hz.out,
    b4 (by norm_num:(0:ℝ)< 1/2) (by norm_num:(1/2:ℝ)≤ 1),
    sqrt_one,inv_one,one_smul]
lemma bx {z:C₂} (hz:z∈S3):p6 1 z=h8 z:=by
  have h0:l7 1 z=h8 z:=by simp [l7,e3 zero_lt_one le_rfl]
  simp only [p6,h0,show f8 (h8 z)=1 from o1 hz,
    b4 (by norm_num:(0:ℝ)< 1/2) (by norm_num:(1/2:ℝ)≤ 1),
    sqrt_one,inv_one,one_smul]
lemma y9 (α:ℝ) (z:C₂) :
    h8 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
    (exp ((α:ℂ)*I)*(h8 z).1,exp ((α:ℂ)*I)*(h8 z).2):=by
  have hu:normSq (exp ((α:ℂ)*I))=1:=by
    rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  simp only [h8,normSq_mul,hu,one_mul];apply Prod.ext <;> ring
set_option maxHeartbeats 1600000 in
lemma p7 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (i:Fin 3) :
    ∃ (ki:ℤ) (t:C₂ → Octonion),
      Smooth t ∧
      (∀ z∈S3,dot (t z) (t z)=1∧(Matrix.of ((f (e8 (h8 z))).2 i)).mulVec (t z)=t z) ∧
      (∀ z∈S3,∀ α:ℝ,
        t (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          f5 (exp ((((ki:ℝ)*α:ℝ):ℂ)*I)) (f (e8 (h8 z))).1 (t z)):=by
  let g:(Fin 2→ ℝ)→ OctonionFlag:=f∘o3
  have hg:Smooth g:=hf.comp aq
  have h12:∀ x,IsOctonionFlag (g x):=fun x=>hf_flag _ (o7 x)
  have h13:∀ θ φ:ℝ,o3 ![θ,φ+2*pi]=o3 ![θ,φ]:=fun θ φ =>
    ak 1 2 θ φ
  have h41:∀ φ:ℝ,o3 ![0,φ]=1:=fun φ=>bp 1 2 (by decide) φ
  have h11:∀ φ:ℝ,g ![pi,φ]=g ![pi,0]:=fun φ=>by
    have h43:∀ r:ℝ,‖exp (-((r:ℂ)*I))‖=1:=fun r=>by
      rw [← neg_mul,← ofReal_neg];exact norm_exp_ofReal_mul_I (-r)
    simp only [g,comp_apply,o3,cons_val_zero,cons_val_one]
    rw [cj 1 2 (by decide) φ]
    exact hf_diag _ (s4 1 2 (by decide) pi 0) _
      (fun j=>by split_ifs <;> simp [norm_exp_ofReal_mul_I,h43])
  obtain ⟨x0,hx0_u,hx0_in,_⟩:=o9 (h12 ![0,0]) i
  have h58:Smooth (uncurry fun (θ φ:ℝ)=>ba g i ![θ,φ]) :=
    (bz hg i).comp (contDiff_pi.mpr fun j=>by fin_cases j <;> [exact smFst;exact smSnd])
  obtain ⟨q,hq_sm,hq_u,hq_in,hq_0,hq_per⟩ :=
    m3 (E:=ℝ) (T:=pi) pi_pos
      (K:=Icc (-1:ℝ) (2*pi+1)) isCompact_Icc
      (P:=fun θ φ=>ba g i ![θ,φ]) h58
      (fun θ _ φ _=>by ext r c;simp only [ba,transpose_apply,of_apply];exact y6 (h12 ![θ,φ]) i c r)
      (fun θ _ φ _=>by simpa [ba] using s7 (h12 ![θ,φ]) i i)
      (s0:=fun _=>x0) smConst (fun _ _=>hx0_u)
      (fun φ _=>by
        have hEq:ba g i ![0,φ]=ba g i ![0,0]:=by simp [ba,g,h41]
        rw [hEq];exact hx0_in)
      (G:=fun φ=>φ+2*pi) (fun θ φ=>by simp [ba,g,h13]) (fun _=>rfl)
  have h20:∀ θ∈Icc (-1:ℝ) (pi+1),∀ φ:ℝ,
      dot (q θ φ) (q θ φ)=1∧(ba g i ![θ,φ]).mulVec (q θ φ)=q θ φ:=by
    intro θ hθ φ
    have h17:0< 2*pi:=by linarith [pi_pos]
    let k:ℤ:=⌊φ/(2*pi)⌋
    let φ0:ℝ:=φ - (k:ℝ)*(2*pi)
    have hφ0_mem:φ0∈Icc (-1:ℝ) (2*pi+1):=by
      have h3:=(le_div_iff₀ h17).mp (Int.floor_le (φ/(2*pi)))
      have h4:=(div_lt_iff₀ h17).mp (Int.lt_floor_add_one (φ/(2*pi)))
      exact ⟨by linarith,by linarith⟩
    have h30:∀ (m:ℤ) (a b:ℝ),q a (b+(m:ℝ)*(2*pi))=q a b ∧
        o3 ![a,b+(m:ℝ)*(2*pi)]=o3 ![a,b]:=by
      intro m;induction m using Int.induction_on with
      | zero=>intro a b;simp
      | succ n ih =>
        intro a b
        have heq:b+((n+1:ℕ):ℝ)*(2*pi)=(b+(n:ℝ)*(2*pi))+2*pi:=by push_cast;ring
        rw [show ((↑n+1:ℤ):ℝ)=((n+1:ℕ):ℝ) by push_cast;rfl,heq,hq_per,h13]
        exact ih a b
      | pred n ih =>
        intro a b
        have heq:(b+((-(n:ℤ) - 1:ℤ):ℝ)*(2*pi))+2*pi=b+((-(n:ℤ):ℤ):ℝ)*(2*pi):=by push_cast;ring
        have h1:=hq_per a (b+((-(n:ℤ) - 1:ℤ):ℝ)*(2*pi))
        have h2:=h13 a (b+((-(n:ℤ) - 1:ℤ):ℝ)*(2*pi))
        rw [heq] at h1 h2;exact ⟨h1.symm.trans (ih a b).1,h2.symm.trans (ih a b).2⟩
    rw [show φ=φ0+(k:ℝ)*(2*pi) by simp [φ0],(h30 k θ φ0).1]
    have h77:ba g i ![θ,φ0+(k:ℝ)*(2*pi)]=ba g i ![θ,φ0]:=by
      simp only [ba,g,comp_apply,(h30 k θ φ0).2]
    rw [h77];exact ⟨hq_u θ hθ φ0 hφ0_mem,hq_in θ hθ φ0 hφ0_mem⟩
  have h50:∀ φ:ℝ,q 0 φ=x0:=by
    intro φ
    have h17:0< 2*pi:=by linarith [pi_pos]
    let k:ℤ:=⌊φ/(2*pi)⌋
    let φ0:ℝ:=φ - (k:ℝ)*(2*pi)
    have hφ0_mem:φ0∈Icc (-1:ℝ) (2*pi+1):=by
      have h1:=(le_div_iff₀ h17).mp (Int.floor_le (φ/(2*pi)))
      have h2:=(div_lt_iff₀ h17).mp (Int.lt_floor_add_one (φ/(2*pi)))
      exact ⟨by linarith,by linarith⟩
    have h30:∀ (m:ℤ) (b:ℝ),q 0 (b+(m:ℝ)*(2*pi))=q 0 b:=by
      intro m;induction m using Int.induction_on with
      | zero=>intro b;simp
      | succ n ih =>
        intro b
        rw [show ((↑n+1:ℤ):ℝ)=(n:ℝ)+1 by push_cast;rfl,
          show b+((n:ℝ)+1)*(2*pi)=(b+(n:ℝ)*(2*pi))+2*pi by ring,hq_per]
        exact ih b
      | pred n ih =>
        intro b
        have h1:=hq_per 0 (b+((-(n:ℤ) - 1:ℤ):ℝ)*(2*pi))
        rw [show (b+((-(n:ℤ) - 1:ℤ):ℝ)*(2*pi))+2*pi =
          b+((-(n:ℤ):ℤ):ℝ)*(2*pi) by push_cast;ring] at h1
        exact h1.symm.trans (ih b)
    rw [show φ=φ0+(k:ℝ)*(2*pi) by simp [φ0],h30 k φ0,hq_0 φ0 hφ0_mem]
  let s:(Fin 2→ ℝ)→ Octonion:=fun x=>q (x 0) (x 1)
  have h51:Smooth s :=
    hq_sm.comp ((contDiff_apply ℝ ℝ (0:Fin 2)).prodMk (contDiff_apply ℝ ℝ (1:Fin 2)))
  let α:(Fin 2→ ℝ)→ Fin 2→ ℝ:=fun x d=>dot (octMul (z2 g x) (s x)) (a8 s x d)
  have hα_sm:∀ d:Fin 2,Smooth (fun x=>α x d):=fun d=>by
    have hJs:Smooth (fun x=>octMul (z2 g x) (s x)):=h7 (smFst.comp hg) h51
    have hpd:Smooth (fun x=>a8 s x d):=(h51.fderiv_right (m:=∞) (by simp)).clm_apply smConst
    simp only [α,dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp hJs) k).mul ((contDiff_pi.mp hpd) k)
  have hα_per:∀ θ φ d,α ![θ,φ+2*pi] d=α ![θ,φ] d:=fun θ φ d=>by
    have h78:∀ y:Fin 2→ ℝ,s (y+single 1 (2*pi))=s y:=fun y=>by
      simp only [s,Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,hq_per]
    have hpt:![θ,φ+2*pi]=![θ,φ]+single 1 (2*pi):=by ext j;fin_cases j <;> simp
    have h65:a8 s (![θ,φ]+single 1 (2*pi)) d=a8 s ![θ,φ] d:=by
      simp only [a8];conv_rhs=>rw [(funext h78).symm];rw [fderiv_comp_add_right]
    have h25:z2 g ![θ,φ+2*pi]=z2 g ![θ,φ]:=by simp [z2,g,h13]
    have h79:s ![θ,φ+2*pi]=s ![θ,φ]:=by simp [s,hq_per]
    simp only [α,h25,h79];rw [hpt,h65]
  let αpi:ℝ→ ℝ:=fun φ=>α ![pi,φ] 1
  have hαpi_sm:Smooth αpi :=
    (hα_sm 1).comp (contDiff_pi.mpr fun j=>by fin_cases j <;> [exact smConst;exact smId])
  have hαpi_per:Periodic αpi (2*pi):=fun φ=>hα_per pi φ 1
  let Θ:ℝ→ ℝ:=fun φ=>∫ u in (0:ℝ)..φ,αpi u
  have hΘ_deriv:∀ φ:ℝ,HasDerivAt Θ (αpi φ) φ:=fun φ =>
    integral_hasDerivAt_right (hαpi_sm.continuous.intervalIntegrable 0 φ)
      (hαpi_sm.continuous.stronglyMeasurableAtFilter _ _) hαpi_sm.continuous.continuousAt
  have hΘ_sm:Smooth Θ:=by
    rw [Smooth,contDiff_infty_iff_deriv]
    refine ⟨fun φ=>(hΘ_deriv φ).differentiableAt,?_⟩
    have h92:deriv Θ=αpi:=funext fun φ=>(hΘ_deriv φ).deriv
    rw [h92];exact hαpi_sm
  have h28:pi∈Icc (-1:ℝ) (pi+1):=⟨by linarith [pi_pos],by linarith⟩
  have h27:∀ φ:ℝ,cos (Θ φ)•q pi φ - sin (Θ φ)•octMul (z2 g ![pi,0]) (q pi φ)=q pi 0:=by
    let h29:ℝ→ Octonion:=fun φ =>
      cos (Θ φ)•q pi φ - sin (Θ φ)•octMul (z2 g ![pi,0]) (q pi φ)
    have h44:Smooth h29 :=
      ((contDiff_cos.comp hΘ_sm).smul (hq_sm.comp (smConst.prodMk smId))).sub
        ((contDiff_sin.comp hΘ_sm).smul (h7 smConst (hq_sm.comp (smConst.prodMk smId))))
    have h59:∀ φ:ℝ,deriv h29 φ=0:=fun φ=>by
      set x:Fin 2→ ℝ:=![pi,φ]
      have h25:z2 g x=z2 g ![pi,0]:=by simp [z2,x,h11 φ]
      have hsd:HasDerivAt (fun ψ=>q pi ψ) (a8 s x 1) φ:=by
        have heq:(fun ψ=>s (update x 1 ψ))=fun ψ=>q pi ψ:=by ext ψ k;simp [s,x]
        simpa [heq,x] using hasDerivAt_update_pderiv' (h51.differentiable (by simp) x) 1
      have h52:dot (q pi φ) (a8 s x 1)=0:=by
        have hd1:HasDerivAt (fun ψ=>dot (q pi ψ) (q pi ψ)) (2*dot (q pi φ) (a8 s x 1)) φ:=by
          have h60:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin 8)))
            (fun k _=>((hasDerivAt_pi.mp hsd) k).mul ((hasDerivAt_pi.mp hsd) k))
          refine h60.congr_deriv ?_
          simp only [dot,mul_sum];exact sum_congr rfl fun k _=>by ring
        have hd2:HasDerivAt (fun ψ=>dot (q pi ψ) (q pi ψ)) 0 φ:=by
          have h36:(fun ψ=>dot (q pi ψ) (q pi ψ))=fun _=>1:=funext fun ψ=>(h20 pi h28 ψ).1
          rw [h36];exact hasDerivAt_const φ 1
        linarith [hd1.unique hd2]
      have h93:(ba g i x).mulVec (a8 s x 1)=a8 s x 1:=by
        have h94:∀ ψ,(ba g i x).mulVec (q pi ψ)=q pi ψ:=fun ψ=>by
          have hp:ba g i x=ba g i ![pi,ψ]:=by simp [ba,x,h11 φ,h11 ψ]
          rw [hp];exact (h20 pi h28 ψ).2
        have hd1:HasDerivAt (fun ψ=>(ba g i x).mulVec (q pi ψ)) ((ba g i x).mulVec (a8 s x 1)) φ:=by
          rw [hasDerivAt_pi];intro r;simp only [mulVec,dotProduct]
          exact HasDerivAt.fun_sum fun c _=>((hasDerivAt_pi.mp hsd) c).const_mul _
        simp_rw [h94] at hd1;exact hd1.unique hsd
      have h66:=n9 (h12 x) i (q pi φ) (h20 pi h28 φ).1 (h20 pi h28 φ).2
      have h67:a8 s x 1=αpi φ•octMul (z2 g ![pi,0]) (q pi φ):=by
        rw [← h25];ext r
        have hr:=congr_fun h93 r
        simp only [ba,mulVec,dotProduct,of_apply,h66] at hr
        rw [← hr]
        simp only [Pi.smul_apply,smul_eq_mul,αpi,α,s,x,cons_val_zero,cons_val_one,z2]
        have h60:∑ c:Fin 8,(q pi φ r*q pi φ c+octMul (g ![pi,φ]).1 (q pi φ) r *
            octMul (g ![pi,φ]).1 (q pi φ) c)*a8 s ![pi,φ] 1 c =
            q pi φ r*dot (q pi φ) (a8 s ![pi,φ] 1) +
            octMul (g ![pi,φ]).1 (q pi φ) r*dot (octMul (g ![pi,φ]).1 (q pi φ)) (a8 s ![pi,φ] 1):=by
          simp only [dot,mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun c _=>by ring
        have hdot0':dot (q pi φ) (a8 s ![pi,φ] 1)=0:=h52
        rw [h60,hdot0'];ring
      have h95:HasDerivAt (fun ψ=>octMul (z2 g ![pi,0]) (q pi ψ))
          (octMul (z2 g ![pi,0]) (a8 s x 1)) φ:=by
        have h96:∀ ψ,octMul (z2 g ![pi,0]) (q pi ψ)=(i6 (z2 g ![pi,0])).mulVec (q pi ψ) :=
          fun ψ=>(k6 _ _).symm
        simp_rw [h96,← k6]
        rw [hasDerivAt_pi];intro r;simp only [mulVec,dotProduct]
        exact HasDerivAt.fun_sum fun c _=>((hasDerivAt_pi.mp hsd) c).const_mul _
      have h68:HasDerivAt (fun ψ=>cos (Θ ψ)) (-sin (Θ φ)*αpi φ) φ:=by
        simpa [comp_def] using (hasDerivAt_cos (Θ φ)).comp φ (hΘ_deriv φ)
      have h69:HasDerivAt (fun ψ=>sin (Θ ψ)) (cos (Θ φ)*αpi φ) φ:=by
        simpa [comp_def] using (hasDerivAt_sin (Θ φ)).comp φ (hΘ_deriv φ)
      have h97:=(h68.fun_smul hsd).fun_sub (h69.fun_smul h95)
      rw [h97.deriv,h67,g9,
        f9 (z2 g ![pi,0]) (q pi φ) (j0 (h12 ![pi,0])),
        j2 (h12 ![pi,0]),neg_one_smul]
      ext r;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul];ring
    have h36:∀ φ₁ φ₂:ℝ,h29 φ₁=h29 φ₂ :=
      is_const_of_deriv_eq_zero (fun φ=>h44.differentiable (by simp) φ) h59
    intro φ;change h29 φ=q pi 0;rw [h36 φ 0];simp [h29,Θ]
  have h63:cos (Θ (2*pi))=1:=by
    have h80:=h27 (2*pi)
    have h81:q pi (2*pi)=q pi 0:=by simpa using hq_per pi 0
    rw [h81] at h80
    have hd:=congr_arg (dot (q pi 0)) h80
    have hqu:dot (q pi 0) (q pi 0)=1:=(h20 pi h28 0).1
    have h98:dot (q pi 0) (octMul (z2 g ![pi,0]) (q pi 0))=0:=by
      have:=c7 (z2 g ![pi,0]) (q pi 0) (q pi 0) (j0 (h12 ![pi,0]))
      rw [d4] at this;linarith
    simp only [sub_eq_add_neg,← neg_smul,c6,b9,hqu,h98] at hd
    linarith
  have h82:sin (Θ (2*pi))=0:=by
    have:=cos_sq_add_sin_sq (Θ (2*pi));rw [h63] at this;nlinarith
  have h83:exp ((Θ (2*pi):ℂ)*I)=1:=by
    rw [exp_mul_I,← ofReal_cos,← ofReal_sin,h63,h82];simp
  obtain ⟨ki,hki_C⟩:=exp_eq_one_iff.mp h83
  have h70:(ki:ℝ)*(2*pi)=Θ (2*pi):=by
    have him:=congr_arg Complex.im hki_C
    simp only [mul_im,mul_re,ofReal_re,ofReal_im,I_re,I_im,
      intCast_re,intCast_im,re_ofNat,im_ofNat,
      mul_zero,zero_mul,add_zero,mul_one,sub_zero] at him
    linarith
  let Θtilde:ℝ→ ℝ:=fun φ=>Θ φ - (ki:ℝ)*φ
  have hΘtilde_sm:Smooth Θtilde:=hΘ_sm.sub (smConst.mul smId)
  have hΘtilde_per:∀ φ:ℝ,Θtilde (φ+2*pi)=Θtilde φ:=fun φ=>by
    have h:=hαpi_per.intervalIntegral_add_eq_add 0 φ (fun t₁ t₂=>hαpi_sm.continuous.intervalIntegrable t₁ t₂)
    have hki':(∫ u in (0:ℝ)..(2*pi),αpi u)=(ki:ℝ)*(2*pi):=h70.symm
    simp only [Θtilde,Θ,zero_add] at h ⊢
    rw [h,hki'];ring
  let χ:ℝ→ ℝ:=e7 (pi/4) (3*pi/4)
  let h5:ℝ × ℝ→ Octonion:=fun p =>
    cos (χ p.1*Θtilde p.2)•q p.1 p.2 - sin (χ p.1*Θtilde p.2)•octMul (z2 g ![p.1,p.2]) (q p.1 p.2)
  have h37:Smooth h5:=by
    have hχΘ:Smooth (fun p:ℝ × ℝ=>χ p.1*Θtilde p.2) :=
      ((f4 _ _).comp smFst).mul (hΘtilde_sm.comp smSnd)
    have h84:Smooth (fun p:ℝ × ℝ=>z2 g ![p.1,p.2]) :=
      (smFst.comp hg).comp (contDiff_pi.mpr fun j=>by fin_cases j <;> [exact smFst;exact smSnd])
    exact ((contDiff_cos.comp hχΘ).smul hq_sm).sub
      ((contDiff_sin.comp hχΘ).smul (h7 h84 hq_sm))
  have h35:∀ θ φ:ℝ,h5 (θ,φ+2*pi)=h5 (θ,φ):=fun θ φ=>by
    simp only [h5,hΘtilde_per,hq_per,z2,g,comp_apply,h13]
  have h26:∀ θ∈Icc (0:ℝ) pi,∀ φ:ℝ,
      dot (h5 (θ,φ)) (h5 (θ,φ))=1∧(ba g i ![θ,φ]).mulVec (h5 (θ,φ))=h5 (θ,φ):=by
    intro θ hθ φ
    have hθI:θ∈Icc (-1:ℝ) (pi+1):=⟨by linarith [hθ.1],by linarith [hθ.2]⟩
    have ⟨hqu,hqin⟩:=h20 θ hθI φ
    have h99:h5 (θ,φ)=f5 (exp ((-(χ θ*Θtilde φ):ℝ)*I)) (z2 g ![θ,φ]) (q θ φ):=by
      simp only [h5,f5,exp_mul_I,← ofReal_cos,← ofReal_sin,
        add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
        I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero,cos_neg,sin_neg]
      ext k;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [h99]
    refine ⟨?_,u9 _ (o0 (h12 ![θ,φ]) i) hqin⟩
    rw [s1 _ (j0 (h12 ![θ,φ])) (j2 (h12 ![θ,φ])) hqu,
      ← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  have h45:∀ φ:ℝ,h5 (0,φ)=x0:=fun φ=>by
    have hχ0:χ 0=0:=e4 (by linarith [pi_pos]) (by linarith [pi_pos])
    simp [h5,hχ0,h50]
  have h38:∀ φ:ℝ,h5 (pi,φ) =
      f5 (exp ((((ki:ℝ)*φ:ℝ):ℂ)*I)) (z2 g ![pi,0]) (q pi 0):=fun φ=>by
    have hχ1:χ pi=1:=e3 (by linarith [pi_pos]) (by linarith [pi_pos])
    have h25:z2 g ![pi,φ]=z2 g ![pi,0]:=by simp [z2,h11 φ]
    have h1:h5 (pi,φ)=f5 (exp ((-(Θtilde φ):ℝ)*I)) (z2 g ![pi,0]) (q pi φ):=by
      simp only [h5,hχ1,one_mul,h25,f5,exp_mul_I,← ofReal_cos,← ofReal_sin,
        add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
        I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero,cos_neg,sin_neg]
      ext k;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have h2:q pi 0=f5 (exp ((-(Θ φ):ℝ)*I)) (z2 g ![pi,0]) (q pi φ):=by
      rw [← h27 φ]
      simp only [f5,exp_mul_I,← ofReal_cos,← ofReal_sin,
        add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
        I_re,I_im,mul_zero,mul_one,sub_zero,zero_add,add_zero,cos_neg,sin_neg]
      ext k;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    rw [h1,h2,← w7 _ _ (j0 (h12 ![pi,0])) (j2 (h12 ![pi,0])),
      ← exp_add]
    congr 2;simp only [Θtilde];push_cast;ring
  let h15:C₂ → ℝ:=fun z=>e7 (1/2) (3/4) (f8 z)
  let h6:C₂ → ℝ:=fun z=>normSq z.2/d7 (1/4) (f8 z)
  let h18:C₂ → C₂ :=fun z=>(sqrt (d7 (1/2) (f8 z)))⁻¹•z
  let h10:C₂ → Octonion:=fun z=>(f (e8 (h8 (h18 z)))).1
  have h53:Smooth (fun z:C₂=>normSq z.2):=by
    have heq:(fun z:C₂=>normSq z.2)=fun z=>z.2.re*z.2.re+z.2.im*z.2.im:=by
      ext z;simp [normSq_apply]
    rw [heq];exact ((cRE.comp smSnd).mul (cRE.comp smSnd)).add
      ((cIM.comp smSnd).mul (cIM.comp smSnd))
  have h22:Smooth h15:=(f4 _ _).comp j7
  have h21:Smooth h6 :=
    h53.div ((d6 (1/4)).comp j7) (fun z=>(c8 (by norm_num) _).ne')
  have h46:Smooth h18 :=
    (((d6 (1/2)).comp j7).sqrt (fun z=>(c8 (by norm_num) _).ne') |>.inv
      (fun z=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')).smul smId
  have h23:Smooth h10 :=
    smFst.comp (hf.comp (u4.comp (y7.comp h46)))
  have h47:∀ z:C₂,1/2≤ f8 z→ h18 z∈S3:=fun z hlb=>by
    have h61:0< f8 z:=lt_of_lt_of_le (by norm_num) hlb
    simp only [S3,mem_ofPred_eq,h18,Prod.smul_fst,Prod.smul_snd,real_smul,
      normSq_mul,normSq_ofReal,b4 (by norm_num:(0:ℝ)< 1/2) hlb]
    have hsq:sqrt (f8 z)^2=f8 z:=sq_sqrt h61.le
    have hne:sqrt (f8 z)≠0:=sqrt_ne_zero'.mpr h61
    simp only [f8] at hsq hne ⊢;field_simp [hne];linarith
  have h16:∀ z∈S3,h18 z=z:=fun z hz=>by
    simp only [h18,show f8 z=1 from hz.out,
      b4 (by norm_num:(0:ℝ)< 1/2) (by norm_num:(1/2:ℝ)≤ 1),
      sqrt_one,inv_one,one_smul]
  have hψ_f_eq:∀ z∈S3,f (e8 (h8 z))=g ![i7 (normSq z.2),arg (z.2*star z.1)]:=by
    intro z hz
    set r:ℝ:=normSq z.2
    have hr1:normSq z.1=1 - r:=by linarith [hz.out]
    by_cases h14:r≤ 1/4
    · have hρ0:i7 r=0:=by simp only [i7,e4 (by norm_num:(1/4:ℝ)< 3/4) h14,mul_zero]
      have h31:0< normSq z.1:=by linarith
      have h24:z.1≠0:=fun h0=>by simp [h0] at h31
      have h71:d7 (1/8) (normSq z.1)=normSq z.1:=b4 (by norm_num) (by linarith)
      have hψ_eq:h8 z=(z.1/(‖z.1‖:ℂ),0):=by
        have h19:normSq z.2=r:=rfl
        apply Prod.ext
        · simp only [h8,h19,hρ0,zero_div,cos_zero,← hr1,h71,norm_def,ofReal_div,ofReal_one];ring
        · simp [h8,h19,hρ0]
      have g2:‖z.1/(‖z.1‖:ℂ)‖=1:=by
        rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h24)]
      have h72:e8 (h8 z)=(1:p9)*diagonal ![1,z.1/(‖z.1‖:ℂ),star (z.1/(‖z.1‖:ℂ)),1]:=by
        rw [hψ_eq]
        have h54:(z.1/(‖z.1‖:ℂ),(0:ℂ))=(z.1/(‖z.1‖:ℂ)*(1,(0:ℂ)).1,z.1/(‖z.1‖:ℂ)*(1,(0:ℂ)).2):=by simp
        rw [h54,m6];congr 1;ext a b;fin_cases a <;> fin_cases b <;> simp [e8]
      have h1u:e6 (1:p9):=(m1 1).mp (1:U4).2
      rw [h72,hf_diag 1 h1u _ (fun j=>by fin_cases j <;> simp [h24])]
      simp [g,hρ0,h41]
    · by_cases h34:3/4≤ r
      · have hρp:i7 r=pi:=by simp only [i7,e3 (by norm_num:(1/4:ℝ)< 3/4) h34,mul_one]
        have h32:0< normSq z.2:=by linarith
        have h33:z.2≠0:=fun h0=>by simp [h0] at h32
        have hpf:d7 (1/8) r=r:=b4 (by norm_num) (by linarith)
        have hψ_eq:h8 z=(0,z.2/(‖z.2‖:ℂ)):=by
          have h19:normSq z.2=r:=rfl
          apply Prod.ext
          · simp [h8,h19,hρp,cos_pi_div_two]
          · simp only [h8,h19,hρp,sin_pi_div_two,hpf,norm_def,ofReal_div,ofReal_one];ring
        have h72:e8 (h8 z)=o3 ![pi,0] *
            diagonal ![1,z.2/(‖z.2‖:ℂ),star (z.2/(‖z.2‖:ℂ)),1]:=by
          rw [hψ_eq]
          have h54:((0:ℂ),z.2/(‖z.2‖:ℂ))=(z.2/(‖z.2‖:ℂ)*((0:ℂ),(1:ℂ)).1,z.2/(‖z.2‖:ℂ)*((0:ℂ),(1:ℂ)).2):=by simp
          rw [h54,m6];congr 1
          simpa [cos_pi_div_two,sin_pi_div_two] using z9 pi 0
        rw [h72,hf_diag _ (o7 ![pi,0]) _ (fun j=>by fin_cases j <;> simp [h33])]
        rw [hρp];exact (h11 _).symm
      · push Not at h14 h34
        have h31:0< normSq z.1:=by linarith
        have h32:0< normSq z.2:=by linarith
        have h24:z.1≠0:=fun h0=>by simp [h0] at h31
        have h33:z.2≠0:=fun h0=>by simp [h0] at h32
        have h62:d7 (1/8) (normSq z.1)=normSq z.1:=b4 (by norm_num) (by linarith)
        have h73:d7 (1/8) r=r:=b4 (by norm_num) (by linarith)
        let u1:ℂ:=z.1/(‖z.1‖:ℂ)
        have h55:‖u1‖=1:=by
          rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h24)]
        have h56:u1*exp ((arg (z.2*star z.1):ℂ)*I)=z.2/(‖z.2‖:ℂ):=by
          have h1:=s5 1 (by linarith:1/32≤ normSq z.1) (by linarith:1/32≤ normSq z.2)
          rw [n5 1 (by linarith),n5 1 (by linarith)] at h1
          simpa [l2,u1] using h1
        have hψ_eq:h8 z=(u1*(cos (i7 r/2):ℂ),
            u1*((sin (i7 r/2):ℂ)*exp ((arg (z.2*star z.1):ℂ)*I))):=by
          have h19:normSq z.2=r:=rfl
          apply Prod.ext
          · simp only [h8,h19,← hr1,h62,u1,norm_def,ofReal_div];ring
          · have h2:u1*((sin (i7 r/2):ℂ)*exp ((arg (z.2*star z.1):ℂ)*I)) =
                (sin (i7 r/2):ℂ)*(u1*exp ((arg (z.2*star z.1):ℂ)*I)):=by ring
            rw [h2,h56];simp only [h8,h19,h73,norm_def,ofReal_div];ring
        rw [hψ_eq,m6 u1 ((cos (i7 r/2):ℂ),(sin (i7 r/2):ℂ)*exp ((arg (z.2*star z.1):ℂ)*I)),z9]
        exact hf_diag _ (o7 _) _ (fun j=>by fin_cases j <;> simp [h55])
  let t:C₂ → Octonion:=fun z =>
    if h6 z≤ 13/16 then h15 z•f5 (k9 ki z.1) (h10 z) (h5 (i7 (h6 z),arg (z.2*star z.1)))
    else h15 z•f5 (k9 ki z.2) (h10 z) (q pi 0)
  have h48:∀ w:C₂,1/2< f8 w→ 3/4< h6 w→ h10 w=z2 g ![pi,0]:=fun w hns hr=>by
    have hnz:h18 w∈S3:=h47 w hns.le
    have hr2:normSq (h18 w).2=h6 w:=by
      have h61:0< f8 w:=by linarith
      have h49:d7 (1/4) (f8 w)=f8 w:=b4 (by norm_num) (by linarith)
      have h73:d7 (1/2) (f8 w)=f8 w:=b4 (by norm_num) hns.le
      simp only [h18,h6,h49,h73,Prod.smul_snd,real_smul,normSq_mul,
        normSq_ofReal]
      have hsq:sqrt (f8 w)^2=f8 w:=sq_sqrt h61.le
      rw [← sq,inv_pow,hsq,inv_mul_eq_div]
    have hρp:i7 (normSq (h18 w).2)=pi:=by
      rw [hr2];simp only [i7,e3 (by norm_num:(1/4:ℝ)< 3/4) hr.le,mul_one]
    simp only [h10,hψ_f_eq _ hnz,hρp,h11,z2]
  have h85:Smooth t:=by
    rw [Smooth,contDiff_iff_contDiffAt];intro z
    by_cases hsmall:f8 z< 1/2
    · have hev:t =ᶠ[nhds z] fun _=>0:=by
        filter_upwards [(isOpen_lt j7.continuous ctsConst).mem_nhds hsmall] with w hw
        have h74:h15 w=0:=e4 (by norm_num:(1/2:ℝ)< 3/4) hw.le
        simp only [t,h74,zero_smul,ite_self]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hsmall
      by_cases hr1:h6 z< 1/4
      · have hev:t =ᶠ[nhds z] fun w=>h15 w•f5 (k9 ki w.1) (h10 w) x0:=by
          filter_upwards [(isOpen_lt h21.continuous ctsConst).mem_nhds hr1] with w hw
          have hle:h6 w≤ 13/16:=by linarith
          have hρ0:i7 (h6 w)=0:=by simp only [i7,e4 (by norm_num:(1/4:ℝ)< 3/4) hw.le,mul_zero]
          simp only [t,hle,↓reduceIte,hρ0,h45]
        exact (h22.smul (x7 ((n4 ki).comp smFst) h23 smConst)).contDiffAt.congr_of_eventuallyEq hev
      · by_cases hr2:3/4< h6 z
        · have hev:t =ᶠ[nhds z] fun w=>h15 w•f5 (k9 ki w.2) (h10 w) (q pi 0):=by
            filter_upwards [(isOpen_lt ctsConst h21.continuous).mem_nhds hr2] with w hw
            by_cases hsh_le:f8 w≤ 1/2
            · have h74:h15 w=0:=e4 (by norm_num:(1/2:ℝ)< 3/4) hsh_le
              simp only [t,h74,zero_smul,ite_self]
            · push Not at hsh_le
              by_cases hle:h6 w≤ 13/16
              · simp only [t,hle,↓reduceIte]
                have h49:d7 (1/4) (f8 w)=f8 w:=b4 (by norm_num) (by linarith)
                have h42:0< f8 w:=by linarith
                have h39:1/32≤ normSq w.2:=by
                  have hlt:3/4< normSq w.2/f8 w:=by
                    change 3/4< normSq w.2/d7 (1/4) (f8 w) at hw;rwa [h49] at hw
                  have:=(lt_div_iff₀ h42).mp hlt;linarith
                have h40:1/32≤ normSq w.1:=by
                  have hle':normSq w.2/f8 w≤ 13/16:=by
                    change normSq w.2/d7 (1/4) (f8 w)≤ 13/16 at hle;rwa [h49] at hle
                  have g11:=(div_le_iff₀ h42).mp hle'
                  have h60:normSq w.1+normSq w.2=f8 w:=rfl
                  linarith
                have hρp:i7 (h6 w)=pi:=by
                  simp only [i7,e3 (by norm_num:(1/4:ℝ)< 3/4) hw.le,mul_one]
                have h86:h10 w=z2 g ![pi,0]:=h48 w hsh_le hw
                rw [hρp,h38,h86,← w7 _ _ (j0 (h12 ![pi,0])) (j2 (h12 ![pi,0])),
                  s5 ki h40 h39]
              · simp only [t,hle,↓reduceIte]
          exact (h22.smul (x7 ((n4 ki).comp smSnd) h23 smConst)).contDiffAt.congr_of_eventuallyEq hev
        · push Not at hr1 hr2
          have hpf:d7 (1/4) (f8 z)=f8 z:=b4 (by norm_num) (by linarith)
          have h33:z.2≠0:=fun h0=>by
            have hr0:h6 z=0:=by simp [h6,h0]
            linarith
          have h24:z.1≠0:=fun h0=>by
            have hns:f8 z=normSq z.2:=by simp [f8,h0]
            have hpf':d7 (1/4) (normSq z.2)=normSq z.2:=by rwa [hns] at hpf
            have g10:h6 z=1:=by simp only [h6,hns,hpf'];exact div_self (by linarith)
            linarith
          have h87:z.2*star z.1≠0:=mul_ne_zero h33 (star_ne_zero.mpr h24)
          have h88:h6 z< 13/16:=by linarith
          have hev:t =ᶠ[nhds z] fun w=>h15 w•f5 (k9 ki w.1) (h10 w) (h5 (i7 (h6 w),arg (w.2*star w.1))):=by
            filter_upwards [(isOpen_lt h21.continuous ctsConst).mem_nhds h88] with w hw
            simp only [t,hw.le,↓reduceIte]
          have h64:ContDiffAt ℝ ∞ (fun w:C₂=>h5 (i7 (h6 w),arg (w.2*star w.1))) z:=by
            have hst:Smooth (fun w:C₂=>(i7 (h6 w),w.2*star w.1)) :=
              ((smConst.mul (f4 _ _)).comp h21).prodMk
                (smSnd.mul (cCJ.comp smFst))
            change ContDiffAt ℝ ∞ ((fun p:ℝ × ℂ=>h5 (p.1,arg p.2)) ∘
              fun w:C₂=>(i7 (h6 w),w.2*star w.1)) z
            exact (w5 h37 h35 h87).comp z hst.contDiffAt
          have g1:ContDiffAt ℝ ∞ (fun w=>f5 (k9 ki w.1) (h10 w) (h5 (i7 (h6 w),arg (w.2*star w.1)))) z :=
            ((cRE.comp ((n4 ki).comp smFst)).contDiffAt.smul h64).add
              ((cIM.comp ((n4 ki).comp smFst)).contDiffAt.smul
                (h7 smFst smSnd |>.contDiffAt.comp z (h23.contDiffAt.prodMk h64)))
          exact (h22.contDiffAt.smul g1).congr_of_eventuallyEq hev
  refine ⟨ki,t,h85,?_,?_⟩
  · intro z hz
    have hns:f8 z=1:=hz.out
    have hsh:h15 z=1:=e3 (by norm_num:(1/2:ℝ)< 3/4) (by linarith)
    have h49:d7 (1/4) 1=1:=b4 (by norm_num) (by norm_num)
    have hr:h6 z=normSq z.2:=by simp only [h6,hns,h49,div_one]
    have hnz:h18 z=z:=h16 z hz
    have hfl:IsOctonionFlag (f (e8 (h8 z))):=hf_flag _ (i2 (o1 hz))
    have h25:h10 z=(f (e8 (h8 z))).1:=by simp [h10,hnz]
    by_cases hle:h6 z≤ 13/16
    · have h40:1/32≤ normSq z.1:=by have:normSq z.1+normSq z.2=1:=hz.out;linarith
      simp only [t,hle,↓reduceIte,hsh,one_smul,h25]
      rw [hr]
      have hqt:=h26 (i7 (normSq z.2)) (ax _) (arg (z.2*star z.1))
      have hfg:=hψ_f_eq z hz
      simp only [ba] at hqt;rw [← hfg] at hqt
      refine ⟨?_,u9 _ (by simpa [ba,cx,z2] using o0 hfl i) hqt.2⟩
      rw [s1 _ (j0 hfl) (j2 hfl) hqt.1,r9 ki h40]
    · push Not at hle
      have h39:1/32≤ normSq z.2:=by linarith
      have h34:(3/4:ℝ)≤ normSq z.2:=by linarith [hr,hle]
      have hρp:i7 (normSq z.2)=pi:=by
        simp only [i7,e3 (by norm_num:(1/4:ℝ)< 3/4) h34,mul_one]
      have hfg:f (e8 (h8 z))=g ![pi,0]:=by rw [hψ_f_eq z hz,hρp,h11]
      simp only [t,not_le.mpr hle,↓reduceIte,hsh,one_smul,h25]
      have hqt:=h20 pi h28 0
      simp only [ba] at hqt;rw [← hfg] at hqt
      refine ⟨?_,u9 _ (by simpa [ba,cx,z2] using o0 hfl i) hqt.2⟩
      rw [s1 _ (j0 hfl) (j2 hfl) hqt.1,r9 ki h39]
  · intro z hz α
    set eα:ℂ:=exp ((α:ℂ)*I)
    have hn:normSq eα=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
    have h75:(eα*z.1,eα*z.2)∈S3:=by
      simp only [S3,mem_ofPred_eq,normSq_mul,hn,one_mul];exact hz.out
    have hns:f8 (eα*z.1,eα*z.2)=f8 z:=by simp [f8,normSq_mul,hn]
    have hr:h6 (eα*z.1,eα*z.2)=h6 z:=by simp [h6,hns,normSq_mul,hn]
    have hsh:h15 (eα*z.1,eα*z.2)=h15 z:=by simp [h15,hns]
    have h89:h15 z=1:=e3 (by norm_num:(1/2:ℝ)< 3/4) (by rw [show f8 z=1 from hz.out];norm_num)
    have h90:(eα*z.2)*star (eα*z.1)=z.2*star z.1:=by
      have h1:eα*star eα=1:=by rw [star_def,mul_conj,hn,ofReal_one]
      rw [star_mul];linear_combination (z.2*star z.1)*h1
    have h76:f (e8 (h8 (eα*z.1,eα*z.2)))=f (e8 (h8 z)):=by
      rw [y9,m6]
      exact hf_diag _ (i2 (o1 hz)) _
        (fun j=>by fin_cases j <;> simp [norm_exp_ofReal_mul_I])
    have h57:h10 (eα*z.1,eα*z.2)=(f (e8 (h8 z))).1:=by
      simp only [h10,h16 _ h75,h76]
    have h91:h10 z=(f (e8 (h8 z))).1:=by simp only [h10,h16 z hz]
    have hfl:IsOctonionFlag (f (e8 (h8 z))):=hf_flag _ (i2 (o1 hz))
    by_cases hle:h6 z≤ 13/16
    · simp only [t,hr,hle,↓reduceIte,hsh,h89,one_smul,h57,h91,h90,eα,
        w3,w7 _ _ (j0 hfl) (j2 hfl)]
    · simp only [t,hr,hle,↓reduceIte,hsh,h89,one_smul,h57,h91,eα,
        w3,w7 _ _ (j0 hfl) (j2 hfl)]
lemma q6 {F:OctonionFlag} (hF:IsOctonionFlag F) {v₁ v₂:Octonion}
    (hv1_u:dot v₁ v₁=1) (hv1_in:(Matrix.of (F.2 1)).mulVec v₁=v₁)
    (hv2_u:dot v₂ v₂=1) (hv2_in:(Matrix.of (F.2 2)).mulVec v₂=v₂) :
    dot (octMul v₁ v₂) (octMul v₁ v₂)=1 ∧
    (Matrix.of (F.2 0)).mulVec (octMul v₁ v₂)=octMul v₁ v₂ ∧
    ∀ w₁ w₂:ℂ,octMul (f5 w₁ F.1 v₁) (f5 w₂ F.1 v₂) =
      f5 (star (w₁*w₂)) F.1 (octMul v₁ v₂):=by
  obtain ⟨A,hA_mul,hA_dot,hFu,hFP⟩:=hF
  have hde:∀ i j:Fin 8,dot (coordinateAxis i) (coordinateAxis j)=if i=j then 1 else 0:=fun i j=>by
    simp only [dot,coordinateAxis]
    rw [sum_eq_single i]
    · by_cases h:i=j <;> simp [h]
    · intro b _ hb;simp [hb]
    · intro h;exact absurd (mem_univ i) h
  have h6:∀ i j:Fin 8,dot (A (coordinateAxis i)) (A (coordinateAxis j))=if i=j then 1 else 0:=fun i j=>by
    rw [hA_dot,hde]
  have h0:∀ (i:Fin 3) (v:Octonion),(Matrix.of (F.2 i)).mulVec v=v →
      v=dot (A (coordinateAxis (![2,4,6] i))) v•A (coordinateAxis (![2,4,6] i)) +
          dot (A (coordinateAxis (![3,5,7] i))) v•A (coordinateAxis (![3,5,7] i)):=fun i v hv=>by
    ext r
    have hr:=congr_fun hv r
    simp only [mulVec,dotProduct,of_apply,hFP i] at hr
    rw [← hr];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dot,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun c _=>by ring
  set a4:ℝ:=dot (A (coordinateAxis 4)) v₁
  set a5:ℝ:=dot (A (coordinateAxis 5)) v₁
  set b6:ℝ:=dot (A (coordinateAxis 6)) v₂
  set b7:ℝ:=dot (A (coordinateAxis 7)) v₂
  have h2:v₁=A (a4•coordinateAxis 4+a5•coordinateAxis 5):=by
    rw [map_add,map_smul,map_smul];exact h0 1 v₁ hv1_in
  have h3:v₂=A (b6•coordinateAxis 6+b7•coordinateAxis 7):=by
    rw [map_add,map_smul,map_smul];exact h0 2 v₂ hv2_in
  have h10:a4^2+a5^2=1:=by
    have h:=hv1_u;rw [h2,hA_dot] at h
    simp only [e9,c6,d8,b9,hde,reduceEq,↓reduceIte] at h
    nlinarith
  have h11:b6^2+b7^2=1:=by
    have h:=hv2_u;rw [h3,hA_dot] at h
    simp only [e9,c6,d8,b9,hde,reduceEq,↓reduceIte] at h
    nlinarith
  let x1:Octonion:=a4•coordinateAxis 4+a5•coordinateAxis 5
  let x2:Octonion:=b6•coordinateAxis 6+b7•coordinateAxis 7
  have h5:octMul x1 x2=(a4*b6+a5*b7)•coordinateAxis 2+(a4*b7 - a5*b6)•coordinateAxis 3:=by
    ext k;rw [i1];fin_cases k <;> simp [x1,x2,coordinateAxis] <;> ring
  have h1:octMul v₁ v₂=A ((a4*b6+a5*b7)•coordinateAxis 2+(a4*b7 - a5*b6)•coordinateAxis 3):=by
    rw [h2,h3,← hA_mul,h5]
  refine ⟨?_,?_,?_⟩
  · rw [h1,hA_dot]
    simp only [e9,c6,d8,b9,hde,reduceEq,↓reduceIte]
    nlinarith [h10,h11]
  · rw [h1,map_add,map_smul,map_smul]
    ext r
    have h12:∀ u:Octonion,(Matrix.of (F.2 0)).mulVec u r =
        A (coordinateAxis 2) r*dot (A (coordinateAxis 2)) u +
        A (coordinateAxis 3) r*dot (A (coordinateAxis 3)) u:=fun u=>by
      simp only [mulVec,dotProduct,of_apply,hFP 0,cons_val_zero,
        dot,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun c _=>by ring
    rw [h12]
    simp only [c6,b9,h6,reduceEq,↓reduceIte,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · intro w₁ w₂
    have h4:∀ (w:ℂ) (x:Octonion),f5 w F.1 (A x)=A (f5 w (coordinateAxis 1) x):=fun w x=>by
      simp only [f5,hFu,← hA_mul,map_add,map_smul]
    rw [h2,h3,h4,h4,← hA_mul,← hA_mul,h4]
    congr 1
    ext k
    simp only [f5,i1]
    fin_cases k <;> simp [coordinateAxis] <;> ring
lemma r8 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ (k:ℤ) (t:Fin 3→ C₂ → Octonion),
      (∀ i,Smooth (t i)) ∧
      (∀ i,∀ z∈S3,dot (t i z) (t i z)=1∧(Matrix.of ((f (e8 (h8 z))).2 i)).mulVec (t i z)=t i z) ∧
      (∀ i,∀ z∈S3,∀ α:ℝ,
        t i (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          f5 (exp (((((match i with | 0=>-(2*k) | 1=>k | 2=>k:ℤ):ℝ)*α:ℝ):ℂ)*I))
            (f (e8 (h8 z))).1 (t i z)):=by
  obtain ⟨k,t1,ht1_sm,ht1_p,ht1_S1⟩:=p7 hf hf_flag hf_diag 1
  let h0:C₂→ C₂:=fun z=>(-star z.2,star z.1)
  have h11:Smooth h0 :=
    (cCJ.comp smSnd).neg.prodMk (cCJ.comp smFst)
  have h2:∀ z∈S3,h0 z∈S3:=fun z hz=>by
    simp only [S3,mem_ofPred_eq,h0,normSq_neg,star_def,normSq_conj,add_comm]
    exact hz.out
  have h3:∀ z∈S3,h8 (h0 z)=h0 (h8 z):=fun z hz=>by
    set r:ℝ:=normSq z.2
    have h1r:normSq z.1=1 - r:=by linarith [hz.out]
    have hρ:i7 (1 - r)=pi - i7 r:=by
      simp only [i7,e7]
      rw [show (1 - r - 1/4)/(3/4 - 1/4)=1 - (r - 1/4)/(3/4 - 1/4) by ring,
          u8];ring
    have h15:cos (i7 (1 - r)/2)=sin (i7 r/2):=by
      rw [hρ,sub_div,cos_pi_div_two_sub]
    have h16:sin (i7 (1 - r)/2)=cos (i7 r/2):=by
      rw [hρ,sub_div,sin_pi_div_two_sub]
    simp only [h8,h0,star_def,normSq_conj,h1r,sub_sub_cancel,h15,h16,
      map_mul,conj_ofReal]
    apply Prod.ext <;> ring
  let σ12:Equiv.Perm (Fin 3):=Equiv.swap 1 2
  have hσ_sign:Equiv.Perm.sign σ12=-1:=by simp [σ12]
  have h4:m0 σ12 0=0∧m0 σ12 1=2∧m0 σ12 2=1∧m0 σ12 3=3:=by decide
  have hσ_1:σ12.symm 1=2:=by decide
  have h5:∀ z∈S3,f (e8 (h8 (h0 z)))=permuteTarget (f (e8 (h8 z))) σ12:=fun z hz=>by
    have h17:(Matrix.of fun r c=>e8 (h8 z) r (m0 σ12 c))*diagonal ![1,1,-1,1] =
        e8 (h0 (h8 z)):=by
      ext r c
      simp only [mul_apply,diagonal_apply]
      fin_cases r <;> fin_cases c <;> simp [e8,h0,h4]
    have hpu:e6 (Matrix.of fun r c=>e8 (h8 z) r (m0 σ12 c)):=fun i j=>by
      have hu:=i2 (o1 hz) (m0 σ12 i) (m0 σ12 j)
      have h18:m0 σ12 i=m0 σ12 j↔i=j:=by fin_cases i <;> fin_cases j <;> simp [h4]
      simpa [h18] using hu
    rw [h3 z hz,← h17,hf_diag _ hpu _ (fun j=>by fin_cases j <;> simp)]
    exact hf_perm _ (i2 (o1 hz)) σ12
  let t2:C₂ → Octonion:=fun z=>t1 (h0 z)
  let t0:C₂ → Octonion:=fun z=>octMul (t1 z) (t2 z)
  have h13:Smooth t2:=ht1_sm.comp h11
  have h19:Smooth t0:=h7 ht1_sm h13
  have h6:∀ z∈S3,dot (t2 z) (t2 z)=1∧(Matrix.of ((f (e8 (h8 z))).2 2)).mulVec (t2 z)=t2 z:=fun z hz=>by
    have h:=ht1_p (h0 z) (h2 z hz)
    rw [h5 z hz] at h
    simpa [t2,permuteTarget,hσ_1] using h
  have h12:∀ z∈S3,∀ α:ℝ,
      t2 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        f5 (exp ((((k:ℝ)*α:ℝ):ℂ)*I)) (f (e8 (h8 z))).1 (t2 z):=fun z hz α=>by
    have h10:star (exp ((α:ℂ)*I))=exp (((-α:ℝ):ℂ)*I):=by
      rw [star_def,← exp_conj];congr 1;simp [conj_I]
    have hsw:h0 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        (exp (((-α:ℝ):ℂ)*I)*(h0 z).1,exp (((-α:ℝ):ℂ)*I)*(h0 z).2):=by
      simp only [h0,star_mul',h10];apply Prod.ext <;> ring
    have h1:=ht1_S1 (h0 z) (h2 z hz) (-α)
    rw [h5 z hz] at h1
    simp only [permuteTarget,hσ_sign,(by decide:(-1:ℤˣ)≠1),↓reduceIte] at h1
    change t1 (h0 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2))=_
    rw [hsw,h1]
    simp only [t2,f5]
    have hre:(exp ((((k:ℝ)*(-α):ℝ):ℂ)*I)).re=(exp ((((k:ℝ)*α:ℝ):ℂ)*I)).re:=by
      rw [exp_ofReal_mul_I_re,exp_ofReal_mul_I_re,mul_neg,cos_neg]
    have him:(exp ((((k:ℝ)*(-α):ℝ):ℂ)*I)).im=-(exp ((((k:ℝ)*α:ℝ):ℂ)*I)).im:=by
      rw [exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,mul_neg,sin_neg]
    have h20:octMul (-(f (e8 (h8 z))).1) (t1 (h0 z))=-octMul (f (e8 (h8 z))).1 (t1 (h0 z)):=by
      rw [← neg_one_smul ℝ (f (e8 (h8 z))).1,ar];simp
    rw [hre,him,h20,neg_smul,smul_neg,neg_neg]
  have h21:∀ z∈S3,dot (t0 z) (t0 z)=1∧(Matrix.of ((f (e8 (h8 z))).2 0)).mulVec (t0 z)=t0 z:=fun z hz=>by
    have h:=q6 (hf_flag _ (i2 (o1 hz)))
      (ht1_p z hz).1 (ht1_p z hz).2 (h6 z hz).1 (h6 z hz).2
    exact ⟨h.1,h.2.1⟩
  have h14:∀ z∈S3,∀ α:ℝ,
      t0 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        f5 (exp (((((-(2*k):ℤ):ℝ)*α:ℝ):ℂ)*I)) (f (e8 (h8 z))).1 (t0 z):=fun z hz α=>by
    have h:=(q6 (hf_flag _ (i2 (o1 hz)))
      (ht1_p z hz).1 (ht1_p z hz).2 (h6 z hz).1 (h6 z hz).2).2.2
      (exp ((((k:ℝ)*α:ℝ):ℂ)*I))
      (exp ((((k:ℝ)*α:ℝ):ℂ)*I))
    simp only [t0,ht1_S1 z hz α,h12 z hz α,h]
    congr 1
    rw [← exp_add,star_def,← exp_conj]
    congr 1;simp [conj_I];ring
  refine ⟨k,![t0,t1,t2],fun i=>by fin_cases i <;> assumption,fun i=>by fin_cases i <;> assumption,fun i z hz α=>?_⟩
  fin_cases i
  · exact h14 z hz α
  · exact ht1_S1 z hz α
  · exact h12 z hz α
noncomputable def a7 (x y:C₃):ℂ:=∑ j:Fin 3,star (x j)*y j
lemma d5 (x y z:C₃):a7 x (y+z)=a7 x y+a7 x z:=by
  simp only [a7,Pi.add_apply,mul_add,sum_add_distrib]
lemma b5 (lam:ℂ) (x y:C₃):a7 x (lam•y)=lam*a7 x y:=by
  simp only [a7,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j _=>by ring
lemma d3 (x y:C₃):star (a7 x y)=a7 y x:=by
  simp only [a7,star_sum,star_mul',star_star]
  exact sum_congr rfl fun j _=>mul_comm _ _
lemma c5 (x:C₃) :
    a7 x x=((∑ j:Fin 3,normSq (x j):ℝ):ℂ):=by
  simp only [a7,ofReal_sum]
  refine sum_congr rfl fun j _=>?_
  rw [mul_comm,star_def,mul_conj]
noncomputable def c4 (x:Fin 3→ ℝ):C₂ :=
  ((cos (x 0):ℂ)*exp ((x 1:ℂ)*I),
   (sin (x 0):ℂ)*exp ((x 2:ℂ)*I))
lemma g6:Smooth c4 :=
  ((cOR.comp (contDiff_cos.comp (contDiff_apply ℝ ℝ (0:Fin 3)))).mul
    (contDiff_exp.comp ((cOR.comp (contDiff_apply ℝ ℝ (1:Fin 3))).mul smConst))).prodMk
  ((cOR.comp (contDiff_sin.comp (contDiff_apply ℝ ℝ (0:Fin 3)))).mul
    (contDiff_exp.comp ((cOR.comp (contDiff_apply ℝ ℝ (2:Fin 3))).mul smConst)))
lemma i0 (x:Fin 3→ ℝ):c4 x∈S3:=by
  have he:∀ t:ℝ,normSq (exp ((t:ℂ)*I))=1:=fun t=>by
    rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  simp only [S3,mem_ofPred_eq,c4,normSq_mul,normSq_ofReal,he,mul_one,← sq,
    cos_sq_add_sin_sq]
lemma p2 {z:C₂} (hz:z∈S3):∃ x:Fin 3→ ℝ,c4 x=z:=by
  have h1:‖z.1‖^2+‖z.2‖^2=1:=by rw [sq_norm,sq_norm];exact hz.out
  have h0:‖z.1‖≤ 1:=by nlinarith [norm_nonneg z.1,norm_nonneg z.2]
  let r:ℝ:=arccos ‖z.1‖
  have h2:cos r=‖z.1‖:=Real.cos_arccos (by linarith [norm_nonneg z.1]) h0
  have h3:sin r=‖z.2‖:=by
    rw [Real.sin_arccos]
    have h4:1 - ‖z.1‖^2=‖z.2‖^2:=by linarith
    rw [h4,Real.sqrt_sq (norm_nonneg z.2)]
  refine ⟨![r,arg z.1,arg z.2],?_⟩
  simp only [c4,cons_val_zero,cons_val_one,cons_val,h2,h3,
    norm_mul_exp_arg_mul_I]
lemma n1 {b0:C₃} (hb0:a7 b0 b0=1) :
    ∃ c1 c2:C₃,
      a7 b0 c1=0∧a7 b0 c2=0 ∧
      a7 c1 c1=1∧a7 c2 c2=1∧a7 c1 c2=0:=by
  classical
  have h6:∀ (S:Finset C₃ ),S.card≤ 2 →
      (∀ x∈S,a7 x x=1)→ (∀ x∈S,∀ y∈S,x≠y→ a7 x y=0) →
      ∃ w:C₃,a7 w w=1∧∀ x∈S,a7 x w=0:=by
    intro S hcard hnorm horth
    have hlt:Module.finrank ℂ (Submodule.span ℂ (S:Set C₃ ))< Module.finrank ℂ C₃ :=by
      have h1:Module.finrank ℂ (Submodule.span ℂ (S:Set C₃ ))≤ S.card:=by
        simpa using finrank_span_le_card (S:Set C₃ )
      have h2:Module.finrank ℂ C₃ =3:=by simp
      omega
    have h4:Submodule.span ℂ (S:Set C₃ )≠⊤:=by
      intro htop;rw [htop,finrank_top] at hlt;exact lt_irrefl _ hlt
    obtain ⟨v,hv⟩:∃ v:C₃,v ∉ Submodule.span ℂ (S:Set C₃ ):=by
      by_contra hall;push Not at hall;apply h4;exact eq_top_iff.mpr fun v _=>hall v
    let u:C₃:=v - ∑ x∈S,(a7 x v)•x
    have h5:∀ y∈S,a7 y u=0:=fun y hy=>by
      have h14:∀ (T:Finset C₃ ),
          a7 y (∑ x∈T,(a7 x v)•x)=∑ x∈T,a7 x v*a7 y x:=by
        intro T;induction T using Finset.cons_induction with
        | empty=>simp [a7]
        | cons a T ha ih=>rw [Finset.sum_cons,Finset.sum_cons,d5,b5,ih]
      have h10:a7 y (∑ x∈S,(a7 x v)•x)=a7 y v:=by
        rw [h14 S,sum_eq_single y]
        · rw [hnorm y hy,mul_one]
        · intro x hx hxy;rw [horth y hy x hx hxy.symm,mul_zero]
        · intro hy';exact absurd hy hy'
      have h15:a7 y u=a7 y v - a7 y (∑ x∈S,(a7 x v)•x):=by
        simp only [u,sub_eq_add_neg,d5,← neg_one_smul ℂ (∑ x∈S,_),b5];ring
      rw [h15,h10,sub_self]
    have h13:u≠0:=by
      intro hu0;apply hv
      rw [show v=∑ x∈S,(a7 x v)•x from sub_eq_zero.mp hu0]
      exact Submodule.sum_mem _ fun x hx=>Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have h3:0< ∑ j:Fin 3,normSq (u j):=by
      obtain ⟨j,hj⟩:∃ j:Fin 3,u j≠0:=by
        by_contra hall;push Not at hall;exact h13 (funext hall)
      exact lt_of_lt_of_le (normSq_pos.mpr hj)
        (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
    let r:ℝ:=sqrt (∑ j:Fin 3,normSq (u j))
    have h11:0< r:=sqrt_pos.mpr h3
    refine ⟨((r⁻¹:ℝ):ℂ)•u,?_,fun x hx=>by rw [b5,h5 x hx,mul_zero]⟩
    rw [c5]
    have h10:∑ j:Fin 3,normSq (((r⁻¹:ℝ):ℂ)*u j)=1:=by
      simp only [normSq_mul,normSq_ofReal,← mul_sum]
      have hsq:r^2=∑ j:Fin 3,normSq (u j):=sq_sqrt h3.le
      have:r⁻¹*r⁻¹*(∑ j:Fin 3,normSq (u j))=(r^2)⁻¹*r^2:=by rw [← hsq];ring
      rw [this,inv_mul_cancel₀ (pow_ne_zero 2 h11.ne')]
    simp only [Pi.smul_apply,smul_eq_mul,h10,ofReal_one]
  obtain ⟨c1,hc1_n,hc1_o⟩:=h6 {b0} (by simp) (by simp [hb0]) (by simp)
  have h0:a7 b0 c1=0:=hc1_o b0 (by simp)
  have h12:a7 c1 b0=0:=by rw [← d3,h0,star_zero]
  obtain ⟨c2,hc2_n,hc2_o⟩:=h6 {b0,c1} (le_trans (card_insert_le _ _) (by simp))
    (fun x hx=>by simp only [Finset.mem_insert,mem_singleton] at hx;rcases hx with rfl | rfl <;> assumption)
    (fun x hx y hy hxy=>by
      simp only [Finset.mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact h0
      · exact h12
      · exact absurd rfl hxy)
  exact ⟨c1,c2,h0,hc2_o b0 (by simp),hc1_n,hc2_n,hc2_o c1 (by simp)⟩
abbrev i8:=Matrix (Fin 3) (Fin 3) ℂ
def c9 (A:i8):Prop:=Aᴴ*A=1
noncomputable def ao:i8 ≃L[ℝ] (Fin 3→ C₃) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun:=fun M r c=>M r c
      invFun:=fun f=>Matrix.of f
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
lemma a9 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ i8} :
    Smooth f↔∀ r c:Fin 3,Smooth (fun x=>f x r c):=by
  constructor
  · intro h r c
    exact (ContinuousLinearMap.proj (R:=ℝ) c).contDiff.comp
      ((ContinuousLinearMap.proj (R:=ℝ) r).contDiff.comp (ao.contDiff.comp h))
  · intro h
    have h1:Smooth (fun x=>ao (f x)) :=
      contDiff_pi.mpr (fun r=>contDiff_pi.mpr (fun c=>h r c))
    have heq:f=ao.symm∘(fun x=>ao (f x)):=by ext x r c;rfl
    rw [heq];exact ao.symm.contDiff.comp h1
lemma d9 {A B:i8} (hA:c9 A) (hB:c9 B):c9 (A*B):=by
  simp only [c9,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A B,hA,Matrix.one_mul,hB]
lemma j5 {A:i8} (hA:c9 A):A*Aᴴ=1 :=
  mul_eq_one_comm.mp hA
lemma g7 {A:i8} (hA:c9 A):c9 Aᴴ:=by
  simp only [c9,Matrix.conjTranspose_conjTranspose];exact j5 hA
lemma b8 {A:i8} :
    c9 A↔∀ i j:Fin 3,a7 (fun r=>A r i) (fun r=>A r j)=if i=j then 1 else 0:=by
  constructor
  · intro h i j
    have hij:=congr_fun (congr_fun h i) j
    simpa [a7,mul_apply,conjTranspose_apply,one_apply] using hij
  · intro h;ext i j
    simpa [a7,mul_apply,conjTranspose_apply,one_apply] using h i j
noncomputable def o6:i8 :=
  Matrix.of fun r c=>((sqrt 3:ℂ)⁻¹)*ω3^(r.val*c.val)
lemma k5:c9 o6:=by
  ext i j
  have hs3:(sqrt 3:ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr (by norm_num:(0:ℝ)< 3)).ne'
  have h1:(sqrt 3:ℂ)^2=3:=by exact_mod_cast sq_sqrt (by norm_num:(0:ℝ)≤ 3)
  have h3:(sqrt 3:ℂ)⁻¹*(sqrt 3:ℂ)⁻¹=(3:ℂ)⁻¹:=by field_simp [hs3];exact h1.symm
  have h0:star ((sqrt 3:ℂ)⁻¹)=(sqrt 3:ℂ)⁻¹:=by simp
  have hstar_ω:star ω3=ω3^2:=ω3_sq_eq_star.symm
  have hω3:ω3^3=1:=ω3_cube
  have hω4:ω3^4=ω3:=by rw [show (4:ℕ)=3+1 by rfl,pow_add,hω3,one_mul,pow_one]
  have h2:1+ω3+ω3^2=0:=ω3_sum
  simp only [mul_apply,conjTranspose_apply,o6,of_apply,sum_univ_three,
    one_apply,star_mul',star_pow,h0,hstar_ω]
  fin_cases i <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
    val_zero,val_one,val_two,reduceEq,↓reduceIte,
    Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,pow_zero,pow_one]
  all_goals
    try ring_nf
    try simp only [inv_pow,h1,hω3,hω4,
      show ω3^5=ω3^2 by rw [show (5:ℕ)=3+2 by rfl,pow_add,hω3,one_mul],
      show ω3^6=1 by rw [show (6:ℕ)=3+3 by rfl,pow_add,hω3,mul_one],
      show ω3^8=ω3^2 by rw [show (8:ℕ)=3+3+2 by rfl,pow_add,pow_add,hω3,one_mul,one_mul],
      show ω3^10=ω3 by rw [show (10:ℕ)=3*3+1 by rfl,pow_add,pow_mul,hω3,one_pow,one_mul,pow_one],
      show ω3^12=1 by rw [show (12:ℕ)=3*4 by rfl,pow_mul,hω3,one_pow]]
    first | (norm_num;done) | linear_combination (1/3:ℂ)*h2
lemma n7 {U:i8} (hU:c9 U) (x y:C₃) :
    a7 (U.mulVec x) (U.mulVec y)=a7 x y:=by
  have hU':∀ k l:Fin 3,∑ j:Fin 3,star (U j k)*U j l=if k=l then 1 else 0:=fun k l=>by
    simpa [mul_apply,conjTranspose_apply,one_apply] using congr_fun (congr_fun hU k) l
  simp only [a7,mulVec,dotProduct,star_sum,star_mul']
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _=>?_
  trans (∑ l:Fin 3,(∑ j:Fin 3,star (U j k)*U j l)*(star (x k)*y l))
  · rw [sum_comm];refine sum_congr rfl fun l _=>?_
    simp only [sum_mul];exact sum_congr rfl fun j _=>by ring
  · simp only [star_def] at hU' ⊢;simp [hU']
lemma g0 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W:E→ C₃ }
    (hW:Smooth W):Smooth (fun p=>∑ j:Fin 3,normSq (W p j)):=by
  refine ContDiff.sum fun j _=>?_
  have hj:=(contDiff_pi.mp hW) j
  have heq:(fun p=>normSq (W p j))=fun p=>(W p j).re*(W p j).re+(W p j).im*(W p j).im:=by
    ext p;simp [normSq_apply]
  rw [heq]
  exact ((cRE.comp hj).mul (cRE.comp hj)).add
    ((cIM.comp hj).mul (cIM.comp hj))
lemma g4 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V:E→ C₃ }
    (hU:Smooth U) (hV:Smooth V):Smooth (fun p=>a7 (U p) (V p)):=by
  simp only [a7]
  exact ContDiff.sum fun j _=>(cCJ.comp ((contDiff_pi.mp hU) j)).mul ((contDiff_pi.mp hV) j)
lemma ai {w0 w1:ℝ→ C₂ → C₃ }
    (hw0_sm:Smooth (uncurry w0)) (hw1_sm:Smooth (uncurry w1))
    (hw_indep:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ (α β:ℂ),α•w0 h z+β•w1 h z=0→ α=0∧β=0) :
    ∃ v0 v1:ℝ→ C₂ → C₃ ,
      Smooth (uncurry v0)∧Smooth (uncurry v1) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (v0 h z) (v0 h z)=1∧a7 (v1 h z) (v1 h z)=1∧a7 (v0 h z) (v1 h z)=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
        v0 h z=(((sqrt (∑ j:Fin 3,normSq (w0 h z j)))⁻¹:ℝ):ℂ)•w0 h z ∧
        let w1p:=w1 h z - (a7 (v0 h z) (w1 h z))•v0 h z
        v1 h z=(((sqrt (∑ j:Fin 3,normSq (w1p j)))⁻¹:ℝ):ℂ)•w1p):=by
  let h15:Set (ℝ × C₂ ):=Icc (0:ℝ) 1 ×ˢ S3
  have h11:IsCompact h15:=isCompact_Icc.prod j4
  have h4:h15.Nonempty:=⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩
  obtain ⟨pMin0,hpMin0_mem,hpMin0⟩:=h11.exists_isMinOn h4 (g0 hw0_sm).continuous.continuousOn
  set c0:ℝ:=∑ j:Fin 3,normSq (w0 pMin0.1 pMin0.2 j)
  have h2:0< c0:=by
    have hne:w0 pMin0.1 pMin0.2≠0:=fun h0 =>
      one_ne_zero (hw_indep pMin0.1 hpMin0_mem.1 pMin0.2 hpMin0_mem.2 1 0 (by simp [h0])).1
    obtain ⟨j,hj⟩:∃ j:Fin 3,w0 pMin0.1 pMin0.2 j≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    exact lt_of_lt_of_le (normSq_pos.mpr hj) (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
  let v0:ℝ→ C₂ → C₃ :=fun h z =>
    (((sqrt (d7 c0 (∑ j:Fin 3,normSq (w0 h z j))))⁻¹:ℝ):ℂ)•w0 h z
  have h10:Smooth (uncurry v0) :=
    (cOR.comp (((d6 c0).comp (g0 hw0_sm)).sqrt
      (fun p=>(c8 h2 _).ne') |>.inv
      (fun p=>(sqrt_pos.mpr (c8 h2 _)).ne'))).smul hw0_sm
  have h12:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
      v0 h z=(((sqrt (∑ j:Fin 3,normSq (w0 h z j)))⁻¹:ℝ):ℂ)•w0 h z:=fun h hh z hz=>by
    have hge:c0≤ ∑ j:Fin 3,normSq (w0 h z j):=isMinOn_iff.mp hpMin0 (h,z) ⟨hh,hz⟩
    simp only [v0,b4 h2 hge]
  have h6:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,a7 (v0 h z) (v0 h z)=1:=fun h hh z hz=>by
    have h13:0< ∑ j:Fin 3,normSq (w0 h z j):=lt_of_lt_of_le h2 (isMinOn_iff.mp hpMin0 (h,z) ⟨hh,hz⟩)
    rw [h12 h hh z hz,c5]
    simp only [Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,← mul_sum]
    have hsq:sqrt (∑ j:Fin 3,normSq (w0 h z j))^2=∑ j:Fin 3,normSq (w0 h z j):=sq_sqrt h13.le
    have hne:sqrt (∑ j:Fin 3,normSq (w0 h z j))≠0:=sqrt_ne_zero'.mpr h13
    have h1:(sqrt (∑ j:Fin 3,normSq (w0 h z j)))⁻¹ *
        (sqrt (∑ j:Fin 3,normSq (w0 h z j)))⁻¹*(∑ j:Fin 3,normSq (w0 h z j))=1:=by
      field_simp [hne];linarith
    rw [h1,ofReal_one]
  let w1p:ℝ→ C₂ → C₃ :=fun h z=>w1 h z - (a7 (v0 h z) (w1 h z))•v0 h z
  have h5:Smooth (uncurry w1p):=hw1_sm.sub ((g4 h10 hw1_sm).smul h10)
  obtain ⟨pMin1,hpMin1_mem,hpMin1⟩:=h11.exists_isMinOn h4 (g0 h5).continuous.continuousOn
  set c1:ℝ:=∑ j:Fin 3,normSq (w1p pMin1.1 pMin1.2 j)
  have h3:0< c1:=by
    have hne:w1p pMin1.1 pMin1.2≠0:=fun h0=>by
      let sc:ℂ:=((sqrt (d7 c0 (∑ j:Fin 3,normSq (w0 pMin1.1 pMin1.2 j))))⁻¹:ℝ)
      have h17:(-(a7 (v0 pMin1.1 pMin1.2) (w1 pMin1.1 pMin1.2)*sc))•w0 pMin1.1 pMin1.2 +
          (1:ℂ)•w1 pMin1.1 pMin1.2=0:=by
        have hv:v0 pMin1.1 pMin1.2=sc•w0 pMin1.1 pMin1.2:=rfl
        have:w1p pMin1.1 pMin1.2=(-(a7 (v0 pMin1.1 pMin1.2) (w1 pMin1.1 pMin1.2)*sc))•w0 pMin1.1 pMin1.2 +
            (1:ℂ)•w1 pMin1.1 pMin1.2:=by simp only [w1p,hv,smul_smul,one_smul];ext j;simp;ring
        rw [← this,h0]
      exact one_ne_zero (hw_indep pMin1.1 hpMin1_mem.1 pMin1.2 hpMin1_mem.2 _ 1 h17).2
    obtain ⟨j,hj⟩:∃ j:Fin 3,w1p pMin1.1 pMin1.2 j≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    exact lt_of_lt_of_le (normSq_pos.mpr hj) (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
  let v1:ℝ→ C₂ → C₃ :=fun h z =>
    (((sqrt (d7 c1 (∑ j:Fin 3,normSq (w1p h z j))))⁻¹:ℝ):ℂ)•w1p h z
  have h16:Smooth (uncurry v1) :=
    (cOR.comp (((d6 c1).comp (g0 h5)).sqrt
      (fun p=>(c8 h3 _).ne') |>.inv
      (fun p=>(sqrt_pos.mpr (c8 h3 _)).ne'))).smul h5
  have h14:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
      v1 h z=(((sqrt (∑ j:Fin 3,normSq (w1p h z j)))⁻¹:ℝ):ℂ)•w1p h z:=fun h hh z hz=>by
    have hge:c1≤ ∑ j:Fin 3,normSq (w1p h z j):=isMinOn_iff.mp hpMin1 (h,z) ⟨hh,hz⟩
    simp only [v1,b4 h3 hge]
  refine ⟨v0,v1,h10,h16,fun h hh z hz=>⟨h6 h hh z hz,?_,?_⟩,fun h hh z hz=>⟨h12 h hh z hz,h14 h hh z hz⟩⟩
  · have h13:0< ∑ j:Fin 3,normSq (w1p h z j):=lt_of_lt_of_le h3 (isMinOn_iff.mp hpMin1 (h,z) ⟨hh,hz⟩)
    rw [h14 h hh z hz,c5]
    simp only [Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,← mul_sum]
    have hsq:sqrt (∑ j:Fin 3,normSq (w1p h z j))^2=∑ j:Fin 3,normSq (w1p h z j):=sq_sqrt h13.le
    have hne:sqrt (∑ j:Fin 3,normSq (w1p h z j))≠0:=sqrt_ne_zero'.mpr h13
    have h1:(sqrt (∑ j:Fin 3,normSq (w1p h z j)))⁻¹ *
        (sqrt (∑ j:Fin 3,normSq (w1p h z j)))⁻¹*(∑ j:Fin 3,normSq (w1p h z j))=1:=by
      field_simp [hne];linarith
    rw [h1,ofReal_one]
  · simp only [v1,b5,w1p,sub_eq_add_neg,← neg_smul,d5,b5,
      h6 h hh z hz];ring
noncomputable def w4 (b0 v0 v1:C₃):C₃ :=
  v1 - (a7 b0 v1*(1+a7 b0 v0)⁻¹)•(v0+b0)
noncomputable def m2 (b0 c1 c2 v0 v1:C₃):C₂ :=
  (a7 c1 (w4 b0 v0 v1),a7 c2 (w4 b0 v0 v1))
lemma av {b0 c1 c2 v0 v1:C₃}
    (hb0:a7 b0 b0=1) (hb0_c1:a7 b0 c1=0) (hb0_c2:a7 b0 c2=0)
    (hc1:a7 c1 c1=1) (hc2:a7 c2 c2=1) (hc12:a7 c1 c2=0)
    (hv0:a7 v0 v0=1) (hv1:a7 v1 v1=1) (hv01:a7 v0 v1=0)
    (hav:1+a7 b0 v0≠0) :
    m2 b0 c1 c2 v0 v1∈S3:=by
  set lam:ℂ:=a7 b0 v0
  set μ:ℂ:=a7 b0 v1
  have h13:a7 b0 (w4 b0 v0 v1)=0:=by
    simp only [w4,sub_eq_add_neg,← neg_smul,d5,b5,hb0]
    change μ+-(μ*(1+lam)⁻¹)*(lam+1)=0;field_simp [hav];ring
  have h2:a7 (w4 b0 v0 v1) (w4 b0 v0 v1)=1:=by
    have h17:a7 v1 v0=0:=by rw [← d3,hv01,star_zero]
    set c:ℂ:=μ*(1+lam)⁻¹
    have h3:a7 (v0+b0) (v0+b0)=2+lam+star lam:=by
      have h18:∀ x y w,a7 (x+y) w=a7 x w+a7 y w:=fun x y w=>by
        simp only [a7,Pi.add_apply,star_add,add_mul,sum_add_distrib]
      rw [h18,d5,d5,hv0,hb0,← d3 b0 v0]
      change 1+star lam+(lam+1)=2+lam+star lam;ring
    have h1:a7 v1 (v0+b0)=star μ:=by rw [d5,h17,zero_add,← d3]
    have h6:a7 (v0+b0) v1=μ:=by rw [← d3,h1,star_star]
    have h14:w4 b0 v0 v1=v1+(-c)•(v0+b0):=by simp only [w4,c,μ,lam,sub_eq_add_neg,neg_smul]
    have h15:∀ (a:ℂ) x y w,a7 (x+a•y) w=a7 x w+star a*a7 y w:=fun a x y w=>by
      simp only [a7,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',add_mul,sum_add_distrib,mul_sum]
      congr 1;exact sum_congr rfl fun j _=>by ring
    rw [h14,h15,d5,d5,b5,b5,hv1,h1,h6,h3]
    have h0:1+star lam≠0:=by
      have:star (1+lam)=1+star lam:=by simp
      rw [← this];exact star_ne_zero.mpr hav
    have h4:star c=star μ*(1+star lam)⁻¹:=by simp only [c,star_mul',star_inv₀,star_add,star_one]
    simp only [star_neg,h4,c];field_simp [hav,h0];ring
  let U:i8:=Matrix.of fun r k=>match r with | 0=>star (b0 k) | 1=>star (c1 k) | 2=>star (c2 k)
  have h19:U*Uᴴ=1:=by
    ext r s;simp only [mul_apply,conjTranspose_apply,U,of_apply,one_apply]
    have h20:∀ x y:C₃,∑ k:Fin 3,star (x k)*star (star (y k))=a7 x y:=fun x y=>by simp only [a7,star_star]
    have h10:a7 c1 b0=0:=by rw [← d3,hb0_c1,star_zero]
    have h11:a7 c2 b0=0:=by rw [← d3,hb0_c2,star_zero]
    have h12:a7 c2 c1=0:=by rw [← d3,hc12,star_zero]
    fin_cases r <;> fin_cases s <;> simp only [h20,↓reduceIte]
    · exact hb0
    · exact hb0_c1
    · exact hb0_c2
    · exact h10
    · exact hc1
    · exact hc12
    · exact h11
    · exact h12
    · exact hc2
  have h21:Uᴴ*U=1:=mul_eq_one_comm.mp h19
  set w:C₃:=w4 b0 v0 v1
  let y:C₃:=U.mulVec w
  have hy0:y 0=0:=by simpa [y,mulVec,dotProduct,U,a7] using h13
  have hy1:y 1=a7 c1 w:=by simp [y,mulVec,dotProduct,U,a7]
  have hy2:y 2=a7 c2 w:=by simp [y,mulVec,dotProduct,U,a7]
  have h16:a7 y y=a7 w w:=n7 h21 w w
  rw [h2,c5] at h16
  have h5:∑ j:Fin 3,normSq (y j)=1:=by exact_mod_cast h16
  simp only [S3,mem_ofPred_eq,m2]
  simp only [sum_univ_three,hy0,hy1,hy2,normSq_zero,zero_add] at h5
  exact h5
lemma f7 {b0 c1 c2:C₃}
    (hb0:a7 b0 b0=1) (hb0_c1:a7 b0 c1=0) (hb0_c2:a7 b0 c2=0)
    (hc1:a7 c1 c1=1) (hc2:a7 c2 c2=1) (hc12:a7 c1 c2=0)
    {v0 v1:ℝ→ C₂ → C₃ }
    (hv0_sm:Smooth (uncurry v0)) (hv1_sm:Smooth (uncurry v1))
    (hv_on:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
      a7 (v0 h z) (v0 h z)=1∧a7 (v1 h z) (v1 h z)=1∧a7 (v0 h z) (v1 h z)=0)
    (hav:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,1+a7 b0 (v0 h z)≠0) :
    ∃ Φ:ℝ→ C₂ → C₂ ,
      Smooth (uncurry Φ) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,Φ h z=m2 b0 c1 c2 (v0 h z) (v1 h z)) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,Φ h z∈S3):=by
  let h12:Set (ℝ × C₂ ):=Icc (0:ℝ) 1 ×ˢ S3
  have h13:IsCompact h12:=isCompact_Icc.prod j4
  have h4:h12.Nonempty:=⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩
  have h0:Smooth (fun p:ℝ × C₂ =>1+a7 b0 (v0 p.1 p.2)) :=
    smConst.add (g4 smConst hv0_sm)
  have h1:Smooth (fun p:ℝ × C₂ =>normSq (1+a7 b0 (v0 p.1 p.2))):=by
    have heq:(fun p:ℝ × C₂ =>normSq (1+a7 b0 (v0 p.1 p.2))) =
        fun p=>(1+a7 b0 (v0 p.1 p.2)).re*(1+a7 b0 (v0 p.1 p.2)).re +
                 (1+a7 b0 (v0 p.1 p.2)).im*(1+a7 b0 (v0 p.1 p.2)).im:=by
      ext p;simp [normSq_apply]
    rw [heq];exact ((cRE.comp h0).mul (cRE.comp h0)).add
      ((cIM.comp h0).mul (cIM.comp h0))
  obtain ⟨pMin,hpMin_mem,hpMin⟩:=h13.exists_isMinOn h4 h1.continuous.continuousOn
  set cB:ℝ:=normSq (1+a7 b0 (v0 pMin.1 pMin.2))
  have h3:0< cB:=normSq_pos.mpr (hav pMin.1 hpMin_mem.1 pMin.2 hpMin_mem.2)
  let h10:ℝ→ C₂ → ℂ:=fun h z =>
    star (1+a7 b0 (v0 h z))*(((d7 cB (normSq (1+a7 b0 (v0 h z))))⁻¹:ℝ):ℂ)
  have h5:Smooth (uncurry h10) :=
    (cCJ.comp h0).mul
      (cOR.comp (((d6 cB).comp h1).inv (fun p=>(c8 h3 _).ne')))
  have h6:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,h10 h z=(1+a7 b0 (v0 h z))⁻¹:=fun h hh z hz=>by
    simp only [h10,b4 h3 (isMinOn_iff.mp hpMin (h,z) ⟨hh,hz⟩),Complex.inv_def,star_def]
  let h11:ℝ→ C₂ → C₃ :=fun h z=>v1 h z - (a7 b0 (v1 h z)*h10 h z)•(v0 h z+b0)
  have h2:Smooth (uncurry h11) :=
    hv1_sm.sub (((g4 smConst hv1_sm).mul h5).smul (hv0_sm.add smConst))
  let Φ:ℝ→ C₂ → C₂ :=fun h z=>(a7 c1 (h11 h z),a7 c2 (h11 h z))
  have hΦ_sm:Smooth (uncurry Φ) :=
    (g4 smConst h2).prodMk (g4 smConst h2)
  have hΦ_eq:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,Φ h z=m2 b0 c1 c2 (v0 h z) (v1 h z):=fun h hh z hz=>by
    simp only [Φ,m2,h11,w4,h6 h hh z hz]
  exact ⟨Φ,hΦ_sm,hΦ_eq,fun h hh z hz=>by
    rw [hΦ_eq h hh z hz]
    exact av hb0 hb0_c1 hb0_c2 hc1 hc2 hc12 (hv_on h hh z hz).1 (hv_on h hh z hz).2.1 (hv_on h hh z hz).2.2 (hav h hh z hz)⟩
set_option maxHeartbeats 1600000 in
lemma y4 (k:ℤ) {Tc:Fin 3→ C₂ → C₃ }
    (hTc_sm:∀ i:Fin 3,Smooth (Tc i))
    (hTc_indep:∀ z∈S3,∀ (a:C₃),(∑ i:Fin 3,a i•Tc i z)=0→ ∀ i,a i=0)
    (hTc_S1:∀ (i:Fin 3) (z:C₂),z∈S3→ ∀ α:ℝ,
      Tc i (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        exp ((((match i with | 0=>-(2*k) | 1=>k | 2=>k:ℤ):ℂ)*(α:ℂ)*I))•Tc i z)
    {w01 w11 v01 v11:C₂ → C₃ }
    (hw01_eq:∀ z∈S3,w01 z=(((sqrt 3)⁻¹:ℝ):ℂ)•(Tc 0 z+Tc 1 z+Tc 2 z))
    (hw11_eq:∀ z∈S3,w11 z=(((sqrt 3)⁻¹:ℝ):ℂ)•(Tc 0 z+ω3•Tc 1 z+(ω3^2)•Tc 2 z))
    (hv01_eq:∀ z∈S3,v01 z=(((sqrt (∑ j:Fin 3,normSq (w01 z j)))⁻¹:ℝ):ℂ)•w01 z)
    (hv11_eq:∀ z∈S3,let w1p:=w11 z - (a7 (v01 z) (w11 z))•v01 z
      v11 z=(((sqrt (∑ j:Fin 3,normSq (w1p j)))⁻¹:ℝ):ℂ)•w1p) :
    ∃ (u0 u1:ℝ→ C₂ → C₃ ) (Q:C₂ → i8),
      Smooth (uncurry u0)∧Smooth (uncurry u1) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (u0 t z) (u0 t z)=1∧a7 (u1 t z) (u1 t z)=1∧a7 (u0 t z) (u1 t z)=0) ∧
      (∀ z∈S3,u0 0 z=v01 z∧u1 0 z=v11 z) ∧
      (∀ z∈S3,u0 1 z=(fun r=>(Q z*o6) r 0)∧u1 1 z=(fun r=>(Q z*o6) r 1)) ∧
      Smooth Q∧(∀ z∈S3,c9 (Q z)) ∧
      (∀ z∈S3,∀ α:ℝ,
        Q (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        Q z*diagonal ![exp (((-(2*k):ℤ):ℂ)*(α:ℂ)*I),
                                exp (((k:ℤ):ℂ)*(α:ℂ)*I),
                                exp (((k:ℤ):ℂ)*(α:ℂ)*I)]):=by
  let wgt:Fin 3→ ℤ:=fun i=>match i with | 0=>-(2*k) | 1=>k | 2=>k
  have h27:S3.Nonempty:=⟨(1,0),by simp [S3]⟩
  obtain ⟨zM0,hzM0_mem,hzM0⟩:=j4.exists_isMinOn h27 (g0 (hTc_sm 0)).continuous.continuousOn
  set d0:ℝ:=∑ j:Fin 3,normSq (Tc 0 zM0 j)
  have h5:0< d0:=by
    have hne:Tc 0 zM0≠0:=fun h0=>one_ne_zero (hTc_indep zM0 hzM0_mem ![1,0,0] (by simp [sum_univ_three,h0]) 0)
    obtain ⟨j,hj⟩:∃ j:Fin 3,Tc 0 zM0 j≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    exact lt_of_lt_of_le (normSq_pos.mpr hj) (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
  let q0:C₂ → C₃ :=fun z =>
    (((sqrt (d7 d0 (∑ j:Fin 3,normSq (Tc 0 z j))))⁻¹:ℝ):ℂ)•Tc 0 z
  have h16:Smooth q0 :=
    (cOR.comp (((d6 d0).comp (g0 (hTc_sm 0))).sqrt
      (fun p=>(c8 h5 _).ne') |>.inv (fun p=>(sqrt_pos.mpr (c8 h5 _)).ne'))).smul (hTc_sm 0)
  have h14:∀ z∈S3,a7 (q0 z) (q0 z)=1:=fun z hz=>by
    have hge:=isMinOn_iff.mp hzM0 z hz;have h15:0< ∑ j:Fin 3,normSq (Tc 0 z j):=lt_of_lt_of_le h5 hge
    rw [c5];simp only [q0,Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,
      ← mul_sum,b4 h5 hge]
    have hsq:=sq_sqrt h15.le
    have h1:(sqrt (∑ j:Fin 3,normSq (Tc 0 z j)))⁻¹ *
        (sqrt (∑ j:Fin 3,normSq (Tc 0 z j)))⁻¹*(∑ j:Fin 3,normSq (Tc 0 z j))=1:=by
      rw [← sq,inv_pow,hsq,inv_mul_cancel₀ h15.ne']
    rw [h1,ofReal_one]
  let T1p:C₂ → C₃ :=fun z=>Tc 1 z - (a7 (q0 z) (Tc 1 z))•q0 z
  have h22:Smooth T1p:=(hTc_sm 1).sub ((g4 h16 (hTc_sm 1)).smul h16)
  obtain ⟨zM1,hzM1_mem,hzM1⟩:=j4.exists_isMinOn h27 (g0 h22).continuous.continuousOn
  set d1:ℝ:=∑ j:Fin 3,normSq (T1p zM1 j)
  have h6:0< d1:=by
    have hne:T1p zM1≠0:=fun h0=>by
      let sc0:ℂ:=((sqrt (d7 d0 (∑ j:Fin 3,normSq (Tc 0 zM1 j))))⁻¹:ℝ)
      have h35:∑ i:Fin 3,![-a7 (q0 zM1) (Tc 1 zM1)*sc0,1,0] i•Tc i zM1=0:=by
        simp only [sum_univ_three,cons_val_zero,cons_val_one,cons_val,zero_smul,add_zero,one_smul]
        have:(-a7 (q0 zM1) (Tc 1 zM1)*sc0)•Tc 0 zM1+Tc 1 zM1=T1p zM1:=by
          simp only [T1p,q0,sc0,smul_smul];ext j;simp;ring
        rw [← h0];exact this
      exact one_ne_zero (hTc_indep zM1 hzM1_mem _ h35 1)
    obtain ⟨j,hj⟩:∃ j:Fin 3,T1p zM1 j≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    exact lt_of_lt_of_le (normSq_pos.mpr hj) (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
  let q1:C₂ → C₃ :=fun z =>
    (((sqrt (d7 d1 (∑ j:Fin 3,normSq (T1p z j))))⁻¹:ℝ):ℂ)•T1p z
  have h28:Smooth q1 :=
    (cOR.comp (((d6 d1).comp (g0 h22)).sqrt
      (fun p=>(c8 h6 _).ne') |>.inv (fun p=>(sqrt_pos.mpr (c8 h6 _)).ne'))).smul h22
  have h3:∀ z∈S3,a7 (q1 z) (q1 z)=1∧a7 (q0 z) (q1 z)=0:=fun z hz=>by
    have hge:=isMinOn_iff.mp hzM1 z hz;have h15:0< ∑ j:Fin 3,normSq (T1p z j):=lt_of_lt_of_le h6 hge
    constructor
    · rw [c5];simp only [q1,Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,
        ← mul_sum,b4 h6 hge]
      have hsq:=sq_sqrt h15.le
      have h1:(sqrt (∑ j:Fin 3,normSq (T1p z j)))⁻¹ *
          (sqrt (∑ j:Fin 3,normSq (T1p z j)))⁻¹*(∑ j:Fin 3,normSq (T1p z j))=1:=by
        rw [← sq,inv_pow,hsq,inv_mul_cancel₀ h15.ne']
      rw [h1,ofReal_one]
    · simp only [q1,b5,T1p,sub_eq_add_neg,← neg_smul,d5,b5,h14 z hz];ring
  let T2p:C₂ → C₃ :=fun z=>Tc 2 z - (a7 (q0 z) (Tc 2 z))•q0 z - (a7 (q1 z) (Tc 2 z))•q1 z
  have h23:Smooth T2p :=
    ((hTc_sm 2).sub ((g4 h16 (hTc_sm 2)).smul h16)).sub ((g4 h28 (hTc_sm 2)).smul h28)
  obtain ⟨zM2,hzM2_mem,hzM2⟩:=j4.exists_isMinOn h27 (g0 h23).continuous.continuousOn
  set d2:ℝ:=∑ j:Fin 3,normSq (T2p zM2 j)
  have h11:0< d2:=by
    have hne:T2p zM2≠0:=fun h0=>by
      let sc0:ℂ:=((sqrt (d7 d0 (∑ j:Fin 3,normSq (Tc 0 zM2 j))))⁻¹:ℝ)
      let sc1:ℂ:=((sqrt (d7 d1 (∑ j:Fin 3,normSq (T1p zM2 j))))⁻¹:ℝ)
      let c02:=a7 (q0 zM2) (Tc 2 zM2)
      let c12:=a7 (q1 zM2) (Tc 2 zM2)
      let c01:=a7 (q0 zM2) (Tc 1 zM2)
      have h35:∑ i:Fin 3,![(c12*sc1*c01 - c02)*sc0,-(c12*sc1),1] i•Tc i zM2=0:=by
        simp only [sum_univ_three,cons_val_zero,cons_val_one,cons_val,one_smul]
        have:((c12*sc1*c01 - c02)*sc0)•Tc 0 zM2+(-(c12*sc1))•Tc 1 zM2+Tc 2 zM2=T2p zM2:=by
          ext j;simp only [T2p,q1,T1p,q0,sc0,sc1,c02,c12,c01,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
        rw [this,h0]
      exact one_ne_zero (hTc_indep zM2 hzM2_mem _ h35 2)
    obtain ⟨j,hj⟩:∃ j:Fin 3,T2p zM2 j≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    exact lt_of_lt_of_le (normSq_pos.mpr hj) (single_le_sum (fun m _=>normSq_nonneg _) (mem_univ j))
  let q2:C₂ → C₃ :=fun z =>
    (((sqrt (d7 d2 (∑ j:Fin 3,normSq (T2p z j))))⁻¹:ℝ):ℂ)•T2p z
  have h50:Smooth q2 :=
    (cOR.comp (((d6 d2).comp (g0 h23)).sqrt
      (fun p=>(c8 h11 _).ne') |>.inv (fun p=>(sqrt_pos.mpr (c8 h11 _)).ne'))).smul h23
  have h4:∀ z∈S3,a7 (q2 z) (q2 z)=1∧a7 (q0 z) (q2 z)=0∧a7 (q1 z) (q2 z)=0:=fun z hz=>by
    have hge:=isMinOn_iff.mp hzM2 z hz;have h15:0< ∑ j:Fin 3,normSq (T2p z j):=lt_of_lt_of_le h11 hge
    have h10:a7 (q1 z) (q0 z)=0:=by rw [← d3,(h3 z hz).2,star_zero]
    refine ⟨?_,?_,?_⟩
    · rw [c5];simp only [q2,Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,
        ← mul_sum,b4 h11 hge]
      have hsq:=sq_sqrt h15.le
      have h1:(sqrt (∑ j:Fin 3,normSq (T2p z j)))⁻¹ *
          (sqrt (∑ j:Fin 3,normSq (T2p z j)))⁻¹*(∑ j:Fin 3,normSq (T2p z j))=1:=by
        rw [← sq,inv_pow,hsq,inv_mul_cancel₀ h15.ne']
      rw [h1,ofReal_one]
    · simp only [q2,b5,T2p,sub_eq_add_neg,← neg_smul,d5,b5,
        h14 z hz,(h3 z hz).2];ring
    · simp only [q2,b5,T2p,sub_eq_add_neg,← neg_smul,d5,b5,
        h10,(h3 z hz).1];ring
  let Q:C₂ → i8:=fun z=>Matrix.of fun r c=>match c with | 0=>q0 z r | 1=>q1 z r | 2=>q2 z r
  have h36:Smooth Q:=by
    rw [a9];intro r c;fin_cases c
    · exact (contDiff_pi.mp h16) r
    · exact (contDiff_pi.mp h28) r
    · exact (contDiff_pi.mp h50) r
  have h42:∀ z∈S3,c9 (Q z):=fun z hz=>by
    rw [b8];intro i j
    have h10:a7 (q1 z) (q0 z)=0:=by rw [← d3,(h3 z hz).2,star_zero]
    have h20:a7 (q2 z) (q0 z)=0:=by rw [← d3,(h4 z hz).2.1,star_zero]
    have h21:a7 (q2 z) (q1 z)=0:=by rw [← d3,(h4 z hz).2.2,star_zero]
    fin_cases i <;> fin_cases j <;> simp only [Q,of_apply,↓reduceIte]
    · exact h14 z hz
    · exact (h3 z hz).2
    · exact (h4 z hz).2.1
    · exact h10
    · exact (h3 z hz).1
    · exact (h4 z hz).2.2
    · exact h20
    · exact h21
    · exact (h4 z hz).1
  have h55:∀ z∈S3,∀ α:ℝ,
      Q (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
      Q z*diagonal ![exp (((-(2*k):ℤ):ℂ)*(α:ℂ)*I),
                              exp (((k:ℤ):ℂ)*(α:ℂ)*I),
                              exp (((k:ℤ):ℂ)*(α:ℂ)*I)]:=by
    intro z hz α
    set z':C₂:=(exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)
    let lam:C₃:=fun i=>exp (((wgt i:ℤ):ℂ)*(α:ℂ)*I)
    have h24:∀ i:Fin 3,normSq (lam i)=1:=fun i=>by
      have:((wgt i:ℤ):ℂ)*(α:ℂ)*I=((((wgt i:ℤ):ℝ)*α:ℝ):ℂ)*I:=by push_cast;ring
      rw [← sq_norm];simp only [lam,this,norm_exp_ofReal_mul_I,one_pow]
    have h17:∀ i:Fin 3,star (lam i)*lam i=1:=fun i=>by
      rw [mul_comm,star_def,mul_conj,h24 i,ofReal_one]
    have hT':∀ i:Fin 3,Tc i z'=lam i•Tc i z:=fun i=>hTc_S1 i z hz α
    have hq0':q0 z'=lam 0•q0 z:=by
      have hns:∑ j:Fin 3,normSq (Tc 0 z' j)=∑ j:Fin 3,normSq (Tc 0 z j):=by
        simp only [hT' 0,Pi.smul_apply,smul_eq_mul,normSq_mul,h24 0,one_mul]
      simp only [q0];rw [hns,hT' 0,smul_smul,smul_smul];congr 1;ring
    have h18:∀ (c:ℂ) (x y:C₃),a7 (c•x) y=star c*a7 x y:=fun c x y=>by
      simp only [a7,Pi.smul_apply,smul_eq_mul,star_mul',mul_sum];exact sum_congr rfl fun j _=>by ring
    have hT1p':T1p z'=lam 1•T1p z:=by
      simp only [T1p,hT' 1,hq0',h18,b5,smul_smul]
      ext j;simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -(a7 (q0 z) (Tc 1 z)*lam 1*q0 z j)*h17 0
    have hq1':q1 z'=lam 1•q1 z:=by
      have hns:∑ j:Fin 3,normSq (T1p z' j)=∑ j:Fin 3,normSq (T1p z j):=by
        simp only [hT1p',Pi.smul_apply,smul_eq_mul,normSq_mul,h24 1,one_mul]
      simp only [q1];rw [hns,hT1p',smul_smul,smul_smul];congr 1;ring
    have hT2p':T2p z'=lam 2•T2p z:=by
      simp only [T2p,hT' 2,hq0',hq1',h18,b5,smul_smul]
      ext j;simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -(a7 (q0 z) (Tc 2 z)*lam 2*q0 z j)*h17 0 -
                         (a7 (q1 z) (Tc 2 z)*lam 2*q1 z j)*h17 1
    have hq2':q2 z'=lam 2•q2 z:=by
      have hns:∑ j:Fin 3,normSq (T2p z' j)=∑ j:Fin 3,normSq (T2p z j):=by
        simp only [hT2p',Pi.smul_apply,smul_eq_mul,normSq_mul,h24 2,one_mul]
      simp only [q2];rw [hns,hT2p',smul_smul,smul_smul];congr 1;ring
    ext r c;simp only [mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
    fin_cases c
    · simpa [Q,lam,wgt,mul_comm] using congr_fun hq0' r
    · simpa [Q,lam,wgt,mul_comm] using congr_fun hq1' r
    · simpa [Q,lam,wgt,mul_comm] using congr_fun hq2' r
  let h34:C₂ → i8:=fun z=>Matrix.of fun r c=>Tc c z r
  have h37:Smooth h34:=by rw [a9];intro r c;exact (contDiff_pi.mp (hTc_sm c)) r
  let h13:C₂ → i8:=fun z=>(Q z)ᴴ*h34 z
  have h38:Smooth h13:=by
    rw [a9];intro r c;simp only [h13,mul_apply,conjTranspose_apply]
    exact ContDiff.sum fun m _=>(cCJ.comp (a9.mp h36 m r)).mul (a9.mp h37 m c)
  let h12:ℝ→ C₂ → i8:=fun t z =>
    Q z*((((1 - t:ℝ):ℂ)•h13 z+((t:ℝ):ℂ)•(1:i8))*o6)
  have h26:Smooth (uncurry h12):=by
    have hM:Smooth (fun p:ℝ × C₂ =>(((1 - p.1:ℝ):ℂ)•h13 p.2+((p.1:ℝ):ℂ)•(1:i8))):=by
      rw [a9];intro r c
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      exact ((cOR.comp (smConst.sub smFst)).mul ((a9.mp h38 r c).comp smSnd)).add
        ((cOR.comp smFst).mul smConst)
    have hMd:Smooth (fun p:ℝ × C₂ =>((((1 - p.1:ℝ):ℂ)•h13 p.2+((p.1:ℝ):ℂ)•(1:i8))*o6)):=by
      rw [a9];intro r c;simp only [mul_apply]
      exact ContDiff.sum fun m _=>(a9.mp hM r m).mul smConst
    rw [a9];intro r c;simp only [uncurry,h12,mul_apply]
    exact ContDiff.sum fun m _=>((a9.mp h36 r m).comp smSnd).mul (a9.mp hMd m c)
  have h58:∀ z∈S3,h13 z 1 0=0∧h13 z 2 0=0∧h13 z 2 1=0 ∧
      (∃ r0 > (0:ℝ),h13 z 0 0=(r0:ℂ))∧(∃ r1 > (0:ℝ),h13 z 1 1=(r1:ℂ))∧(∃ r2 > (0:ℝ),h13 z 2 2=(r2:ℂ)):=by
    intro z hz
    have h19:∀ i j:Fin 3,h13 z i j=a7 (match i with | 0=>q0 z | 1=>q1 z | 2=>q2 z) (Tc j z):=fun i j=>by
      fin_cases i <;> simp [h13,mul_apply,conjTranspose_apply,Q,h34,a7]
    have hp0:0< ∑ j:Fin 3,normSq (Tc 0 z j):=lt_of_lt_of_le h5 (isMinOn_iff.mp hzM0 z hz)
    have hp1:0< ∑ j:Fin 3,normSq (T1p z j):=lt_of_lt_of_le h6 (isMinOn_iff.mp hzM1 z hz)
    have hp2:0< ∑ j:Fin 3,normSq (T2p z j):=lt_of_lt_of_le h11 (isMinOn_iff.mp hzM2 z hz)
    have h25:Tc 0 z=((sqrt (∑ j:Fin 3,normSq (Tc 0 z j)):ℝ):ℂ)•q0 z:=by
      simp only [q0,b4 h5 (isMinOn_iff.mp hzM0 z hz),smul_smul]
      have hne:(sqrt (∑ j:Fin 3,normSq (Tc 0 z j)):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr hp0).ne'
      rw [ofReal_inv,mul_inv_cancel₀ hne,one_smul]
    have h29:T1p z=((sqrt (∑ j:Fin 3,normSq (T1p z j)):ℝ):ℂ)•q1 z:=by
      simp only [q1,b4 h6 (isMinOn_iff.mp hzM1 z hz),smul_smul]
      have hne:(sqrt (∑ j:Fin 3,normSq (T1p z j)):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr hp1).ne'
      rw [ofReal_inv,mul_inv_cancel₀ hne,one_smul]
    have h43:T2p z=((sqrt (∑ j:Fin 3,normSq (T2p z j)):ℝ):ℂ)•q2 z:=by
      simp only [q2,b4 h11 (isMinOn_iff.mp hzM2 z hz),smul_smul]
      have hne:(sqrt (∑ j:Fin 3,normSq (T2p z j)):ℂ)≠0:=by exact_mod_cast (sqrt_pos.mpr hp2).ne'
      rw [ofReal_inv,mul_inv_cancel₀ hne,one_smul]
    have h30:Tc 1 z=T1p z+a7 (q0 z) (Tc 1 z)•q0 z:=by ext j;simp [T1p]
    have h44:Tc 2 z=T2p z+a7 (q0 z) (Tc 2 z)•q0 z+a7 (q1 z) (Tc 2 z)•q1 z:=by ext j;simp [T2p];ring
    have h10:a7 (q1 z) (q0 z)=0:=by rw [← d3,(h3 z hz).2,star_zero]
    have h20:a7 (q2 z) (q0 z)=0:=by rw [← d3,(h4 z hz).2.1,star_zero]
    have h21:a7 (q2 z) (q1 z)=0:=by rw [← d3,(h4 z hz).2.2,star_zero]
    refine ⟨?_,?_,?_,
      ⟨sqrt (∑ j:Fin 3,normSq (Tc 0 z j)),sqrt_pos.mpr hp0,?_⟩,
      ⟨sqrt (∑ j:Fin 3,normSq (T1p z j)),sqrt_pos.mpr hp1,?_⟩,
      ⟨sqrt (∑ j:Fin 3,normSq (T2p z j)),sqrt_pos.mpr hp2,?_⟩⟩
    · rw [h19 1 0,h25,b5,h10,mul_zero]
    · rw [h19 2 0,h25,b5,h20,mul_zero]
    · rw [h19 2 1];dsimp only;rw [h30,h29,d5,b5 _ _ (q1 z),b5 _ _ (q0 z),h21,h20];ring
    · rw [h19 0 0];dsimp only;(conv_lhs=>rw [h25]);rw [b5,h14 z hz,mul_one]
    · rw [h19 1 1];dsimp only;(conv_lhs=>rw [h30,h29]);rw [d5,b5 _ _ (q1 z),b5 _ _ (q0 z),(h3 z hz).1,h10];ring
    · rw [h19 2 2];dsimp only;(conv_lhs=>rw [h44,h43]);rw [d5,d5,b5 _ _ (q2 z),b5 _ _ (q0 z),
        b5 _ _ (q1 z),(h4 z hz).1,h20,h21];ring
  let b0c:ℝ→ C₂ → C₃ :=fun t z r=>h12 t z r 0
  let b1c:ℝ→ C₂ → C₃ :=fun t z r=>h12 t z r 1
  have h45:Smooth (uncurry b0c):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h26 r 0
  have h46:Smooth (uncurry b1c):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h26 r 1
  have h39:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,∀ (α β:ℂ),α•b0c t z+β•b1c t z=0→ α=0∧β=0:=by
    intro t ht z hz α β hlin
    set M:i8:=((1 - t:ℝ):ℂ)•h13 z+((t:ℝ):ℂ)•(1:i8)
    have h59:(h12 t z).mulVec ![α,β,0]=0:=by
      ext r;simp only [mulVec,dotProduct,sum_univ_three,cons_val_zero,cons_val_one,cons_val,
        mul_zero,add_zero]
      have hr:α*h12 t z r 0+β*h12 t z r 1=0:=by simpa [b0c,b1c,Pi.zero_apply] using congr_fun hlin r
      change h12 t z r 0*α+h12 t z r 1*β=0
      linear_combination hr
    have h51:M.mulVec (o6.mulVec ![α,β,0])=0:=by
      have h1:(Q z)ᴴ.mulVec ((h12 t z).mulVec ![α,β,0])=0:=by rw [h59,Matrix.mulVec_zero]
      have hQu:(Q z)ᴴ*Q z=1:=h42 z hz
      rw [mulVec_mulVec] at h1
      have hB:(Q z)ᴴ*h12 t z=M*o6:=by simp only [h12,M,← Matrix.mul_assoc,hQu,Matrix.one_mul]
      rw [hB,← mulVec_mulVec] at h1;exact h1
    have ⟨h10,h20,h21,⟨r0,hr0,hR00⟩,⟨r1,hr1,hR11⟩,⟨r2,hr2,hR22⟩⟩:=h58 z hz
    set x:C₃:=o6.mulVec ![α,β,0]
    have hx2:x 2=0:=by
      have h2:=congr_fun h51 2
      simp only [mulVec,dotProduct,sum_univ_three,M,Matrix.add_apply,Matrix.smul_apply,
        one_apply,reduceEq,↓reduceIte,h20,h21,hR22,smul_eq_mul,mul_zero,add_zero,zero_mul,zero_add] at h2
      have hne:((1 - t:ℝ):ℂ)*(r2:ℂ)+(t:ℂ)≠0:=by
        have h15:0< (1 - t)*r2+t:=by
          by_cases ht1:t=1
          · subst ht1;norm_num
          · have h1t:0< 1 - t:=lt_of_le_of_ne (by linarith [ht.2]) (fun h=>ht1 (by linarith))
            linarith [mul_pos h1t hr2,ht.1]
        have:((1 - t:ℝ):ℂ)*(r2:ℂ)+(t:ℂ)=(((1 - t)*r2+t:ℝ):ℂ):=by push_cast;ring
        rw [this];exact_mod_cast h15.ne'
      exact (mul_eq_zero.mp (by simpa [mul_one] using h2)).resolve_left hne
    have hx1:x 1=0:=by
      have h1:=congr_fun h51 1
      simp only [mulVec,dotProduct,sum_univ_three,M,Matrix.add_apply,Matrix.smul_apply,
        one_apply,reduceEq,↓reduceIte,h10,hR11,hx2,smul_eq_mul,mul_zero,add_zero,zero_mul,zero_add] at h1
      have hne:((1 - t:ℝ):ℂ)*(r1:ℂ)+(t:ℂ)≠0:=by
        have h15:0< (1 - t)*r1+t:=by
          by_cases ht1:t=1
          · subst ht1;norm_num
          · have h1t:0< 1 - t:=lt_of_le_of_ne (by linarith [ht.2]) (fun h=>ht1 (by linarith))
            linarith [mul_pos h1t hr1,ht.1]
        have:((1 - t:ℝ):ℂ)*(r1:ℂ)+(t:ℂ)=(((1 - t)*r1+t:ℝ):ℂ):=by push_cast;ring
        rw [this];exact_mod_cast h15.ne'
      exact (mul_eq_zero.mp (by simpa [mul_one] using h1)).resolve_left hne
    have hx0:x 0=0:=by
      have h0:=congr_fun h51 0
      simp only [mulVec,dotProduct,sum_univ_three,M,Matrix.add_apply,Matrix.smul_apply,
        one_apply,reduceEq,↓reduceIte,hR00,hx1,hx2,smul_eq_mul,mul_zero,add_zero] at h0
      have hne:((1 - t:ℝ):ℂ)*(r0:ℂ)+(t:ℂ)≠0:=by
        have h15:0< (1 - t)*r0+t:=by
          by_cases ht1:t=1
          · subst ht1;norm_num
          · have h1t:0< 1 - t:=lt_of_le_of_ne (by linarith [ht.2]) (fun h=>ht1 (by linarith))
            linarith [mul_pos h1t hr0,ht.1]
        have:((1 - t:ℝ):ℂ)*(r0:ℂ)+(t:ℂ)=(((1 - t)*r0+t:ℝ):ℂ):=by push_cast;ring
        rw [this];exact_mod_cast h15.ne'
      exact (mul_eq_zero.mp (by simpa [mul_one] using h0)).resolve_left hne
    have h47:x=0:=by ext j;fin_cases j <;> assumption
    have h31:(![α,β,0]:C₃)=0:=by
      have h1:o6ᴴ.mulVec x=0:=by rw [h47,Matrix.mulVec_zero]
      have hdU:o6ᴴ*o6=1:=k5
      simpa only [x,mulVec_mulVec,hdU,Matrix.one_mulVec] using h1
    exact ⟨congr_fun h31 0,congr_fun h31 1⟩
  obtain ⟨u0,u1,hu0_sm,hu1_sm,hu_on,hu_eq⟩:=ai h45 h46 h39
  have h32:∀ z∈S3,b0c 0 z=w01 z∧b1c 0 z=w11 z:=fun z hz=>by
    have hB0:h12 0 z=h34 z*o6:=by
      simp only [h12,h13,sub_zero,ofReal_one,one_smul,ofReal_zero,zero_smul,add_zero,
        ← Matrix.mul_assoc,j5 (h42 z hz),Matrix.one_mul]
    constructor
    · ext r
      simp only [b0c,hB0,mul_apply,h34,o6,of_apply,sum_univ_three,
        val_zero,mul_zero,pow_zero,mul_one,hw01_eq z hz,
        Pi.smul_apply,Pi.add_apply,smul_eq_mul,ofReal_inv];ring
    · ext r
      simp only [b1c,hB0,mul_apply,h34,o6,of_apply,sum_univ_three,
        val_zero,val_one,val_two,mul_one,pow_zero,pow_one,hw11_eq z hz,
        Pi.smul_apply,Pi.add_apply,smul_eq_mul,ofReal_inv];ring
  have h52:∀ z∈S3,u0 0 z=v01 z∧u1 0 z=v11 z:=fun z hz=>by
    have h0I:=zeroInUnit
    have h40:u0 0 z=v01 z:=by rw [(hu_eq 0 h0I z hz).1,hv01_eq z hz,(h32 z hz).1]
    exact ⟨h40,by rw [(hu_eq 0 h0I z hz).2,hv11_eq z hz,h40,(h32 z hz).2]⟩
  have h53:∀ z∈S3,u0 1 z=(fun r=>(Q z*o6) r 0)∧u1 1 z=(fun r=>(Q z*o6) r 1):=fun z hz=>by
    have h1I:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
    have hB1:h12 1 z=Q z*o6:=by simp [h12]
    have h54:=b8.mp (d9 (h42 z hz) k5)
    have h48:b0c 1 z=fun r=>(Q z*o6) r 0:=by ext r;simp [b0c,hB1]
    have h41:b1c 1 z=fun r=>(Q z*o6) r 1:=by ext r;simp [b1c,hB1]
    have h60:∑ j:Fin 3,normSq (b0c 1 z j)=1:=by
      have h1:=h54 0 0;simp only [↓reduceIte,← h48,c5] at h1;exact_mod_cast h1
    have h49:u0 1 z=fun r=>(Q z*o6) r 0:=by
      rw [(hu_eq 1 h1I z hz).1,h60,sqrt_one,inv_one,ofReal_one,one_smul,h48]
    have h33:a7 (u0 1 z) (b1c 1 z)=0:=by rw [h49,h41];simpa using h54 0 1
    have h61:∑ j:Fin 3,normSq ((b1c 1 z - a7 (u0 1 z) (b1c 1 z)•u0 1 z) j)=1:=by
      rw [h33,zero_smul,sub_zero]
      have h1:=h54 1 1;simp only [↓reduceIte,← h41,c5] at h1;exact_mod_cast h1
    refine ⟨h49,?_⟩
    rw [(hu_eq 1 h1I z hz).2,h61,sqrt_one,inv_one,ofReal_one,one_smul,h33,zero_smul,sub_zero,h41]
  exact ⟨u0,u1,Q,hu0_sm,hu1_sm,hu_on,h52,h53,h36,h42,h55⟩
noncomputable def k2 (b0 v x:C₃):C₃ :=
  let vx:=a7 v x
  let xp:=x - vx•v
  vx•b0+xp - (a7 b0 xp*(1+a7 b0 v)⁻¹)•(v+b0)
noncomputable def s9 (b0 v:C₃):i8 :=
  Matrix.of fun r c=>k2 b0 v (single c 1) r
lemma l6 (b0 v x:C₃):(s9 b0 v).mulVec x=k2 b0 v x:=by
  have h1:∀ (a:ℂ) (u w:C₃),k2 b0 v (u+a•w)=k2 b0 v u+a•k2 b0 v w:=fun a u w=>by
    have hxp:u+a•w - (a7 v u+a*a7 v w)•v=(u - a7 v u•v)+a•(w - a7 v w•v):=by
      ext j;simp;ring
    have hb0:a7 b0 (u+a•w - (a7 v u+a*a7 v w)•v) =
        a7 b0 (u - a7 v u•v)+a*a7 b0 (w - a7 v w•v):=by
      rw [hxp,d5,b5]
    ext r;simp only [k2,d5,b5,hxp,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  have h2:∀ u w:C₃,k2 b0 v (u+w)=k2 b0 v u+k2 b0 v w:=fun u w=>by
    simpa using h1 1 u w
  have hx:x=x 0•single 0 1+(x 1•single 1 1+x 2•single 2 1):=by
    ext j;fin_cases j <;> simp
  have h0:k2 b0 v 0=0:=by ext r;simp [k2,a7]
  have hsm:∀ (a:ℂ) w,k2 b0 v (a•w)=a•k2 b0 v w:=fun a w=>by
    simpa [h0] using h1 a 0 w
  conv_rhs=>rw [hx,h2,h2,hsm,hsm,hsm]
  ext r;simp only [mulVec,dotProduct,s9,of_apply,sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
lemma w8 {b0 v:C₃} (_hb0:a7 b0 b0=1) (hv:a7 v v=1) (_hav:1+a7 b0 v≠0) :
    k2 b0 v v=b0:=by
  simp only [k2,hv,one_smul,sub_self,add_zero]
  have h0:a7 b0 0=0:=by simp [a7]
  simp [h0]
lemma ci {b0:C₃} (hb0:a7 b0 b0=1):s9 b0 b0=1:=by
  ext r c
  have h1:=congr_fun (l6 b0 b0 (single c 1)) r
  have h0:(s9 b0 b0).mulVec (single c 1) r=s9 b0 b0 r c:=by
    simp [mulVec,dotProduct,single_apply]
  rw [h0] at h1;rw [h1]
  have hxp:a7 b0 (single c 1 - a7 b0 (single c 1)•b0)=0:=by
    simp only [sub_eq_add_neg,← neg_smul,d5,b5,hb0];ring
  simp only [k2,hxp,zero_mul,zero_smul,sub_zero,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    one_apply,single_apply]
  by_cases hrc:r=c <;> simp [hrc]
lemma w2 {b0 v:C₃} (hb0:a7 b0 b0=1) (hv:a7 v v=1) (hav:1+a7 b0 v≠0) :
    c9 (s9 b0 v):=by
  have h0:∀ x:C₃,a7 (k2 b0 v x) (k2 b0 v x)=a7 x x:=fun x=>by
    set lam:=a7 b0 v
    set vx:=a7 v x
    set xp:=x - vx•v
    set μ:=a7 b0 xp
    set c:=μ*(1+lam)⁻¹
    have h5:a7 v xp=0:=by
      simp only [xp,sub_eq_add_neg,← neg_smul,d5,b5,hv];ring
    have h6:a7 xp v=0:=by rw [← d3,h5,star_zero]
    have h10:∀ (a:ℂ) u w y,a7 (u+a•w) y=a7 u y+star a*a7 w y:=fun a u w y=>by
      simp only [a7,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',add_mul,sum_add_distrib,mul_sum]
      congr 1;exact sum_congr rfl fun j _=>by ring
    have h3:∀ u w y,a7 (u+w) y=a7 u y+a7 w y:=fun u w y=>by
      simpa using h10 1 u w y
    have h21:∀ (a:ℂ) w y,a7 (a•w) y=star a*a7 w y:=fun a w y=>by
      have:=h10 a 0 w y;simpa [a7] using this
    have h11:a7 xp b0=star μ:=by rw [← d3]
    have h14:a7 (v+b0) b0=star lam+1:=by rw [h3,← d3,hb0]
    have h15:a7 b0 (v+b0)=lam+1:=by rw [d5,hb0]
    have h16:a7 xp (v+b0)=star μ:=by rw [d5,h6,zero_add,h11]
    have h17:a7 (v+b0) xp=μ:=by rw [h3,h5,zero_add]
    have h18:a7 (v+b0) (v+b0)=2+lam+star lam:=by
      rw [h3,d5,d5,hv,hb0,← d3 b0 v];ring
    have hW:k2 b0 v x=(vx•b0+xp)+(-c)•(v+b0):=by
      simp only [k2,vx,xp,c,μ,lam,sub_eq_add_neg,neg_smul]
    have h4:1+star lam≠0:=by
      have:star (1+lam)=1+star lam:=by simp
      rw [← this];exact star_ne_zero.mpr hav
    have h12:star c=star μ*(1+star lam)⁻¹:=by simp only [c,star_mul',star_inv₀,star_add,star_one]
    have hxx:a7 x x=star vx*vx+a7 xp xp:=by
      have h22:x=vx•v+xp:=by simp [xp]
      conv_lhs=>rw [h22]
      simp only [h3,d5,h21,b5,hv,h5,h6];ring
    have h19:a7 b0 xp=μ:=rfl
    have h23:a7 b0 v=lam:=rfl
    have h24:a7 v b0=star lam:=by rw [← d3]
    simp only [hW,h10,h3,d5,b5,h21,hb0,hv,h5,h24,
      h19,h15,h11,h16,hxx]
    simp only [star_neg,h12,c];field_simp [hav,h4];ring
  rw [b8];intro i j
  have h25:∀ k:Fin 3,(fun r=>s9 b0 v r k)=k2 b0 v (single k 1):=fun k=>by ext r;rfl
  rw [h25 i,h25 j]
  have h27:∀ x y:C₃,a7 (k2 b0 v x) (k2 b0 v y)=a7 x y:=fun x y=>by
    have h26:∀ (a:ℂ) u w,k2 b0 v (u+a•w)=k2 b0 v u+a•k2 b0 v w:=fun a u w=>by
      rw [← l6,mulVec_add,mulVec_smul,l6,l6]
    have h28:∀ u w,k2 b0 v (u+w)=k2 b0 v u+k2 b0 v w:=fun u w=>by simpa using h26 1 u w
    have h1:=h0 (x+y)
    have h2:=h0 (x+I•y)
    rw [h28 x y] at h1;rw [h26 I x y] at h2
    have h20:∀ (a:ℂ) (u w:C₃),
        a7 (u+a•w) (u+a•w)=a7 u u+a*a7 u w+star a*a7 w u+star a*a*a7 w w:=fun a u w=>by
      simp only [a7,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',add_mul,mul_add,
        sum_add_distrib,mul_sum];ring_nf
      simp only [← sum_add_distrib];exact sum_congr rfl fun k _=>by ring
    have h13:∀ u w:C₃,a7 (u+w) (u+w)=a7 u u+a7 u w+a7 w u+a7 w w:=fun u w=>by
      simpa using h20 1 u w
    rw [h13,h13,h0 x,h0 y] at h1
    rw [h20 I,h20 I,h0 x,h0 y] at h2
    simp only [star_def,conj_I] at h1 h2
    have hI2:I^2=-1:=I_sq
    linear_combination (1/2:ℂ)*h1 - (I/2)*h2 +
      (1/2:ℂ)*((a7 (k2 b0 v x) (k2 b0 v y) - a7 x y) - (a7 (k2 b0 v y) (k2 b0 v x) - a7 y x))*hI2
  rw [h27];simp only [a7,single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte]
  by_cases hij:i=j <;> simp [hij,Ne.symm]
lemma k8 {b0 v:C₃} (hb0:a7 b0 b0=1) (hv:a7 v v=1)
    (hav:1+a7 b0 v≠0) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    let raw:C₃:=((1 - t:ℝ):ℂ)•b0+(t:ℂ)•v
    0< ∑ j:Fin 3,normSq (raw j) ∧
    1+a7 b0 ((((sqrt (∑ j:Fin 3,normSq (raw j)))⁻¹:ℝ):ℂ)•raw)≠0:=by
  have h4:∀ (s:ℝ),((∑ j:Fin 3,normSq ((b0+(s:ℂ)•v) j):ℝ):ℂ) =
      ((1+s^2+2*s*(a7 b0 v).re:ℝ):ℂ):=fun s=>by
    rw [← c5]
    have h1:a7 (b0+(s:ℂ)•v) (b0+(s:ℂ)•v) =
        a7 b0 b0+(s:ℂ)*a7 b0 v+(s:ℂ)*star (a7 b0 v)+(s:ℂ)^2*a7 v v:=by
      have h6:star (s:ℂ)=(s:ℂ):=by simp
      simp only [a7,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',
        h6,star_sum,star_star,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _=>by ring
    rw [h1,hb0,hv,mul_one]
    have h12:a7 b0 v+star (a7 b0 v)=(2*(a7 b0 v).re:ℂ):=by
      exact Complex.ext (by simp;ring) (by simp)
    have h2:(1:ℂ)+(s:ℂ)*a7 b0 v+(s:ℂ)*star (a7 b0 v)+(s:ℂ)^2 =
        1+(s:ℂ)^2+(s:ℂ)*(a7 b0 v+star (a7 b0 v)):=by ring
    rw [h2,h12];push_cast;ring
  have h21:(a7 b0 v).re≤ 1:=by
    have hnn:0≤ ∑ j:Fin 3,normSq ((b0+((-1:ℝ):ℂ)•v) j):=sum_nonneg fun j _=>normSq_nonneg _
    have hR:∑ j:Fin 3,normSq ((b0+((-1:ℝ):ℂ)•v) j)=1+(-1:ℝ)^2+2*(-1:ℝ)*(a7 b0 v).re:=by
      exact_mod_cast h4 (-1)
    linarith
  have h22:-1< (a7 b0 v).re:=by
    have hnn:0≤ ∑ j:Fin 3,normSq ((b0+((1:ℝ):ℂ)•v) j):=sum_nonneg fun j _=>normSq_nonneg _
    have hR:∑ j:Fin 3,normSq ((b0+((1:ℝ):ℂ)•v) j)=1+(1:ℝ)^2+2*(1:ℝ)*(a7 b0 v).re:=by
      exact_mod_cast h4 1
    refine lt_of_le_of_ne (by linarith) fun heq=>hav ?_
    have h16:∑ j:Fin 3,normSq ((b0+((1:ℝ):ℂ)•v) j)=0:=by linarith
    have h18:v=-b0:=funext fun j=>by
      have hle:normSq ((b0+((1:ℝ):ℂ)•v) j)≤ 0:=by
        rw [← h16];exact single_le_sum (f:=fun m=>normSq ((b0+((1:ℝ):ℂ)•v) m))
          (fun m _=>normSq_nonneg _) (mem_univ j)
      have h0j:b0 j+v j=0:=by
        simpa using normSq_eq_zero.mp (le_antisymm hle (normSq_nonneg _))
      exact eq_neg_of_add_eq_zero_right h0j
    have h19:a7 b0 (-b0)=-1:=by rw [← neg_one_smul ℂ b0,b5,hb0];ring
    rw [h18,h19];ring
  set raw:C₃:=((1 - t:ℝ):ℂ)•b0+(t:ℂ)•v
  have h3:∑ j:Fin 3,normSq (raw j)=(1 - t)^2+t^2+2*(1 - t)*t*(a7 b0 v).re:=by
    have hC:((∑ j:Fin 3,normSq (raw j):ℝ):ℂ)=(((1 - t)^2+t^2+2*(1 - t)*t*(a7 b0 v).re:ℝ):ℂ):=by
      rw [← c5]
      have h1:a7 raw raw=((1 - t:ℝ):ℂ)^2*a7 b0 b0 +
          ((1 - t:ℝ):ℂ)*(t:ℂ)*(a7 b0 v+star (a7 b0 v))+(t:ℂ)^2*a7 v v:=by
        have h5:star ((1 - t:ℝ):ℂ)=((1 - t:ℝ):ℂ):=by simp
        have h10:star (t:ℂ)=(t:ℂ):=by simp
        simp only [raw,a7,Pi.add_apply,Pi.smul_apply,smul_eq_mul,star_add,star_mul',
          h5,h10,star_sum,star_star,mul_add,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun j _=>by ring
      rw [h1,hb0,hv,mul_one,mul_one]
      have h12:a7 b0 v+star (a7 b0 v)=(2*(a7 b0 v).re:ℂ):=by
        exact Complex.ext (by simp;ring) (by simp)
      rw [h12];push_cast;ring
    exact_mod_cast hC
  have h13:0< ∑ j:Fin 3,normSq (raw j):=by
    rw [h3]
    by_cases ht0:t=0
    · subst ht0;norm_num
    · by_cases ht1:t=1
      · subst ht1;norm_num
      · have h23:0< (1 - t)*t:=mul_pos (lt_of_le_of_ne (by linarith [ht.2]) (by intro h;exact ht1 (by linarith)))
          (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        nlinarith [sq_nonneg (1 - 2*t)]
  refine ⟨h13,fun h0=>?_⟩
  set r:=sqrt (∑ j:Fin 3,normSq (raw j))
  have h14:0< r:=sqrt_pos.mpr h13
  have h17:r^2=(1 - t)^2+t^2+2*(1 - t)*t*(a7 b0 v).re:=by rw [sq_sqrt h13.le,h3]
  have hre:(a7 b0 (((r⁻¹:ℝ):ℂ)•raw)).re=-1:=by
    have:=congr_arg Complex.re h0;simp only [add_re,Complex.one_re,zero_re] at this;linarith
  have h11:(a7 b0 raw).re=(1 - t)+t*(a7 b0 v).re:=by
    simp only [raw,d5,b5,hb0,mul_one,add_re,ofReal_re,
      mul_re,ofReal_im,zero_mul,sub_zero]
  rw [b5] at hre
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,h11] at hre
  have h20:(1 - t)+t*(a7 b0 v).re=-r:=by
    have:=congr_arg (r*·) hre;field_simp [h14.ne'] at this;linarith
  have h15:((1 - t)+t*(a7 b0 v).re)^2=r^2:=by rw [h20];ring
  rw [h17] at h15
  nlinarith [ht.1,ht.2]
lemma q4 {b0:C₃} (hb0:a7 b0 b0=1)
    {v:C₂ → C₃ } (hv_sm:Smooth v)
    (hv_u:∀ z∈S3,a7 (v z) (v z)=1) (hav:∀ z∈S3,1+a7 b0 (v z)≠0) :
    ∃ H:ℝ→ C₂ → i8,
      Smooth (uncurry H) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H t z)) ∧
      (∀ z∈S3,H 0 z=1)∧(∀ z∈S3,H 1 z=s9 b0 (v z)):=by
  let h18:Set (ℝ × C₂ ):=Icc (0:ℝ) 1 ×ˢ S3
  have h12:IsCompact h18:=isCompact_Icc.prod j4
  have h0:h18.Nonempty:=⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩
  let raw:ℝ→ C₂ → C₃ :=fun t z=>((1 - t:ℝ):ℂ)•b0+(t:ℂ)•v z
  have h2:Smooth (uncurry raw) :=
    ((cOR.comp (smConst.sub smFst)).smul smConst).add
      ((cOR.comp smFst).smul (hv_sm.comp smSnd))
  obtain ⟨pMin1,hpMin1_mem,hpMin1⟩:=h12.exists_isMinOn h0 (g0 h2).continuous.continuousOn
  set c1:ℝ:=∑ j:Fin 3,normSq (raw pMin1.1 pMin1.2 j)
  have h3:0< c1:=(k8 hb0 (hv_u _ hpMin1_mem.2) (hav _ hpMin1_mem.2) hpMin1_mem.1).1
  let vt:ℝ→ C₂ → C₃ :=fun t z =>
    (((sqrt (d7 c1 (∑ j:Fin 3,normSq (raw t z j))))⁻¹:ℝ):ℂ)•raw t z
  have h4:Smooth (uncurry vt) :=
    (cOR.comp (((d6 c1).comp (g0 h2)).sqrt
      (fun p=>(c8 h3 _).ne') |>.inv (fun p=>(sqrt_pos.mpr (c8 h3 _)).ne'))).smul h2
  have h5:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
      vt t z=(((sqrt (∑ j:Fin 3,normSq (raw t z j)))⁻¹:ℝ):ℂ)•raw t z:=fun t ht z hz=>by
    have hge:c1≤ ∑ j:Fin 3,normSq (raw t z j):=isMinOn_iff.mp hpMin1 (t,z) ⟨ht,hz⟩
    simp only [vt,b4 h3 hge]
  have h19:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,a7 (vt t z) (vt t z)=1:=fun t ht z hz=>by
    have h20:=(k8 hb0 (hv_u z hz) (hav z hz) ht).1
    rw [h5 t ht z hz,c5]
    simp only [Pi.smul_apply,smul_eq_mul,normSq_mul,normSq_ofReal,← mul_sum]
    have hsq:=sq_sqrt h20.le
    have h1:(sqrt (∑ j:Fin 3,normSq (raw t z j)))⁻¹ *
        (sqrt (∑ j:Fin 3,normSq (raw t z j)))⁻¹*(∑ j:Fin 3,normSq (raw t z j))=1:=by
      rw [← sq,inv_pow,hsq,inv_mul_cancel₀ h20.ne']
    rw [h1,ofReal_one]
  have h13:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,1+a7 b0 (vt t z)≠0:=fun t ht z hz=>by
    rw [h5 t ht z hz];exact (k8 hb0 (hv_u z hz) (hav z hz) ht).2
  have h6:Smooth (fun p:ℝ × C₂ =>1+a7 b0 (vt p.1 p.2)) :=
    smConst.add (g4 smConst h4)
  have h10:Smooth (fun p:ℝ × C₂ =>normSq (1+a7 b0 (vt p.1 p.2))):=by
    have heq:(fun p:ℝ × C₂ =>normSq (1+a7 b0 (vt p.1 p.2))) =
        fun p=>(1+a7 b0 (vt p.1 p.2)).re*(1+a7 b0 (vt p.1 p.2)).re +
                 (1+a7 b0 (vt p.1 p.2)).im*(1+a7 b0 (vt p.1 p.2)).im:=by ext p;simp [normSq_apply]
    rw [heq];exact ((cRE.comp h6).mul (cRE.comp h6)).add
      ((cIM.comp h6).mul (cIM.comp h6))
  obtain ⟨pMin2,hpMin2_mem,hpMin2⟩:=h12.exists_isMinOn h0 h10.continuous.continuousOn
  set c2:ℝ:=normSq (1+a7 b0 (vt pMin2.1 pMin2.2))
  have h11:0< c2:=normSq_pos.mpr (h13 pMin2.1 hpMin2_mem.1 pMin2.2 hpMin2_mem.2)
  let h14:ℝ→ C₂ → ℂ:=fun t z =>
    star (1+a7 b0 (vt t z))*(((d7 c2 (normSq (1+a7 b0 (vt t z))))⁻¹:ℝ):ℂ)
  have h15:Smooth (uncurry h14) :=
    (cCJ.comp h6).mul
      (cOR.comp (((d6 c2).comp h10).inv (fun p=>(c8 h11 _).ne')))
  have h16:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,h14 t z=(1+a7 b0 (vt t z))⁻¹:=fun t ht z hz=>by
    simp only [h14,b4 h11 (isMinOn_iff.mp hpMin2 (t,z) ⟨ht,hz⟩),Complex.inv_def,star_def]
  let H:ℝ→ C₂ → i8:=fun t z=>Matrix.of fun r c =>
    let x:C₃:=single c 1
    let vx:=a7 (vt t z) x
    let xp:=x - vx•vt t z
    (vx•b0+xp - (a7 b0 xp*h14 t z)•(vt t z+b0)) r
  have h21:Smooth (uncurry H):=by
    rw [a9];intro r c
    let x:C₃:=single c 1
    have hvx:Smooth (fun p:ℝ × C₂ =>a7 (vt p.1 p.2) x):=g4 h4 smConst
    have hxp:Smooth (fun p:ℝ × C₂ =>x - a7 (vt p.1 p.2) x•vt p.1 p.2):=smConst.sub (hvx.smul h4)
    have h24:Smooth (fun p:ℝ × C₂  =>
        (a7 (vt p.1 p.2) x•b0+(x - a7 (vt p.1 p.2) x•vt p.1 p.2)) -
        (a7 b0 (x - a7 (vt p.1 p.2) x•vt p.1 p.2)*h14 p.1 p.2)•(vt p.1 p.2+b0)) :=
      ((hvx.smul smConst).add hxp).sub (((g4 smConst hxp).mul h15).smul (h4.add smConst))
    exact (contDiff_pi.mp h24) r
  have h17:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,H t z=s9 b0 (vt t z):=fun t ht z hz=>by
    ext r c;simp only [H,s9,k2,of_apply,h16 t ht z hz]
  refine ⟨H,h21,fun t ht z hz=>by rw [h17 t ht z hz];exact w2 hb0 (h19 t ht z hz) (h13 t ht z hz),?_,?_⟩
  · intro z hz
    have h0I:=zeroInUnit
    have h22:raw 0 z=b0:=by simp [raw]
    have h25:∑ j:Fin 3,normSq (b0 j)=1:=by have:=hb0;rw [c5] at this;exact_mod_cast this
    have h26:vt 0 z=b0:=by rw [h5 0 h0I z hz,h22,h25,sqrt_one,inv_one,ofReal_one,one_smul]
    rw [h17 0 h0I z hz,h26,ci hb0]
  · intro z hz
    have h1I:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
    have h23:raw 1 z=v z:=by simp [raw]
    have h27:∑ j:Fin 3,normSq (v z j)=1:=by have:=hv_u z hz;rw [c5] at this;exact_mod_cast this
    have h28:vt 1 z=v z:=by rw [h5 1 h1I z hz,h23,h27,sqrt_one,inv_one,ofReal_one,one_smul]
    rw [h17 1 h1I z hz,h28]
lemma n2 {g:i8} (hg:c9 g) :
    ∃ γ:ℝ→ i8,Smooth γ∧(∀ t∈Icc (0:ℝ) 1,c9 (γ t))∧γ 0=1∧γ 1=g:=by
  have h19:∀ a b:ℂ,normSq a+normSq b=1 →
      ∃ γ:ℝ→ i8,Smooth γ∧(∀ t,c9 (γ t))∧γ 0=1 ∧
        γ 1=Matrix.of ![![1,0,0],![0,a,-star b],![0,b,star a]]:=by
    intro a b hab
    obtain ⟨x,hx⟩:=p2 (z:=(a,b)) hab
    let r:=x 0;let α:=x 1;let β:=x 2
    let γ:ℝ→ i8:=fun t =>
      let ct:ℂ:=(cos (t*r):ℂ)*exp (((t*α:ℝ):ℂ)*I)
      let st:ℂ:=(sin (t*r):ℂ)*exp (((t*β:ℝ):ℂ)*I)
      Matrix.of ![![1,0,0],![0,ct,-star st],![0,st,star ct]]
    refine ⟨γ,?_,?_,?_,?_⟩
    · rw [a9];intro i j
      have hct:Smooth (fun t:ℝ=>(cos (t*r):ℂ)*exp (((t*α:ℝ):ℂ)*I)) :=
        (cOR.comp (contDiff_cos.comp (smId.mul smConst))).mul
          (contDiff_exp.comp ((cOR.comp (smId.mul smConst)).mul smConst))
      have hst:Smooth (fun t:ℝ=>(sin (t*r):ℂ)*exp (((t*β:ℝ):ℂ)*I)) :=
        (cOR.comp (contDiff_sin.comp (smId.mul smConst))).mul
          (contDiff_exp.comp ((cOR.comp (smId.mul smConst)).mul smConst))
      fin_cases i <;> fin_cases j <;> simp only [γ,of_apply]
      · exact smConst
      · exact smConst
      · exact smConst
      · exact smConst
      · exact hct
      · exact (cCJ.comp hst).neg
      · exact smConst
      · exact hst
      · exact cCJ.comp hct
    · intro t;rw [c9];ext i j
      set ct:ℂ:=(cos (t*r):ℂ)*exp (((t*α:ℝ):ℂ)*I)
      set st:ℂ:=(sin (t*r):ℂ)*exp (((t*β:ℝ):ℂ)*I)
      have hcs:star ct*ct+star st*st=1:=by
        have h1:normSq ct+normSq st=1:=by
          simpa [c4,ct,st] using (i0 ![t*r,t*α,t*β]).out
        have hm:=starNorm
        rw [hm,hm,← ofReal_add,h1,ofReal_one]
      simp only [mul_apply,conjTranspose_apply,sum_univ_three,γ,of_apply,one_apply]
      fin_cases i <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
        cons_val_zero,cons_val_one,cons_val,
        reduceEq,↓reduceIte,star_zero,star_one,star_neg,star_star,
        mul_zero,zero_mul,add_zero,zero_add,mul_one] <;>
        first | rfl | (linear_combination hcs) | ring
    · ext i j;fin_cases i <;> fin_cases j <;> simp [γ]
    · have ha:(cos r:ℂ)*exp ((α:ℂ)*I)=a:=by simpa [c4,r,α] using congr_arg Prod.fst hx
      have hb:(sin r:ℂ)*exp ((β:ℂ)*I)=b:=by simpa [c4,r,β] using congr_arg Prod.snd hx
      ext i j;fin_cases i <;> fin_cases j <;> simp only [γ,of_apply,
        one_mul,ha,hb]
  let v:C₃:=fun r=>g r 0
  have h18:a7 v v=1:=by simpa [v] using b8.mp hg 0 0
  let θ0:ℝ:=if v 0=-1 then pi else 0
  let ε:ℂ:=exp ((θ0:ℂ)*I)
  have hε_eq:ε=if v 0=-1 then -1 else 1:=by
    by_cases h:v 0=-1 <;> simp [ε,θ0,h,exp_pi_mul_I]
  let b0:C₃:=fun r=>if r=0 then ε else 0
  have h15:a7 b0 b0=1:=by
    simp only [a7,sum_univ_three,b0,↓reduceIte,reduceEq,star_zero,mul_zero,add_zero,hε_eq]
    by_cases h:v 0=-1 <;> simp [h]
  have hav:1+a7 b0 v≠0:=by
    have h1:a7 b0 v=star ε*v 0:=by simp [a7,sum_univ_three,b0]
    rw [h1,hε_eq];by_cases h:v 0=-1
    · simp [h]
    · simp only [h,↓reduceIte,star_one,one_mul];intro h0;exact h (eq_neg_of_add_eq_zero_right h0)
  obtain ⟨H1,hH1_sm,hH1_u,hH1_0,hH1_1⟩:=q4 h15 (v:=fun _=>v) smConst (fun _ _=>h18) (fun _ _=>hav)
  let z0:C₂:=(1,0)
  have hz0:z0∈S3:=by simp [S3,z0]
  let γ1:ℝ→ i8:=fun t=>(H1 t z0)ᴴ
  have hγ1_sm:Smooth γ1:=by
    rw [a9];intro r c;exact cCJ.comp ((a9.mp hH1_sm c r).comp (smId.prodMk smConst))
  have hγ1_u:∀ t∈Icc (0:ℝ) 1,c9 (γ1 t):=fun t ht=>g7 (hH1_u t ht z0 hz0)
  let γ2:ℝ→ i8:=fun t=>diagonal ![exp (((t*θ0:ℝ):ℂ)*I),1,1]
  have hγ2_sm:Smooth γ2:=by
    rw [a9];intro r c;fin_cases r <;> fin_cases c <;> simp only [γ2,diagonal_apply,↓reduceIte]
    all_goals first | exact smConst | exact contDiff_exp.comp ((cOR.comp (smId.mul smConst)).mul smConst)
  have hγ2_u:∀ t,c9 (γ2 t):=fun t=>by
    rw [c9];ext i j;simp only [mul_apply,conjTranspose_apply,γ2,diagonal_apply,one_apply,sum_univ_three]
    have he:star (exp (((t*θ0:ℝ):ℂ)*I))*exp (((t*θ0:ℝ):ℂ)*I)=1:=by
      rw [mul_comm,star_def,mul_conj,← sq_norm,norm_exp_ofReal_mul_I,one_pow,ofReal_one]
    simp only [star_def,ofReal_mul] at he
    fin_cases i <;> fin_cases j <;> simp [he]
  set h:i8:=(γ1 1*γ2 1)ᴴ*g
  have h10:c9 h:=d9 (g7 (d9 (hγ1_u 1 ⟨zero_le_one,le_rfl⟩) (hγ2_u 1))) hg
  have h3:∀ r:Fin 3,h r 0=if r=0 then 1 else 0:=by
    have h20:h.mulVec (single 0 1)=single 0 1:=by
      have h1:(γ2 1)ᴴ.mulVec ((H1 1 z0).mulVec v)=single 0 1:=by
        rw [hH1_1 z0 hz0,l6,w8 h15 h18 hav]
        have he:star ε*ε=1:=by rw [hε_eq];by_cases h':v 0=-1 <;> simp [h']
        simp only [star_def] at he
        ext r;fin_cases r <;> simp [γ2,b0,ε,mulVec,dotProduct,he]
      have hgv:g.mulVec (single 0 1)=v:=by ext r;simp [v,mulVec,dotProduct,single_apply]
      rw [show h=(γ2 1)ᴴ*H1 1 z0*g by simp [h,γ1,Matrix.conjTranspose_mul],
        ← mulVec_mulVec,← mulVec_mulVec,hgv,h1]
    intro r;have hr:=congr_fun h20 r;simpa [mulVec,dotProduct,single_apply] using hr
  have h2:∀ c:Fin 3,h 0 c=if c=0 then 1 else 0:=fun c=>by
    by_cases hc:c=0
    · subst hc;exact h3 0
    · have h0c:=b8.mp h10 0 c
      simp only [a7,sum_univ_three,h3,↓reduceIte,reduceEq,star_one,star_zero,one_mul,zero_mul,add_zero,Ne.symm hc] at h0c
      simpa [hc] using h0c
  set a:ℂ:=h 1 1;set b:ℂ:=h 2 1;set c:ℂ:=h 1 2;set d:ℂ:=h 2 2
  have hab:normSq a+normSq b=1:=by
    have h11:=b8.mp h10 1 1
    simp only [a7,sum_univ_three,h2 1,reduceEq,↓reduceIte,star_zero,zero_mul,zero_add] at h11
    have hm:=starNorm
    change star a*a+star b*b=1 at h11;rw [hm,hm,← ofReal_add] at h11;exact_mod_cast h11
  have h16:‖a*d - b*c‖=1:=by
    have hcd:star c*c+star d*d=1:=by
      have h22:=b8.mp h10 2 2
      simp only [a7,sum_univ_three,h2 2,reduceEq,↓reduceIte,star_zero,zero_mul,zero_add] at h22;exact h22
    have hor:star a*c+star b*d=0:=by
      have h12:=b8.mp h10 1 2
      simp only [a7,sum_univ_three,h2 1,h2 2,reduceEq,↓reduceIte,star_zero,zero_mul,zero_add] at h12;exact h12
    have hab':star a*a+star b*b=1:=by
      have hm:=starNorm
      rw [hm,hm,← ofReal_add,hab,ofReal_one]
    have hns:(normSq (a*d - b*c):ℂ)=1:=by
      rw [← mul_conj,← star_def]
      simp only [star_sub,star_mul']
      linear_combination (star c*c+star d*d)*hab'+hcd - (star c*a+star d*b)*hor
    have hR:normSq (a*d - b*c)=1:=by exact_mod_cast hns
    have hsq:‖a*d - b*c‖^2=1:=by rw [sq_norm,hR]
    nlinarith [norm_nonneg (a*d - b*c)]
  set h4:ℂ:=a*d - b*c
  have h6:h4=a*d - b*c:=rfl
  have h14:exp ((arg h4:ℂ)*I)=h4:=by
    have:=norm_mul_exp_arg_mul_I h4;rw [h16,ofReal_one,one_mul] at this;exact this
  have h13:c=-star b*h4∧d=star a*h4:=by
    have hab':star a*a+star b*b=1:=by
      have hm:=starNorm
      rw [hm,hm,← ofReal_add,hab,ofReal_one]
    have hor:star a*c+star b*d=0:=by
      have h12:=b8.mp h10 1 2
      simp only [a7,sum_univ_three,h2 1,h2 2,reduceEq,↓reduceIte,star_zero,zero_mul,zero_add] at h12;exact h12
    exact ⟨by linear_combination -c*hab'+a*hor+star b*h6,
           by linear_combination -d*hab'+b*hor - star a*h6⟩
  obtain ⟨γ3,hγ3_sm,hγ3_u,hγ3_0,hγ3_1⟩:=h19 a b hab
  let γ4:ℝ→ i8:=fun t=>diagonal ![1,1,exp (((t*arg h4:ℝ):ℂ)*I)]
  have hγ4_sm:Smooth γ4:=by
    rw [a9];intro r c;fin_cases r <;> fin_cases c <;> simp only [γ4,diagonal_apply,↓reduceIte]
    all_goals first | exact smConst | exact contDiff_exp.comp ((cOR.comp (smId.mul smConst)).mul smConst)
  have hγ4_u:∀ t,c9 (γ4 t):=fun t=>by
    rw [c9];ext i j;simp only [mul_apply,conjTranspose_apply,γ4,diagonal_apply,one_apply,sum_univ_three]
    have he:star (exp (((t*arg h4:ℝ):ℂ)*I))*exp (((t*arg h4:ℝ):ℂ)*I)=1:=by
      rw [mul_comm,star_def,mul_conj,← sq_norm,norm_exp_ofReal_mul_I,one_pow,ofReal_one]
    simp only [star_def,ofReal_mul] at he
    fin_cases i <;> fin_cases j <;> simp [he]
  have h17:γ3 1*γ4 1=h:=by
    ext r j;simp only [mul_apply,hγ3_1,γ4,of_apply,diagonal_apply,sum_univ_three,one_mul,h14]
    fin_cases r <;> fin_cases j <;> simp [h3,h2,a,b,c,d,h13.1,h13.2]
  let γ:ℝ→ i8:=fun t=>γ1 t*γ2 t*γ3 t*γ4 t
  have h5:∀ {A B:ℝ→ i8},Smooth A→ Smooth B→ Smooth (fun t=>A t*B t):=fun hA hB=>by
    rw [a9];intro r c;simp only [mul_apply]
    exact ContDiff.sum fun m _=>(a9.mp hA r m).mul (a9.mp hB m c)
  refine ⟨γ,h5 (h5 (h5 hγ1_sm hγ2_sm) hγ3_sm) hγ4_sm,
    fun t ht=>d9 (d9 (d9 (hγ1_u t ht) (hγ2_u t)) (hγ3_u t)) (hγ4_u t),?_,?_⟩
  · ext i j;fin_cases i <;> fin_cases j <;> simp [γ,γ1,γ2,γ4,hH1_0 z0 hz0,hγ3_0]
  · simp only [γ,Matrix.mul_assoc,h17,h]
    have h21:c9 (γ1 1*γ2 1):=d9 (hγ1_u 1 ⟨zero_le_one,le_rfl⟩) (hγ2_u 1)
    rw [← Matrix.mul_assoc (γ1 1) (γ2 1) _,← Matrix.mul_assoc (γ1 1*γ2 1) _ g,j5 h21,Matrix.one_mul]
lemma t6 {F:OctonionFlag} (hF:IsOctonionFlag F) {s:Fin 3→ Octonion}
    (hs:∀ i:Fin 3,dot (s i) (s i)=1∧(Matrix.of (F.2 i)).mulVec (s i)=s i) :
    (∀ i:Fin 3,s i 0=0∧dot F.1 (s i)=0) ∧
    (∀ i j:Fin 3,i≠j →
      dot (s i) (s j)=0∧dot (s i) (octMul F.1 (s j))=0 ∧
      dot (octMul F.1 (s i)) (s j)=0∧dot (octMul F.1 (s i)) (octMul F.1 (s j))=0) ∧
    (∀ i:Fin 3,
      dot (s i) (s i)=1∧dot (octMul F.1 (s i)) (octMul F.1 (s i))=1 ∧
      dot (s i) (octMul F.1 (s i))=0∧dot (octMul F.1 (s i)) (s i)=0):=by
  have hu0:F.1 0=0:=j0 hF
  have hu1:dot F.1 F.1=1:=j2 hF
  have h12:∀ i:Fin 3,s i 0=0∧dot F.1 (s i)=0:=fun i=>by
    have hin:=(hs i).2
    have hQ:(ay F.1).mulVec (s i)=s i:=by
      have hQP:ay F.1*Matrix.of (F.2 i)=Matrix.of (F.2 i):=by
        simp only [← co hF,Matrix.sum_mul,s7 hF,sum_ite_eq',mem_univ,↓reduceIte]
      rw [← hin,mulVec_mulVec,hQP]
    have h0:(ay F.1).mulVec (s i) 0=0:=by
      simp only [ay,mulVec,dotProduct,Matrix.sub_apply,one_apply,
        vecMulVec_apply,coordinateAxis,hu0,zero_mul,sub_zero,↓reduceIte,one_mul]
      refine sum_eq_zero fun k _=>?_;by_cases hk:k=0 <;> simp [hk,Ne.symm]
    have h13:dot F.1 ((ay F.1).mulVec (s i))=0:=by
      simp only [dot,ay,mulVec,dotProduct,Matrix.sub_apply,one_apply,vecMulVec_apply,coordinateAxis]
      have h1:∑ r:Fin 8,F.1 r*∑ k:Fin 8,(((if r=k then (1:ℝ) else 0) -
          (if r=0 then 1 else 0)*(if k=0 then 1 else 0)) - F.1 r*F.1 k)*s i k =
          dot F.1 (s i) - F.1 0*s i 0 - dot F.1 F.1*dot F.1 (s i):=by
        simp_rw [sub_mul,sum_sub_distrib,mul_sub,sum_sub_distrib]
        congr 1
        · congr 1
          · simp only [dot];refine sum_congr rfl fun r _=>?_
            rw [sum_eq_single r];· simp
            · intro k _ hkr;simp [Ne.symm hkr]
            · intro h';exact absurd (mem_univ r) h'
          · rw [sum_eq_single (0:Fin 8)]
            · rw [sum_eq_single (0:Fin 8)];· simp
              · intro k _ hk;simp [hk]
              · intro h';exact absurd (mem_univ 0) h'
            · intro r _ hr;simp [hr]
            · intro h';exact absurd (mem_univ 0) h'
        · simp only [dot];rw [sum_mul];refine sum_congr rfl fun r _=>?_
          rw [mul_sum,mul_sum];exact sum_congr rfl fun k _=>by ring
      rw [h1,hu0,hu1];ring
    exact ⟨by rw [← hQ];exact h0,by rw [← hQ];exact h13⟩
  have h6:∀ i j:Fin 3,i≠j →
      dot (s i) (s j)=0∧dot (s i) (octMul F.1 (s j))=0 ∧
      dot (octMul F.1 (s i)) (s j)=0∧dot (octMul F.1 (s i)) (octMul F.1 (s j))=0:=fun i j hij=>by
    have h10:Matrix.of (F.2 i)*Matrix.of (F.2 j)=0:=by simpa [hij] using s7 hF i j
    have h14:∀ w,(Matrix.of (F.2 j)).mulVec w=w→ (Matrix.of (F.2 i)).mulVec w=0:=fun w hw=>by
      rw [← hw,mulVec_mulVec,h10,zero_mulVec]
    have h5:∀ m:Fin 3,(Matrix.of (F.2 m)).mulVec (octMul F.1 (s m))=octMul F.1 (s m):=fun m=>by
      have h1:(Matrix.of (F.2 m)*i6 F.1).mulVec (s m)=(i6 F.1*Matrix.of (F.2 m)).mulVec (s m):=by
        rw [o0 hF m]
      rw [← mulVec_mulVec,← mulVec_mulVec,(hs m).2] at h1
      simpa [k6] using h1
    have h4:∀ w₁ w₂,(Matrix.of (F.2 i)).mulVec w₁=w₁→ (Matrix.of (F.2 j)).mulVec w₂=w₂→ dot w₁ w₂=0:=fun w₁ w₂ hw1 hw2=>by
      have h1:dot w₁ w₂=dot w₁ ((Matrix.of (F.2 i)).mulVec w₂):=by
        conv_lhs=>rw [← hw1]
        simp only [dot,mulVec,dotProduct,sum_mul,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun r _=>sum_congr rfl fun c _=>by
          simp only [of_apply];rw [y6 hF i c r];ring
      rw [h1,h14 w₂ hw2];simp [dot]
    exact ⟨h4 _ _ (hs i).2 (hs j).2,h4 _ _ (hs i).2 (h5 j),
      h4 _ _ (h5 i) (hs j).2,h4 _ _ (h5 i) (h5 j)⟩
  have h11:∀ i:Fin 3,
      dot (s i) (s i)=1∧dot (octMul F.1 (s i)) (octMul F.1 (s i))=1 ∧
      dot (s i) (octMul F.1 (s i))=0∧dot (octMul F.1 (s i)) (s i)=0:=fun i=>by
    have h1:=(hs i).1
    have h2:dot (octMul F.1 (s i)) (octMul F.1 (s i))=1:=by rw [j1 _ _ hu0,hu1,h1,mul_one]
    have h3:dot (s i) (octMul F.1 (s i))=0:=by
      have:=c7 F.1 (s i) (s i) hu0;rw [d4] at this;linarith
    exact ⟨h1,h2,h3,by rw [d4,h3]⟩
  exact ⟨h12,h6,h11⟩
lemma aj :
    ∃ γ:ℝ→ p9,Smooth γ∧(∀ t:ℝ,e6 (γ t))∧γ 0=1∧γ 1=ch:=by
  obtain ⟨γ3,hγ3_sm,hγ3_u,hγ3_0,hγ3_1⟩:=n2 k5
  let emb:i8→ p9:=fun M=>Matrix.of fun r c =>
    if hr:r.val< 3 then if hc:c.val< 3 then M ⟨r.val,hr⟩ ⟨c.val,hc⟩ else 0
    else if c=3 then 1 else 0
  let γ:ℝ→ p9:=fun t=>emb (γ3 (e7 0 1 t))
  refine ⟨γ,?_,?_,?_,?_⟩
  · rw [Smooth,k3];intro r c
    simp only [γ,emb,of_apply]
    split_ifs
    · exact (a9.mp hγ3_sm _ _).comp (f4 0 1)
    · exact smConst
    · exact smConst
    · exact smConst
  · intro t i j
    have hu:=b8.mp (hγ3_u (e7 0 1 t) ⟨j9 _ _ _,j8 _ _ _⟩)
    by_cases hi:i.val< 3 <;> by_cases hj:j.val< 3
    · have h:=hu ⟨i.val,hi⟩ ⟨j.val,hj⟩
      simp only [γ,emb,of_apply,sum_univ_four,hi,hj,↓reduceDIte,
        val_zero,val_one,val_two,show ¬ ((3:Fin 4).val< 3) by decide,
        show j≠3 by omega,↓reduceIte,Nat.reduceLT]
      simpa [a7,sum_univ_three,Fin.ext_iff] using h
    · have hj3:j=3:=by omega
      simp [γ,emb,sum_univ_four,hj3,show i≠3 by omega]
    · have hi3:i=3:=by omega
      have hj3:j≠3:=by omega
      simp [γ,emb,sum_univ_four,hj,hi3,hj3,Ne.symm hj3]
    · have hi3:i=3:=by omega
      have hj3:j=3:=by omega
      simp [γ,emb,sum_univ_four,hi3,hj3]
  · ext r c
    have h0:e7 0 1 0=0:=e4 zero_lt_one le_rfl
    fin_cases r <;> fin_cases c <;> simp [γ,emb,h0,hγ3_0]
  · ext r c
    have h1:e7 0 1 1=1:=e3 zero_lt_one le_rfl
    fin_cases r <;> fin_cases c <;> simp [γ,emb,h1,hγ3_1,ch,o6]
lemma t7 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ (k:ℤ) (Fh:ℝ→ C₂ → OctonionFlag) (t:Fin 3→ C₂ → Octonion)
      (sTilde:Fin 3→ ℝ→ C₂ → Octonion),
      Smooth (uncurry Fh) ∧
      (∀ (h:ℝ) (z:C₂),z∈S3→ IsOctonionFlag (Fh h z)) ∧
      (∀ z∈S3,Fh 0 (ω3*z.1,ω3*z.2)=permuteTarget (Fh 0 z) p5) ∧
      (∀ z∈S3,∀ α:ℝ,
        Fh 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=Fh 1 z) ∧
      (∀ i:Fin 3,Smooth (uncurry (sTilde i))) ∧
      (∀ i:Fin 3,∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
        dot (sTilde i h z) (sTilde i h z)=1∧(Matrix.of ((Fh h z).2 i)).mulVec (sTilde i h z)=sTilde i h z) ∧
      (∀ i:Fin 3,∀ z∈S3,sTilde i 1 z=t i z) ∧
      (∀ i:Fin 3,∀ z∈S3,∀ α:ℝ,
        t i (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          f5 (exp (((((match i with | 0=>-(2*k) | 1=>k | 2=>k:ℤ):ℝ)*α:ℝ):ℂ)*I))
            (Fh 1 z).1 (t i z)):=by
  obtain ⟨γ,hγ_sm,hγ_u,hγ_0,hγ_1⟩:=aj
  let H:ℝ→ C₂ → p9:=fun h z=>e8 (p6 h z)*γ (1 - h)
  have h14:Smooth (uncurry H):=by
    have h12:Smooth (fun p:ℝ × C₂ =>e8 (p6 p.1 p.2)) :=
      u4.comp al
    rw [Smooth,k3];intro r c;simp only [uncurry,H,mul_apply]
    exact ContDiff.sum fun k _ =>
      (k3.mp h12 r k).mul ((k3.mp hγ_sm k c).comp (smConst.sub smFst))
  have h15:∀ (h:ℝ) (z:C₂),z∈S3→ e6 (H h z):=fun h z hz =>
    bj (i2 (cf h hz)) (hγ_u (1 - h))
  let Fh:ℝ→ C₂ → OctonionFlag:=fun h z=>f (H h z)
  have h10:Smooth (uncurry Fh):=hf.comp h14
  have h0:∀ (h:ℝ) (z:C₂),z∈S3→ IsOctonionFlag (Fh h z):=fun h z hz=>hf_flag _ (h15 h z hz)
  let PH:Fin 3→ ℝ→ C₂ → bl:=fun i h z=>Matrix.of ((Fh h z).2 i)
  have h13:∀ i:Fin 3,Smooth (uncurry (PH i)):=fun i=>by
    rw [Smooth,m9];intro r c
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 8=>ℝ) c).contDiff.comp
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 8=>Fin 8→ ℝ) r).contDiff.comp
        ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>Fin 8→ Fin 8→ ℝ) i).contDiff.comp
          (smSnd.comp h10)))
  have h1:∀ z∈S3,H 1 z=e8 (h8 z):=fun z hz=>by
    simp only [H,bx hz,sub_self,hγ_0,Matrix.mul_one]
  have h3:∀ z∈S3,Fh 0 (ω3*z.1,ω3*z.2)=permuteTarget (Fh 0 z) p5:=by
    intro z hz
    have h2:(ω3*z.1,ω3*z.2)∈S3:=by
      have hn:normSq ω3=1:=by rw [← sq_norm,ω3_norm,one_pow]
      simpa [S3,normSq_mul,hn] using hz.out
    have hH0:H 0 (ω3*z.1,ω3*z.2)=fun r c=>(H 0 z) r (m0 p5 c):=by
      simp only [H,ad h2,ad hz,sub_zero,hγ_1,
        m6,← ω3_sq_eq_star,Matrix.mul_assoc,bo]
      ext r c;simp only [mul_apply,of_apply]
    have h16:=hf_perm (H 0 z) (h15 0 z hz) p5
    simpa only [Fh,hH0] using h16
  have h11:∀ (z:C₂),z∈S3→ ∀ α:ℝ,
      Fh 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=Fh 1 z:=by
    intro z hz α
    have h2:(exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)∈S3:=by
      have hn:normSq (exp ((α:ℂ)*I))=1:=by
        rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      simpa [S3,normSq_mul,hn] using hz.out
    simp only [Fh,h1 _ h2,h1 z hz,y9,m6]
    exact hf_diag _ (i2 (o1 hz)) _ (fun j=>by fin_cases j <;> simp [norm_exp_ofReal_mul_I])
  obtain ⟨k,t,ht_sm,ht_prop,ht_S1⟩:=r8 hf hf_flag hf_diag hf_perm
  have h4:∀ i:Fin 3,∃ sT:ℝ→ C₂ → Octonion,
      Smooth (uncurry sT) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,dot (sT h z) (sT h z)=1∧(PH i h z).mulVec (sT h z)=sT h z) ∧
      (∀ z∈S3,sT 1 z=t i z):=fun i=>by
    have h6:Smooth (uncurry fun τ z=>PH i (1 - τ) z):=by
      have heq:(uncurry fun τ z=>PH i (1 - τ) z) =
          uncurry (PH i)∘fun p:ℝ × C₂ =>(1 - p.1,p.2):=rfl
      rw [heq];exact (h13 i).comp ((smConst.sub smFst).prodMk smSnd)
    obtain ⟨sRaw,hsRaw_sm,hsRaw_u,hsRaw_in,hsRaw_0,_⟩ :=
      m3 (E:=C₂) (T:=1) zero_lt_one j4
        (P:=fun τ z=>PH i (1 - τ) z)
        h6
        (fun τ _ z hz=>by ext r c;exact y6 (h0 (1 - τ) z hz) i c r)
        (fun τ _ z hz=>by simpa [PH] using s7 (h0 (1 - τ) z hz) i i)
        (ht_sm i) (fun z hz=>(ht_prop i z hz).1)
        (fun z hz=>by simpa [PH,Fh,h1 z hz] using (ht_prop i z hz).2)
        (G:=id) (fun _ _=>rfl) (fun _=>rfl)
    have h5:Smooth (uncurry fun h z=>sRaw (1 - h) z):=by
      have heq:(uncurry fun h z=>sRaw (1 - h) z) =
          uncurry sRaw∘fun p:ℝ × C₂ =>(1 - p.1,p.2):=rfl
      rw [heq];exact hsRaw_sm.comp ((smConst.sub smFst).prodMk smSnd)
    refine ⟨fun h z=>sRaw (1 - h) z,h5,fun h hh z hz=>?_,fun z hz=>by simpa using hsRaw_0 z hz⟩
    have hτI:1 - h∈Icc (-1:ℝ) (1+1):=⟨by linarith [hh.2],by linarith [hh.1]⟩
    refine ⟨hsRaw_u (1 - h) hτI z hz,?_⟩
    simpa [sub_sub_cancel] using hsRaw_in (1 - h) hτI z hz
  choose sTilde hsT_sm hsT_prop hsT_1 using h4
  refine ⟨k,Fh,t,sTilde,h10,h0,h3,h11,hsT_sm,hsT_prop,hsT_1,fun i z hz α=>?_⟩
  have h17:(f (e8 (h8 z))).1=(Fh 1 z).1:=by simp only [Fh,h1 z hz]
  simpa only [h17] using ht_S1 i z hz α
lemma r7 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ (k:ℤ) (uH:ℝ→ C₂ → Octonion) (s:Fin 3→ ℝ→ C₂ → Octonion),
      Smooth (uncurry uH) ∧
      (∀ i:Fin 3,Smooth (uncurry (s i))) ∧
      (∀ h:ℝ,∀ z∈S3,uH h z 0=0∧dot (uH h z) (uH h z)=1) ∧
      (∀ z∈S3,uH 0 (ω3*z.1,ω3*z.2)=uH 0 z ∧
        s 0 0 (ω3*z.1,ω3*z.2)=s 1 0 z∧s 1 0 (ω3*z.1,ω3*z.2)=s 2 0 z∧s 2 0 (ω3*z.1,ω3*z.2)=s 0 0 z) ∧
      (∀ z∈S3,∀ α:ℝ,
        uH 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=uH 1 z) ∧
      (∀ (i:Fin 3) (z:C₂),z∈S3→ ∀ α:ℝ,
        s i 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          f5 (exp (((match i with | 0=>-(2*k) | 1=>k | 2=>k:ℤ):ℂ)*(α:ℂ)*I))
            (uH 1 z) (s i 1 z)) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i:Fin 3,
        s i h z 0=0∧dot (uH h z) (s i h z)=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i j:Fin 3,i≠j →
        dot (s i h z) (s j h z)=0∧dot (s i h z) (octMul (uH h z) (s j h z))=0 ∧
        dot (octMul (uH h z) (s i h z)) (s j h z)=0∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s j h z))=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i:Fin 3,
        dot (s i h z) (s i h z)=1∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s i h z))=1 ∧
        dot (s i h z) (octMul (uH h z) (s i h z))=0∧dot (octMul (uH h z) (s i h z)) (s i h z)=0):=by
  obtain ⟨k,Fh,t,sTilde,hFh_sm,hFh_flag,hFh_0_rot3,hFh_1_S1,hsT_sm,hsT_prop,hsT_1,ht_S1⟩ :=
    t7 hf hf_flag hf_diag hf_perm
  let uH:ℝ→ C₂ → Octonion:=fun h z=>(Fh h z).1
  let PH:Fin 3→ ℝ→ C₂ → bl:=fun i h z=>Matrix.of ((Fh h z).2 i)
  have h12:Smooth (uncurry uH):=smFst.comp hFh_sm
  let h0:C₂ → C₂ :=fun z=>(ω3*z.1,ω3*z.2)
  have h6:Smooth h0:=(smConst.mul smFst).prodMk (smConst.mul smSnd)
  have h2:∀ z∈S3,h0 z∈S3:=fun z hz=>by
    have hn:normSq ω3=1:=by rw [← sq_norm,ω3_norm,one_pow]
    simpa [S3,h0,normSq_mul,hn] using hz.out
  have h13:∀ z:C₂,h0 (h0 (h0 z))=z:=fun z=>by
    simp only [h0,← mul_assoc,show ω3*(ω3*ω3)=ω3^3 by ring,ω3_cube,one_mul]
  have h14:∀ z∈S3,uH 0 (h0 z)=uH 0 z:=fun z hz=>by
    have h:=congr_arg Prod.fst (hFh_0_rot3 z hz)
    simpa [uH,permuteTarget,ce] using h
  have h3:∀ (i:Fin 3) (z:C₂),z∈S3→ PH i 0 (h0 z)=PH (p5.symm i) 0 z:=fun i z hz=>by
    have h:=congr_arg (fun F=>Matrix.of (F.2 i)) (hFh_0_rot3 z hz)
    simpa [PH,permuteTarget] using h
  have h4:∀ (z:C₂),z∈S3→ ∀ (i:Fin 3) (v w:Octonion),
      dot v v=1→ (PH i 0 z).mulVec v=v→ dot w w=1→ (PH i 0 z).mulVec w=w →
      let lam:ℂ:=⟨dot v w,dot (octMul (uH 0 z) v) w⟩
      ‖lam‖=1∧lam.re•v+lam.im•octMul (uH 0 z) v=w:=by
    intro z hz i v w hv1 hvin hw1 hwin
    have h29:=n9 (hFh_flag 0 z hz) i v hv1 hvin
    have h22:(dot v w)•v+(dot (octMul (uH 0 z) v) w)•octMul (uH 0 z) v=w:=by
      ext r
      have hr:=congr_fun hwin r
      simp only [PH,mulVec,dotProduct,of_apply,h29] at hr
      rw [← hr];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,uH]
      have h34:∑ c:Fin 8,(v r*v c+octMul (Fh 0 z).1 v r*octMul (Fh 0 z).1 v c)*w c =
          v r*dot v w+octMul (Fh 0 z).1 v r*dot (octMul (Fh 0 z).1 v) w:=by
        simp only [dot,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun c _=>by ring
      rw [h34];ring
    have hu0:=j0 (hFh_flag 0 z hz)
    have hu1:=j2 (hFh_flag 0 z hz)
    have h35:dot (octMul (uH 0 z) v) (octMul (uH 0 z) v)=1:=by rw [j1 _ _ hu0,hu1,hv1,mul_one]
    have h36:dot v (octMul (uH 0 z) v)=0:=by
      have:=c7 (uH 0 z) v v hu0;rw [d4] at this;linarith
    have hsq:dot v w^2+dot (octMul (uH 0 z) v) w^2=1:=by
      have h:=hw1;rw [← h22,e9,c6,c6,
        d8,b9,d8,b9,
        d8,b9,d8,b9,
        d4 (octMul _ _) v,hv1,h35,h36] at h
      nlinarith
    refine ⟨?_,h22⟩
    have h37:normSq ⟨dot v w,dot (octMul (uH 0 z) v) w⟩=1:=by simp only [normSq_apply];linarith
    have hn:‖(⟨dot v w,dot (octMul (uH 0 z) v) w⟩:ℂ)‖^2=1:=by rw [sq_norm,h37]
    nlinarith [norm_nonneg (⟨dot v w,dot (octMul (uH 0 z) v) w⟩:ℂ)]
  let g1:C₂ → ℂ:=fun z=>⟨dot (sTilde 1 0 z) (sTilde 0 0 (h0 z)),
    dot (octMul (uH 0 z) (sTilde 1 0 z)) (sTilde 0 0 (h0 z))⟩
  let g2:C₂ → ℂ:=fun z=>⟨dot (sTilde 2 0 z) (sTilde 0 0 (h0 (h0 z))),
    dot (octMul (uH 0 z) (sTilde 2 0 z)) (sTilde 0 0 (h0 (h0 z)))⟩
  have h16:Smooth (fun z=>uH 0 z):=h12.comp (smConst.prodMk smId)
  have h5:∀ i:Fin 3,Smooth (fun z=>sTilde i 0 z):=fun i=>(hsT_sm i).comp (smConst.prodMk smId)
  have h27:Smooth g1:=by
    have hs1:=h5 1;have h30:=(h5 0).comp h6;have h38:=h7 h16 hs1
    have hre:Smooth (fun z=>dot (sTilde 1 0 z) (sTilde 0 0 (h0 z))):=by
      simp only [dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp hs1) k).mul ((contDiff_pi.mp h30) k)
    have him:Smooth (fun z=>dot (octMul (uH 0 z) (sTilde 1 0 z)) (sTilde 0 0 (h0 z))):=by
      simp only [dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp h38) k).mul ((contDiff_pi.mp h30) k)
    have heq:g1=fun z=>ofRealCLM (dot (sTilde 1 0 z) (sTilde 0 0 (h0 z))) +
        ofRealCLM (dot (octMul (uH 0 z) (sTilde 1 0 z)) (sTilde 0 0 (h0 z)))*I:=by
      ext z;apply Complex.ext <;> simp [g1]
    rw [heq];exact (cOR.comp hre).add ((cOR.comp him).mul smConst)
  have h28:Smooth g2:=by
    have hs2:=h5 2;have h23:=(h5 0).comp (h6.comp h6);have h39:=h7 h16 hs2
    have hre:Smooth (fun z=>dot (sTilde 2 0 z) (sTilde 0 0 (h0 (h0 z)))):=by
      simp only [dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp hs2) k).mul ((contDiff_pi.mp h23) k)
    have him:Smooth (fun z=>dot (octMul (uH 0 z) (sTilde 2 0 z)) (sTilde 0 0 (h0 (h0 z)))):=by
      simp only [dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp h39) k).mul ((contDiff_pi.mp h23) k)
    have heq:g2=fun z=>ofRealCLM (dot (sTilde 2 0 z) (sTilde 0 0 (h0 (h0 z)))) +
        ofRealCLM (dot (octMul (uH 0 z) (sTilde 2 0 z)) (sTilde 0 0 (h0 (h0 z))))*I:=by
      ext z;apply Complex.ext <;> simp [g2]
    rw [heq];exact (cOR.comp hre).add ((cOR.comp him).mul smConst)
  have h24:p5.symm 0=1:=by decide
  have h31:p5.symm 1=2:=by decide
  have h25:∀ z∈S3,‖g1 z‖=1 ∧
      (g1 z).re•sTilde 1 0 z+(g1 z).im•octMul (uH 0 z) (sTilde 1 0 z)=sTilde 0 0 (h0 z):=fun z hz=>by
    have h0I:=zeroInUnit
    have hP1:PH 0 0 (h0 z)=PH 1 0 z:=by rw [h3 0 z hz,h24]
    exact h4 z hz 1 (sTilde 1 0 z) (sTilde 0 0 (h0 z))
      (hsT_prop 1 0 h0I z hz).1 (hsT_prop 1 0 h0I z hz).2
      (hsT_prop 0 0 h0I (h0 z) (h2 z hz)).1
      (by rw [← hP1];exact (hsT_prop 0 0 h0I (h0 z) (h2 z hz)).2)
  have h26:∀ z∈S3,‖g2 z‖=1 ∧
      (g2 z).re•sTilde 2 0 z+(g2 z).im•octMul (uH 0 z) (sTilde 2 0 z)=sTilde 0 0 (h0 (h0 z)):=fun z hz=>by
    have h0I:=zeroInUnit
    have hP2:PH 0 0 (h0 (h0 z))=PH 2 0 z:=by
      rw [h3 0 (h0 z) (h2 z hz),h24,h3 1 z hz,h31]
    exact h4 z hz 2 (sTilde 2 0 z) (sTilde 0 0 (h0 (h0 z)))
      (hsT_prop 2 0 h0I z hz).1 (hsT_prop 2 0 h0I z hz).2
      (hsT_prop 0 0 h0I (h0 (h0 z)) (h2 _ (h2 z hz))).1
      (by rw [← hP2];exact (hsT_prop 0 0 h0I (h0 (h0 z)) (h2 _ (h2 z hz))).2)
  obtain ⟨Θ1,hΘ1_sm,hΘ1_eq⟩:=n3 h27 (fun z hz=>(h25 z hz).1)
  obtain ⟨Θ2,hΘ2_sm,hΘ2_eq⟩:=n3 h28 (fun z hz=>(h26 z hz).1)
  let s:Fin 3→ ℝ→ C₂ → Octonion:=fun i h z =>
    match i with
    | 0=>sTilde 0 h z
    | 1=>cos ((1 - h)*Θ1 z)•sTilde 1 h z+sin ((1 - h)*Θ1 z)•octMul (uH h z) (sTilde 1 h z)
    | 2=>cos ((1 - h)*Θ2 z)•sTilde 2 h z+sin ((1 - h)*Θ2 z)•octMul (uH h z) (sTilde 2 h z)
  have h32:∀ i:Fin 3,Smooth (uncurry (s i)):=fun i=>by
    match i with
    | 0=>exact hsT_sm 0
    | 1 =>
      have ha:Smooth (fun p:ℝ × C₂ =>(1 - p.1)*Θ1 p.2):=(smConst.sub smFst).mul (hΘ1_sm.comp smSnd)
      exact ((contDiff_cos.comp ha).smul (hsT_sm 1)).add ((contDiff_sin.comp ha).smul (h7 h12 (hsT_sm 1)))
    | 2 =>
      have ha:Smooth (fun p:ℝ × C₂ =>(1 - p.1)*Θ2 p.2):=(smConst.sub smFst).mul (hΘ2_sm.comp smSnd)
      exact ((contDiff_cos.comp ha).smul (hsT_sm 2)).add ((contDiff_sin.comp ha).smul (h7 h12 (hsT_sm 2)))
  have h17:∀ (i:Fin 3) (z:C₂),z∈S3→ s i 1 z=t i z:=fun i z hz=>by
    match i with
    | 0=>exact hsT_1 0 z hz
    | 1=>simp only [s,sub_self,zero_mul,cos_zero,sin_zero,one_smul,zero_smul,add_zero,hsT_1 1 z hz]
    | 2=>simp only [s,sub_self,zero_mul,cos_zero,sin_zero,one_smul,zero_smul,add_zero,hsT_1 2 z hz]
  have h21:∀ (i:Fin 3) (h:ℝ),h∈Icc (0:ℝ) 1→ ∀ z∈S3,
      dot (s i h z) (s i h z)=1∧(PH i h z).mulVec (s i h z)=s i h z:=by
    have h11:∀ (i:Fin 3) (h:ℝ),h∈Icc (0:ℝ) 1→ ∀ z∈S3,∀ ang:ℝ,
        let w:=cos ang•sTilde i h z+sin ang•octMul (uH h z) (sTilde i h z)
        dot w w=1∧(PH i h z).mulVec w=w:=by
      intro i h hh z hz ang
      have ⟨hsu,hsin⟩:=hsT_prop i h hh z hz
      have hu0:=j0 (hFh_flag h z hz);have hu1:=j2 (hFh_flag h z hz)
      have h40:dot (octMul (uH h z) (sTilde i h z)) (octMul (uH h z) (sTilde i h z))=1:=by
        rw [j1 _ _ hu0,hu1,hsu,mul_one]
      have h41:dot (sTilde i h z) (octMul (uH h z) (sTilde i h z))=0:=by
        have:=c7 (uH h z) (sTilde i h z) (sTilde i h z) hu0;rw [d4] at this;linarith
      have h33:(PH i h z).mulVec (octMul (uH h z) (sTilde i h z))=octMul (uH h z) (sTilde i h z):=by
        have h1:(PH i h z*i6 (uH h z)).mulVec (sTilde i h z)=(i6 (uH h z)*PH i h z).mulVec (sTilde i h z):=by
          rw [o0 (hFh_flag h z hz) i]
        rw [← mulVec_mulVec,← mulVec_mulVec,hsin] at h1
        simpa [k6] using h1
      constructor
      · simp only [e9,c6,d8,b9,
          d4 (octMul _ _) (sTilde i h z),hsu,h40,h41]
        nlinarith [cos_sq_add_sin_sq ang]
      · simp only [PH,mulVec_add,mulVec_smul,hsin,h33]
    intro i h hh z hz;match i with | 0=>exact hsT_prop 0 h hh z hz | 1=>exact h11 1 h hh z hz _ | 2=>exact h11 2 h hh z hz _
  have h10:∀ z∈S3,s 0 0 (h0 z)=s 1 0 z∧s 1 0 (h0 z)=s 2 0 z∧s 2 0 (h0 z)=s 0 0 z:=by
    have h18:∀ w∈S3,s 1 0 w=s 0 0 (h0 w):=fun w hw=>by
      have h19:=hΘ1_eq w hw
      have hre:cos (Θ1 w)=(g1 w).re:=by
        have:=congr_arg Complex.re h19;simpa [exp_mul_I,← ofReal_cos,← ofReal_sin] using this
      have him:sin (Θ1 w)=(g1 w).im:=by
        have:=congr_arg Complex.im h19;simpa [exp_mul_I,← ofReal_cos,← ofReal_sin] using this
      simp only [s,sub_zero,one_mul,hre,him];exact (h25 w hw).2
    have h20:∀ w∈S3,s 2 0 w=s 0 0 (h0 (h0 w)):=fun w hw=>by
      have h19:=hΘ2_eq w hw
      have hre:cos (Θ2 w)=(g2 w).re:=by
        have:=congr_arg Complex.re h19;simpa [exp_mul_I,← ofReal_cos,← ofReal_sin] using this
      have him:sin (Θ2 w)=(g2 w).im:=by
        have:=congr_arg Complex.im h19;simpa [exp_mul_I,← ofReal_cos,← ofReal_sin] using this
      simp only [s,sub_zero,one_mul,hre,him];exact (h26 w hw).2
    intro z hz;exact ⟨(h18 z hz).symm,by rw [h18 (h0 z) (h2 z hz),h20 z hz],
      by rw [h20 (h0 z) (h2 z hz),h13 z]⟩
  have h15:∀ (h:ℝ),h∈Icc (0:ℝ) 1→ ∀ z∈S3,
      (∀ i:Fin 3,s i h z 0=0∧dot (uH h z) (s i h z)=0) ∧
      (∀ i j:Fin 3,i≠j →
        dot (s i h z) (s j h z)=0∧dot (s i h z) (octMul (uH h z) (s j h z))=0 ∧
        dot (octMul (uH h z) (s i h z)) (s j h z)=0∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s j h z))=0) ∧
      (∀ i:Fin 3,
        dot (s i h z) (s i h z)=1∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s i h z))=1 ∧
        dot (s i h z) (octMul (uH h z) (s i h z))=0∧dot (octMul (uH h z) (s i h z)) (s i h z)=0) :=
    fun h hh z hz=>t6 (hFh_flag h z hz) (fun i=>h21 i h hh z hz)
  refine ⟨k,uH,s,h12,h32,
    fun h z hz=>⟨j0 (hFh_flag h z hz),j2 (hFh_flag h z hz)⟩,
    fun z hz=>⟨h14 z hz,(h10 z hz).1,(h10 z hz).2.1,(h10 z hz).2.2⟩,
    fun z hz α=>congr_arg Prod.fst (hFh_1_S1 z hz α),
    ?_,
    fun h hh z hz=>(h15 h hh z hz).1,
    fun h hh z hz=>(h15 h hh z hz).2.1,
    fun h hh z hz=>(h15 h hh z hz).2.2⟩
  intro i z hz α
  have hz':(exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)∈S3:=by
    have hn:normSq (exp ((α:ℂ)*I))=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
    simpa [S3,normSq_mul,hn] using hz.out
  rw [h17 i _ hz',h17 i z hz]
  fin_cases i
  · simpa [uH] using ht_S1 0 z hz α
  · simpa [uH] using ht_S1 1 z hz α
  · simpa [uH] using ht_S1 2 z hz α
set_option maxHeartbeats 800000 in
lemma q3 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ (k:ℤ) (uH:ℝ→ C₂ → Octonion) (s:Fin 3→ ℝ→ C₂ → Octonion)
      (e0 e1:ℝ→ C₂ → Octonion),
      Smooth (uncurry uH) ∧
      (∀ i:Fin 3,Smooth (uncurry (s i))) ∧
      Smooth (uncurry e0)∧Smooth (uncurry e1) ∧
      (∀ h:ℝ,∀ z∈S3,uH h z 0=0∧dot (uH h z) (uH h z)=1) ∧
      (∀ z∈S3,uH 0 (ω3*z.1,ω3*z.2)=uH 0 z ∧
        e0 0 (ω3*z.1,ω3*z.2)=e0 0 z ∧
        e1 0 (ω3*z.1,ω3*z.2)=f5 (ω3^2) (uH 0 z) (e1 0 z)) ∧
      (∀ z∈S3,∀ α:ℝ,
        uH 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=uH 1 z) ∧
      (∀ (i:Fin 3) (z:C₂),z∈S3→ ∀ α:ℝ,
        s i 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          f5 (exp (((match i with | 0=>-(2*k) | 1=>k | 2=>k:ℤ):ℂ)*(α:ℂ)*I))
            (uH 1 z) (s i 1 z)) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i:Fin 3,
        s i h z 0=0∧dot (uH h z) (s i h z)=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i j:Fin 3,i≠j →
        dot (s i h z) (s j h z)=0∧dot (s i h z) (octMul (uH h z) (s j h z))=0 ∧
        dot (octMul (uH h z) (s i h z)) (s j h z)=0∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s j h z))=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ i:Fin 3,
        dot (s i h z) (s i h z)=1∧dot (octMul (uH h z) (s i h z)) (octMul (uH h z) (s i h z))=1 ∧
        dot (s i h z) (octMul (uH h z) (s i h z))=0∧dot (octMul (uH h z) (s i h z)) (s i h z)=0) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
        e0 h z 0=0∧dot (uH h z) (e0 h z)=0∧e1 h z 0=0∧dot (uH h z) (e1 h z)=0 ∧
        dot (e0 h z) (e0 h z)=1∧dot (e1 h z) (e1 h z)=1 ∧
        dot (e0 h z) (e1 h z)=0∧dot (octMul (uH h z) (e0 h z)) (e1 h z)=0) ∧
      (∀ z∈S3,e0 1 z=(sqrt 3)⁻¹•(s 0 1 z+s 1 1 z+s 2 1 z) ∧
        e1 1 z=(sqrt 3)⁻¹•(s 0 1 z+f5 ω3 (uH 1 z) (s 1 1 z)+f5 (ω3^2) (uH 1 z) (s 2 1 z))):=by
  obtain ⟨k,uH,s,huH_sm,hs_sm,huH_prop,h0_cyc,huH_1_S1,hs_1_S1,hs_tan,hs_orth,hs_self⟩ :=
    r7 hf hf_flag hf_diag hf_perm
  let c3:ℝ:=-1/2
  let s3:ℝ:=sqrt 3/2
  let e0:ℝ→ C₂ → Octonion:=fun h z=>(sqrt 3)⁻¹•(s 0 h z+s 1 h z+s 2 h z)
  let e1:ℝ→ C₂ → Octonion:=fun h z=>(sqrt 3)⁻¹ •
    (s 0 h z+(c3•s 1 h z+s3•octMul (uH h z) (s 1 h z)) +
               (c3•s 2 h z - s3•octMul (uH h z) (s 2 h z)))
  have h6:Smooth (uncurry e0):=by
    show Smooth fun p:ℝ × C₂ =>(sqrt 3)⁻¹•(uncurry (s 0) p+uncurry (s 1) p+uncurry (s 2) p)
    exact (smConst (c:=(sqrt 3)⁻¹)).smul (((hs_sm 0).add (hs_sm 1)).add (hs_sm 2))
  have h10:Smooth (uncurry e1):=by
    show Smooth fun p:ℝ × C₂ =>(sqrt 3)⁻¹ •
      (uncurry (s 0) p+(c3•uncurry (s 1) p+s3•octMul (uncurry uH p) (uncurry (s 1) p)) +
       (c3•uncurry (s 2) p - s3•octMul (uncurry uH p) (uncurry (s 2) p)))
    exact (smConst (c:=(sqrt 3)⁻¹)).smul
      (((hs_sm 0).add (((smConst (c:=c3)).smul (hs_sm 1)).add ((smConst (c:=s3)).smul (h7 huH_sm (hs_sm 1))))).add
      (((smConst (c:=c3)).smul (hs_sm 2)).sub ((smConst (c:=s3)).smul (h7 huH_sm (hs_sm 2)))))
  have h2:∀ z∈S3,e0 0 (ω3*z.1,ω3*z.2)=e0 0 z:=fun z hz=>by
    have ⟨_,h01,h12,h20⟩:=h0_cyc z hz;simp only [e0,h01,h12,h20];congr 1;abel
  have h4:∀ z∈S3,e1 0 (ω3*z.1,ω3*z.2)=f5 (ω3^2) (uH 0 z) (e1 0 z):=fun z hz=>by
    have ⟨hu_eq,h01,h12,h20⟩:=h0_cyc z hz
    have hu0:uH 0 z 0=0:=(huH_prop 0 z hz).1
    have hu1:dot (uH 0 z) (uH 0 z)=1:=(huH_prop 0 z hz).2
    have hJJ:∀ w:Octonion,octMul (uH 0 z) (octMul (uH 0 z) w)=-w:=fun w=>by
      rw [f9 _ _ hu0,hu1,neg_one_smul]
    have h16:∀ w:Octonion,octMul (uH 0 z) (-w)=-octMul (uH 0 z) w:=fun w=>by
      rw [← neg_one_smul ℝ w,g9,neg_one_smul]
    have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
    have h11:s3^2=3/4:=by simp only [s3];nlinarith [h3]
    have hω2_re:(ω3^2).re=c3:=by rw [ω3_sq_eq_star];simp [ω3,c3]
    have hω2_im:(ω3^2).im=-s3:=by rw [ω3_sq_eq_star];simp [ω3,s3]
    simp only [f5,hω2_re,hω2_im,e1,h01,h12,h20,hu_eq,sub_eq_add_neg,i4,h16,g9,hJJ]
    ext k;simp only [Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,c3]
    linear_combination (sqrt 3)⁻¹*(s 2 0 z k - s 1 0 z k)*h11
  have h13:∀ (h:ℝ),h∈Icc (0:ℝ) 1→ ∀ z∈S3,
      e0 h z 0=0∧dot (uH h z) (e0 h z)=0∧e1 h z 0=0∧dot (uH h z) (e1 h z)=0 ∧
      dot (e0 h z) (e0 h z)=1∧dot (e1 h z) (e1 h z)=1 ∧
      dot (e0 h z) (e1 h z)=0∧dot (octMul (uH h z) (e0 h z)) (e1 h z)=0:=by
    intro h hh z hz
    have hu0:=(huH_prop h z hz).1
    have h1:=hs_self h hh z hz;have h0:=hs_orth h hh z hz
    have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
    have h14:sqrt 3≠0:=(sqrt_pos.mpr (by norm_num)).ne'
    have h5:(sqrt 3)⁻¹*(sqrt 3)⁻¹=(3:ℝ)⁻¹:=by field_simp [h14];linarith
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [e0,(hs_tan h hh z hz 0).1,(hs_tan h hh z hz 1).1,(hs_tan h hh z hz 2).1]
    · simp only [e0,b9,c6,(hs_tan h hh z hz 0).2,(hs_tan h hh z hz 1).2,(hs_tan h hh z hz 2).2];ring
    · simp only [e1,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
        (hs_tan h hh z hz 0).1,(hs_tan h hh z hz 1).1,(hs_tan h hh z hz 2).1,
        g5 _ _ hu0 (hs_tan h hh z hz 1).1,g5 _ _ hu0 (hs_tan h hh z hz 2).1,
        (hs_tan h hh z hz 1).2,(hs_tan h hh z hz 2).2];ring
    · simp only [e1,sub_eq_add_neg,← neg_smul,b9,c6,
        (hs_tan h hh z hz 0).2,(hs_tan h hh z hz 1).2,(hs_tan h hh z hz 2).2,
        g8 _ _ hu0 (hs_tan h hh z hz 1).1,g8 _ _ hu0 (hs_tan h hh z hz 2).1];ring
    · simp only [e0,d8,b9,e9,c6,
        (h1 0).1,(h1 1).1,(h1 2).1,(h0 0 1 (by decide)).1,(h0 1 0 (by decide)).1,
        (h0 0 2 (by decide)).1,(h0 2 0 (by decide)).1,(h0 1 2 (by decide)).1,(h0 2 1 (by decide)).1]
      linear_combination 3*h5
    · simp only [e1,sub_eq_add_neg,← neg_smul,d8,b9,e9,c6,
        (h1 0).1,(h1 1).1,(h1 1).2.1,(h1 1).2.2.1,(h1 1).2.2.2,
        (h1 2).1,(h1 2).2.1,(h1 2).2.2.1,(h1 2).2.2.2,
        (h0 0 1 (by decide)).1,(h0 0 1 (by decide)).2.1,(h0 1 0 (by decide)).1,(h0 1 0 (by decide)).2.2.1,
        (h0 0 2 (by decide)).1,(h0 0 2 (by decide)).2.1,(h0 2 0 (by decide)).1,(h0 2 0 (by decide)).2.2.1,
        (h0 1 2 (by decide)).1,(h0 1 2 (by decide)).2.1,(h0 1 2 (by decide)).2.2.1,(h0 1 2 (by decide)).2.2.2,
        (h0 2 1 (by decide)).1,(h0 2 1 (by decide)).2.1,(h0 2 1 (by decide)).2.2.1,(h0 2 1 (by decide)).2.2.2]
      have h15:c3^2+s3^2=1:=by simp only [c3,s3];nlinarith [h3]
      linear_combination 3*h5+2*(sqrt 3)⁻¹^2*h15
    · simp only [e0,e1,sub_eq_add_neg,← neg_smul,d8,b9,e9,c6,
        (h1 0).1,(h1 1).1,(h1 1).2.2.1,(h1 2).1,(h1 2).2.2.1,
        (h0 0 1 (by decide)).1,(h0 0 1 (by decide)).2.1,(h0 1 0 (by decide)).1,
        (h0 0 2 (by decide)).1,(h0 0 2 (by decide)).2.1,(h0 2 0 (by decide)).1,
        (h0 1 2 (by decide)).1,(h0 1 2 (by decide)).2.1,(h0 2 1 (by decide)).1,(h0 2 1 (by decide)).2.1,c3];ring
    · simp only [e0,e1,sub_eq_add_neg,← neg_smul,g9,i4,
        d8,b9,e9,c6,
        (h1 0).2.2.2,(h1 1).2.1,(h1 1).2.2.2,(h1 2).2.1,(h1 2).2.2.2,
        (h0 0 1 (by decide)).2.2.1,(h0 0 1 (by decide)).2.2.2,(h0 1 0 (by decide)).2.2.1,
        (h0 0 2 (by decide)).2.2.1,(h0 0 2 (by decide)).2.2.2,(h0 2 0 (by decide)).2.2.1,
        (h0 1 2 (by decide)).2.2.1,(h0 1 2 (by decide)).2.2.2,(h0 2 1 (by decide)).2.2.1,(h0 2 1 (by decide)).2.2.2];ring
  refine ⟨k,uH,s,e0,e1,huH_sm,hs_sm,h6,h10,huH_prop,
    fun z hz=>⟨(h0_cyc z hz).1,h2 z hz,h4 z hz⟩,
    huH_1_S1,hs_1_S1,hs_tan,hs_orth,hs_self,h13,?_⟩
  intro z _
  have hω1_re:ω3.re=c3:=by simp [ω3,c3]
  have hω1_im:ω3.im=s3:=by simp [ω3,s3]
  have hω2_re:(ω3^2).re=c3:=by rw [ω3_sq_eq_star];simp [ω3,c3]
  have hω2_im:(ω3^2).im=-s3:=by rw [ω3_sq_eq_star];simp [ω3,s3]
  exact ⟨rfl,by simp only [e1,f5,hω1_re,hω1_im,hω2_re,hω2_im,neg_smul,sub_eq_add_neg]⟩
set_option maxHeartbeats 800000 in
lemma p3 {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ (k:ℤ) (v0 v1 u0 u1:ℝ→ C₂ → C₃ ) (Q:C₂ → i8),
      Smooth (uncurry v0)∧Smooth (uncurry v1) ∧
      (∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (v0 h z) (v0 h z)=1∧a7 (v1 h z) (v1 h z)=1∧a7 (v0 h z) (v1 h z)=0) ∧
      (∀ z∈S3,v0 0 (ω3*z.1,ω3*z.2)=v0 0 z∧v1 0 (ω3*z.1,ω3*z.2)=ω3^2•v1 0 z) ∧
      Smooth (uncurry u0)∧Smooth (uncurry u1) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (u0 t z) (u0 t z)=1∧a7 (u1 t z) (u1 t z)=1∧a7 (u0 t z) (u1 t z)=0) ∧
      (∀ z∈S3,u0 0 z=v0 1 z∧u1 0 z=v1 1 z) ∧
      (∀ z∈S3,u0 1 z=(fun r=>(Q z*o6) r 0)∧u1 1 z=(fun r=>(Q z*o6) r 1)) ∧
      Smooth Q∧(∀ z∈S3,c9 (Q z)) ∧
      (∀ z∈S3,∀ α:ℝ,
        Q (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        Q z*diagonal ![exp (((-(2*k):ℤ):ℂ)*(α:ℂ)*I),
                                exp (((k:ℤ):ℂ)*(α:ℂ)*I),
                                exp (((k:ℤ):ℂ)*(α:ℂ)*I)]):=by
  obtain ⟨k,uH,s,e0,e1,huH_sm,hs_sm,he0_sm,he1_sm,huH_prop,h0_rot3,huH_1_S1,hs_1_S1,
    hs_tan,hs_orth,hs_self,he_onb,he_at1⟩:=q3 hf hf_flag hf_diag hf_perm
  let h3:C₂ → C₂ :=fun z=>(ω3*z.1,ω3*z.2)
  have h20:∀ z∈S3,h3 z∈S3:=fun z hz=>by
    have hn:normSq ω3=1:=by rw [← sq_norm,ω3_norm,one_pow]
    simpa [S3,h3,normSq_mul,hn] using hz.out
  let h31:R₄ → Octonion:=fun y=>uH (y 0) (c4 ![y 1,y 2,y 3])
  have h22:Smooth h31 :=
    huH_sm.comp ((contDiff_apply ℝ ℝ (0:Fin 4)).prodMk (g6.comp (contDiff_pi.mpr fun j=>by
      fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 4);exact contDiff_apply ℝ ℝ (2:Fin 4);exact contDiff_apply ℝ ℝ (3:Fin 4)])))
  obtain ⟨a0,ha0_0,ha0_1,ha0_avoid_p⟩:=t4 (k:=4) (by omega) h22
    (fun y=>(huH_prop (y 0) (c4 _) (i0 _)).1)
    (fun y=>(huH_prop (y 0) (c4 _) (i0 _)).2)
  have h5:∀ (h:ℝ) (z:C₂),z∈S3→ 0< 1+dot a0 (uH h z):=fun h z hz=>by
    obtain ⟨x,hx⟩:=p2 hz
    have hp:=ha0_avoid_p ![h,x 0,x 1,x 2]
    have h52:![x 0,x 1,x 2]=x:=by ext j;fin_cases j <;> rfl
    simpa only [h31,cons_val_zero,cons_val_one,cons_val,h52,hx] using hp
  obtain ⟨b,hb_T,hb_or,hb_J⟩:=s8 ha0_0 ha0_1
  let h40:Set (ℝ × C₂ ):=Icc (0:ℝ) 1 ×ˢ S3
  have h41:IsCompact h40:=isCompact_Icc.prod j4
  have h27:h40.Nonempty:=⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩
  have h32:Smooth (fun p:ℝ × C₂ =>1+dot a0 (uH p.1 p.2)):=by
    simp only [dot];exact smConst.add (ContDiff.sum fun k _=>smConst.mul ((contDiff_pi.mp huH_sm) k))
  obtain ⟨pMinA,hpMinA_mem,hpMinA⟩:=h41.exists_isMinOn h27 h32.continuous.continuousOn
  set cA:ℝ:=1+dot a0 (uH pMinA.1 pMinA.2)
  have h24:0< cA:=h5 pMinA.1 pMinA.2 hpMinA_mem.2
  let h17:Octonion→ Octonion→ Octonion:=fun u y=>y - (dot y a0/d7 cA (1+dot a0 u))•(u+a0)
  let h14:Octonion→ Octonion→ Octonion:=fun u y=>h17 u y - octMul a0 (h17 u (octMul u y))
  have h4:∀ (h:ℝ),h∈Icc (0:ℝ) 1→ ∀ z∈S3,∀ y:Octonion,
      h14 (uH h z) y=u3 a0 (uH h z) y:=fun h hh z hz y=>by
    simp only [h14,u3,h17,j6,b4 h24 (isMinOn_iff.mp hpMinA (h,z) ⟨hh,hz⟩)]
  have h12:∀ {Y:ℝ × C₂ → Octonion},Smooth Y →
      Smooth (fun p:ℝ × C₂ =>h14 (uH p.1 p.2) (Y p)):=by
    intro Y hY
    have h25:∀ {Z:ℝ × C₂ → Octonion},Smooth Z →
        Smooth (fun p:ℝ × C₂ =>h17 (uH p.1 p.2) (Z p)):=fun {Z} hZ=>by
      have h51:Smooth (fun p:ℝ × C₂ =>dot (Z p) a0):=by
        simp only [dot];exact ContDiff.sum fun k _=>((contDiff_pi.mp hZ) k).mul smConst
      exact hZ.sub ((h51.div ((d6 cA).comp h32) (fun p=>(c8 h24 _).ne')).smul (huH_sm.add smConst))
    exact (h25 hY).sub (h7 smConst (h25 (h7 huH_sm hY)))
  let h2:ℝ→ C₂ → Octonion→ C₃ :=fun h z y=>bi a0 b (h14 (uH h z) y)
  have h15:∀ {Y:ℝ × C₂ → Octonion},Smooth Y →
      Smooth (fun p:ℝ × C₂ =>bi a0 b (Y p)):=fun {Y} hY=>by
    rw [Smooth,contDiff_pi];intro j
    have hre:Smooth (fun p:ℝ × C₂ =>dot (b j) (Y p)):=by
      simp only [dot];exact ContDiff.sum fun k _=>smConst.mul ((contDiff_pi.mp hY) k)
    have him:Smooth (fun p:ℝ × C₂ =>dot (octMul a0 (b j)) (Y p)):=by
      simp only [dot];exact ContDiff.sum fun k _=>smConst.mul ((contDiff_pi.mp hY) k)
    have heq:(fun p:ℝ × C₂ =>bi a0 b (Y p) j)=fun p =>
        ofRealCLM (dot (b j) (Y p))+ofRealCLM (dot (octMul a0 (b j)) (Y p))*I:=by
      ext p;apply Complex.ext <;> simp [bi]
    rw [heq];exact (cOR.comp hre).add ((cOR.comp him).mul smConst)
  have h6:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ y₁ y₂:Octonion,
      h2 h z (y₁+y₂)=h2 h z y₁+h2 h z y₂:=fun h hh z hz y₁ y₂=>by
    have h33:∀ x₁ x₂,j6 (uH h z) a0 (x₁+x₂)=j6 (uH h z) a0 x₁+j6 (uH h z) a0 x₂:=fun x₁ x₂=>by
      ext k;simp only [j6,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e9];ring
    ext j;simp only [h2,h4 h hh z hz,u3,i4,h33,Pi.add_apply]
    have ht:(j6 (uH h z) a0 y₁+j6 (uH h z) a0 y₂) - (octMul a0 (j6 (uH h z) a0 (octMul (uH h z) y₁)) +
        octMul a0 (j6 (uH h z) a0 (octMul (uH h z) y₂))) =
        (j6 (uH h z) a0 y₁ - octMul a0 (j6 (uH h z) a0 (octMul (uH h z) y₁))) +
        (j6 (uH h z) a0 y₂ - octMul a0 (j6 (uH h z) a0 (octMul (uH h z) y₂))):=by abel
    rw [ht];apply Complex.ext <;> simp [bi,c6]
  have h10:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ (r:ℝ) (y:Octonion),
      h2 h z (r•y)=(r:ℂ)•h2 h z y:=fun h hh z hz r y=>by
    have h28:∀ x₁,j6 (uH h z) a0 (r•x₁)=r•j6 (uH h z) a0 x₁:=fun x₁=>by
      ext k;simp only [j6,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,d8];ring
    ext j;simp only [h2,h4 h hh z hz,u3,g9,h28,← smul_sub,Pi.smul_apply,smul_eq_mul]
    apply Complex.ext <;> simp [bi,b9]
  have h1:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ (lam:ℂ) (y:Octonion),
      h2 h z (f5 lam (uH h z) y)=lam•h2 h z y:=fun h hh z hz lam y=>by
    have hu0:=(huH_prop h z hz).1;have hu1:=(huH_prop h z hz).2
    rw [f5,h6 h hh z hz,h10 h hh z hz,h10 h hh z hz]
    ext j
    have hJ:h2 h z (octMul (uH h z) y) j=I*h2 h z y j:=by
      simp only [h2,h4 h hh z hz,cn a0 (uH h z) y ha0_0 hu0 ha0_1 hu1,cq ha0_0 ha0_1 b _ j]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hJ]
    have h53:lam=(lam.re:ℂ)+(lam.im:ℂ)*I:=(Complex.re_add_im lam).symm
    (conv_rhs=>rw [h53]);ring
  have h16:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ y:Octonion,
      y 0=0→ dot (uH h z) y=0→ h2 h z y=0→ dot y y=0:=fun h hh z hz y hy0 hyu hT0=>by
    have hu0:=(huH_prop h z hz).1;have hu1:=(huH_prop h z hz).2
    have h42:u3 a0 (uH h z) y=0 :=
      bm ha0_0 ha0_1 hb_T hb_or hb_J
        (cl a0 (uH h z) y ha0_0 hu0 hy0 ha0_1 hyu (h5 h z hz).ne')
        (ck a0 (uH h z) y ha0_0 hu0 hy0 ha0_1 hyu (h5 h z hz).ne')
        (fun j=>by simpa [h2,h4 h hh z hz] using congr_fun hT0 j)
    have hd:=bk a0 (uH h z) y ha0_0 hu0 hy0 ha0_1 hu1 hyu (h5 h z hz).ne'
    rw [h42,show dot (0:Octonion) 0=0 by simp [dot]] at hd
    have h55:=h5 h z hz
    have h56:0≤ 2*((dot y a0)^2+(dot y (octMul a0 (uH h z)))^2)/(1+dot a0 (uH h z)):=by positivity
    nlinarith [cm y]
  let w0:ℝ→ C₂ → C₃ :=fun h z=>h2 h z (e0 h z)
  let w1:ℝ→ C₂ → C₃ :=fun h z=>h2 h z (e1 h z)
  have h43:Smooth (uncurry w0):=h15 (h12 he0_sm)
  have h44:Smooth (uncurry w1):=h15 (h12 he1_sm)
  have h21:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,∀ (α β:ℂ),α•w0 h z+β•w1 h z=0→ α=0∧β=0:=by
    intro h hh z hz α β hlin
    let y:Octonion:=f5 α (uH h z) (e0 h z)+f5 β (uH h z) (e1 h z)
    have ⟨he0_0,he0_u,he1_0,he1_u,he0_1,he1_1,he01,hJe01⟩:=he_onb h hh z hz
    have hu0:=(huH_prop h z hz).1;have hu1:=(huH_prop h z hz).2
    have hy0:y 0=0:=by
      simp only [y,f5,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he0_0,he1_0,
        g5 _ _ hu0 he0_0,g5 _ _ hu0 he1_0,he0_u,he1_u];ring
    have hyu:dot (uH h z) y=0:=by
      simp only [y,f5,c6,b9,he0_u,he1_u,
        g8 _ _ hu0 he0_0,g8 _ _ hu0 he1_0];ring
    have h54:h2 h z y=0:=by
      rw [h6 h hh z hz,h1 h hh z hz,h1 h hh z hz];exact hlin
    have h18:dot y y=0:=h16 h hh z hz y hy0 hyu h54
    have h45:dot (octMul (uH h z) (e0 h z)) (octMul (uH h z) (e0 h z))=1:=by rw [j1 _ _ hu0,hu1,he0_1,mul_one]
    have h46:dot (octMul (uH h z) (e1 h z)) (octMul (uH h z) (e1 h z))=1:=by rw [j1 _ _ hu0,hu1,he1_1,mul_one]
    have h35:dot (e0 h z) (octMul (uH h z) (e0 h z))=0:=by
      have:=c7 (uH h z) (e0 h z) (e0 h z) hu0;rw [d4] at this;linarith
    have h36:dot (e1 h z) (octMul (uH h z) (e1 h z))=0:=by
      have:=c7 (uH h z) (e1 h z) (e1 h z) hu0;rw [d4] at this;linarith
    have h37:dot (e0 h z) (octMul (uH h z) (e1 h z))=0:=by
      have:=c7 (uH h z) (e0 h z) (e1 h z) hu0;linarith
    have h34:dot (octMul (uH h z) (e0 h z)) (octMul (uH h z) (e1 h z))=0:=by
      have hsk:=c7 (uH h z) (octMul (uH h z) (e0 h z)) (e1 h z) hu0
      rw [f9 _ _ hu0,hu1,neg_one_smul,← neg_one_smul ℝ (e0 h z),d8,he01] at hsk;linarith
    have h19:dot y y=α.re^2+α.im^2+β.re^2+β.im^2:=by
      simp only [y,f5,e9,c6,d8,b9,
        he0_1,he1_1,h45,h46,h35,h36,he01,hJe01,h37,h34,
        d4 (octMul _ (e0 h z)) (e0 h z),d4 (octMul _ (e1 h z)) (e1 h z),
        d4 (e1 h z) (e0 h z),d4 (e1 h z) (octMul _ (e0 h z)),
        d4 (octMul _ (e1 h z)) (e0 h z),d4 (octMul _ (e1 h z)) (octMul _ (e0 h z))];ring
    rw [h19] at h18
    exact ⟨Complex.ext (by simp;nlinarith [sq_nonneg α.re,sq_nonneg α.im,sq_nonneg β.re,sq_nonneg β.im])
                       (by simp;nlinarith [sq_nonneg α.re,sq_nonneg α.im,sq_nonneg β.re,sq_nonneg β.im]),
           Complex.ext (by simp;nlinarith [sq_nonneg α.re,sq_nonneg α.im,sq_nonneg β.re,sq_nonneg β.im])
                       (by simp;nlinarith [sq_nonneg α.re,sq_nonneg α.im,sq_nonneg β.re,sq_nonneg β.im])⟩
  obtain ⟨v0,v1,hv0_sm,hv1_sm,hv_on,hv_eq⟩:=ai h43 h44 h21
  have h13:∀ z∈S3,w0 0 (h3 z)=w0 0 z∧w1 0 (h3 z)=ω3^2•w1 0 z:=fun z hz=>by
    have h0I:=zeroInUnit
    have ⟨h26,he0_eq,he1_eq⟩:=h0_rot3 z hz
    refine ⟨by simp only [w0,h2,h3,h26,he0_eq],?_⟩
    change h2 0 (h3 z) (e1 0 (h3 z))=ω3^2•h2 0 z (e1 0 z)
    rw [he1_eq]
    have hTm:h2 0 (h3 z) (f5 (ω3^2) (uH 0 z) (e1 0 z))=h2 0 z (f5 (ω3^2) (uH 0 z) (e1 0 z)):=by
      simp only [h2,h3,h26]
    rw [hTm,h1 0 h0I z hz]
  have h29:∀ z∈S3,v0 0 (h3 z)=v0 0 z∧v1 0 (h3 z)=ω3^2•v1 0 z:=fun z hz=>by
    have h0I:=zeroInUnit
    have h23:v0 0 (h3 z)=v0 0 z:=by
      rw [(hv_eq 0 h0I _ (h20 z hz)).1,(hv_eq 0 h0I z hz).1,(h13 z hz).1]
    have h47:∑ j:Fin 3,normSq ((w1 0 (h3 z) - a7 (v0 0 (h3 z)) (w1 0 (h3 z))•v0 0 (h3 z)) j) =
        ∑ j:Fin 3,normSq ((w1 0 z - a7 (v0 0 z) (w1 0 z)•v0 0 z) j):=by
      have hn:normSq (ω3^2)=1:=by rw [← sq_norm,norm_pow,ω3_norm,one_pow,one_pow]
      have h48:w1 0 (h3 z) - a7 (v0 0 (h3 z)) (w1 0 (h3 z))•v0 0 (h3 z) =
          ω3^2•(w1 0 z - a7 (v0 0 z) (w1 0 z)•v0 0 z):=by
        rw [h23,(h13 z hz).2,b5];ext j;simp;ring
      simp only [h48,Pi.smul_apply,smul_eq_mul,normSq_mul,hn,one_mul]
    refine ⟨h23,?_⟩
    rw [(hv_eq 0 h0I _ (h20 z hz)).2,(hv_eq 0 h0I z hz).2,h47]
    have h48:w1 0 (h3 z) - a7 (v0 0 (h3 z)) (w1 0 (h3 z))•v0 0 (h3 z) =
        ω3^2•(w1 0 z - a7 (v0 0 z) (w1 0 z)•v0 0 z):=by
      rw [h23,(h13 z hz).2,b5];ext j;simp;ring
    rw [h48,smul_smul,smul_smul];congr 1;ring
  have h1I:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  let Tc:Fin 3→ C₂ → C₃ :=fun i z=>h2 1 z (s i 1 z)
  have h49:∀ i:Fin 3,Smooth (Tc i):=fun i=>by
    have hsm:Smooth (fun p:ℝ × C₂ =>h2 p.1 p.2 (s i 1 p.2)) :=
      h15 (h12 (((hs_sm i).comp (smConst (c:=(1:ℝ)) |>.prodMk smId)).comp smSnd))
    exact hsm.comp ((smConst (c:=(1:ℝ))).prodMk smId)
  have h30:∀ z∈S3,∀ (a:C₃),(∑ i:Fin 3,a i•Tc i z)=0→ ∀ i,a i=0:=by
    intro z hz a hsum
    let y:Octonion:=∑ i:Fin 3,f5 (a i) (uH 1 z) (s i 1 z)
    have hu0:=(huH_prop 1 z hz).1;have hu1:=(huH_prop 1 z hz).2
    have h11:=hs_self 1 h1I z hz;have h0:=hs_orth 1 h1I z hz
    have hy0:y 0=0:=by
      simp only [y,sum_univ_three,f5,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        (hs_tan 1 h1I z hz 0).1,(hs_tan 1 h1I z hz 1).1,(hs_tan 1 h1I z hz 2).1,
        g5 _ _ hu0 (hs_tan 1 h1I z hz 0).1,g5 _ _ hu0 (hs_tan 1 h1I z hz 1).1,
        g5 _ _ hu0 (hs_tan 1 h1I z hz 2).1,
        (hs_tan 1 h1I z hz 0).2,(hs_tan 1 h1I z hz 1).2,(hs_tan 1 h1I z hz 2).2];ring
    have hyu:dot (uH 1 z) y=0:=by
      simp only [y,sum_univ_three,f5,c6,b9,
        (hs_tan 1 h1I z hz 0).2,(hs_tan 1 h1I z hz 1).2,(hs_tan 1 h1I z hz 2).2,
        g8 _ _ hu0 (hs_tan 1 h1I z hz 0).1,g8 _ _ hu0 (hs_tan 1 h1I z hz 1).1,
        g8 _ _ hu0 (hs_tan 1 h1I z hz 2).1];ring
    have hTy:h2 1 z y=0:=by
      simp only [y,sum_univ_three,h6 1 h1I z hz,h1 1 h1I z hz]
      simpa only [sum_univ_three,Tc] using hsum
    have h18:dot y y=0:=h16 1 h1I z hz y hy0 hyu hTy
    have h19:dot y y=∑ i:Fin 3,((a i).re^2+(a i).im^2):=by
      simp only [y,sum_univ_three,f5,e9,c6,d8,b9,
        (h11 0).1,(h11 0).2.1,(h11 0).2.2.1,(h11 0).2.2.2,
        (h11 1).1,(h11 1).2.1,(h11 1).2.2.1,(h11 1).2.2.2,
        (h11 2).1,(h11 2).2.1,(h11 2).2.2.1,(h11 2).2.2.2,
        (h0 0 1 (by decide)).1,(h0 0 1 (by decide)).2.1,(h0 0 1 (by decide)).2.2.1,(h0 0 1 (by decide)).2.2.2,
        (h0 1 0 (by decide)).1,(h0 1 0 (by decide)).2.1,(h0 1 0 (by decide)).2.2.1,(h0 1 0 (by decide)).2.2.2,
        (h0 0 2 (by decide)).1,(h0 0 2 (by decide)).2.1,(h0 0 2 (by decide)).2.2.1,(h0 0 2 (by decide)).2.2.2,
        (h0 2 0 (by decide)).1,(h0 2 0 (by decide)).2.1,(h0 2 0 (by decide)).2.2.1,(h0 2 0 (by decide)).2.2.2,
        (h0 1 2 (by decide)).1,(h0 1 2 (by decide)).2.1,(h0 1 2 (by decide)).2.2.1,(h0 1 2 (by decide)).2.2.2,
        (h0 2 1 (by decide)).1,(h0 2 1 (by decide)).2.1,(h0 2 1 (by decide)).2.2.1,(h0 2 1 (by decide)).2.2.2];ring
    rw [h19,sum_univ_three] at h18
    intro i;fin_cases i <;> exact Complex.ext
      (by simp;nlinarith [sq_nonneg (a 0).re,sq_nonneg (a 0).im,sq_nonneg (a 1).re,sq_nonneg (a 1).im,sq_nonneg (a 2).re,sq_nonneg (a 2).im])
      (by simp;nlinarith [sq_nonneg (a 0).re,sq_nonneg (a 0).im,sq_nonneg (a 1).re,sq_nonneg (a 1).im,sq_nonneg (a 2).re,sq_nonneg (a 2).im])
  let wgt:Fin 3→ ℤ:=fun i=>match i with | 0=>-(2*k) | 1=>k | 2=>k
  have h50:∀ (i:Fin 3) (z:C₂),z∈S3→ ∀ α:ℝ,
      Tc i (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
        exp (((wgt i:ℤ):ℂ)*(α:ℂ)*I)•Tc i z:=fun i z hz α=>by
    have h26:uH 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=uH 1 z :=
      huH_1_S1 z hz α
    change h2 1 _ (s i 1 _)=_
    rw [hs_1_S1 i z hz α]
    have hTm:h2 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)
        (f5 (exp (((wgt i:ℤ):ℂ)*(α:ℂ)*I)) (uH 1 z) (s i 1 z)) =
        h2 1 z (f5 (exp (((wgt i:ℤ):ℂ)*(α:ℂ)*I)) (uH 1 z) (s i 1 z)):=by
      simp only [h2,h26]
    rw [hTm,h1 1 h1I z hz]
  have h38:∀ z∈S3,w0 1 z=(((sqrt 3)⁻¹:ℝ):ℂ)•(Tc 0 z+Tc 1 z+Tc 2 z):=fun z hz=>by
    simp only [w0,(he_at1 z hz).1,h10 1 h1I z hz,h6 1 h1I z hz,Tc]
  have h39:∀ z∈S3,w1 1 z=(((sqrt 3)⁻¹:ℝ):ℂ)•(Tc 0 z+ω3•Tc 1 z+(ω3^2)•Tc 2 z):=fun z hz=>by
    simp only [w1,(he_at1 z hz).2,h10 1 h1I z hz,h6 1 h1I z hz,h1 1 h1I z hz,Tc]
  obtain ⟨u0,u1,Q,hu0_sm,hu1_sm,hu_on,hu_at0,hu_at1,hQ_sm,hQ_u,hQ_S1⟩ :=
    y4 k h49 h30 (fun i z hz α=>h50 i z hz α)
      h38 h39 (fun z hz=>(hv_eq 1 h1I z hz).1) (fun z hz=>(hv_eq 1 h1I z hz).2)
  exact ⟨k,v0,v1,u0,u1,Q,hv0_sm,hv1_sm,hv_on,h29,hu0_sm,hu1_sm,hu_on,hu_at0,hu_at1,hQ_sm,hQ_u,hQ_S1⟩
lemma g3 {R:Type*} [CommRing R] (A:Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0*(A 1 1*A 2 2*A 3 3 - A 1 1*A 2 3*A 3 2 - A 1 2*A 2 1*A 3 3 +
               A 1 2*A 2 3*A 3 1+A 1 3*A 2 1*A 3 2 - A 1 3*A 2 2*A 3 1) -
      A 0 1*(A 1 0*A 2 2*A 3 3 - A 1 0*A 2 3*A 3 2 - A 1 2*A 2 0*A 3 3 +
               A 1 2*A 2 3*A 3 0+A 1 3*A 2 0*A 3 2 - A 1 3*A 2 2*A 3 0) +
      A 0 2*(A 1 0*A 2 1*A 3 3 - A 1 0*A 2 3*A 3 1 - A 1 1*A 2 0*A 3 3 +
               A 1 1*A 2 3*A 3 0+A 1 3*A 2 0*A 3 1 - A 1 3*A 2 1*A 3 0) -
      A 0 3*(A 1 0*A 2 1*A 3 2 - A 1 0*A 2 2*A 3 1 - A 1 1*A 2 0*A 3 2 +
               A 1 1*A 2 2*A 3 0+A 1 2*A 2 0*A 3 1 - A 1 2*A 2 1*A 3 0):=by
  rw [Matrix.det_succ_row_zero,sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,val_zero,val_one,val_two,
    show (3:Fin 4).val=3 from rfl,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    show (2:Fin 3).succ=3 from rfl,
    show (0:Fin 4).succAbove 0=1 from rfl,show (0:Fin 4).succAbove 1=2 from rfl,
    show (0:Fin 4).succAbove 2=3 from rfl,show (1:Fin 4).succAbove 0=0 from rfl,
    show (1:Fin 4).succAbove 1=2 from rfl,show (1:Fin 4).succAbove 2=3 from rfl,
    show (2:Fin 4).succAbove 0=0 from rfl,show (2:Fin 4).succAbove 1=1 from rfl,
    show (2:Fin 4).succAbove 2=3 from rfl,show (3:Fin 4).succAbove 0=0 from rfl,
    show (3:Fin 4).succAbove 1=1 from rfl,show (3:Fin 4).succAbove 2=2 from rfl]
  ring
noncomputable def e5:C₂  ≃L[ℝ] R₄  :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun:=fun z=>![z.1.re,z.1.im,z.2.re,z.2.im]
      invFun:=fun x=>(⟨x 0,x 1⟩,⟨x 2,x 3⟩)
      left_inv:=fun z=>by ext <;> simp
      right_inv:=fun x=>by ext j;fin_cases j <;> rfl
      map_add':=fun z w=>by ext j;fin_cases j <;> simp
      map_smul':=fun r z=>by ext j;fin_cases j <;> simp }
@[simp] lemma c2ToR4_apply (z:C₂):e5 z=![z.1.re,z.1.im,z.2.re,z.2.im]:=rfl
@[simp] lemma c2ToR4_symm_apply (x:R₄):e5.symm x=(⟨x 0,x 1⟩,⟨x 2,x 3⟩):=rfl
lemma o2 (z:C₂):∑ j:Fin 4,(e5 z j)^2=normSq z.1+normSq z.2:=by
  simp only [sum_univ_four,c2ToR4_apply,cons_val_zero,cons_val_one,cons_val,
    normSq_apply,sq]
  ring
lemma n8 {a b:R₄} (hab:∀ i:Fin 4,a i≤ b i)
    {H:R₄ → ℝ} (hH:Continuous H) :
    (∫ x in Set.univ.pi (fun i:Fin 4=>Ioo (a i) (b i)),H x) =
    ∫ x0 in a 0..b 0,∫ x1 in a 1..b 1,∫ x2 in a 2..b 2,∫ x3 in a 3..b 3,H ![x0,x1,x2,x3]:=by
  have h11:(Set.univ.pi (fun i:Fin 4=>Ioo (a i) (b i)):Set R₄ ) =ᵐ[volume]
      Set.univ.pi (fun i:Fin 4=>Set.Ioc (a i) (b i)) :=
    Measure.ae_eq_set_pi fun i _=>Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set h11]
  have hpi:(volume:Measure R₄ ).restrict
      (Set.univ.pi (fun i:Fin 4=>Set.Ioc (a i) (b i))) =
      Measure.pi (fun i:Fin 4=>(volume:Measure ℝ).restrict (Set.Ioc (a i) (b i))):=by
    rw [volume_pi,Measure.restrict_pi_pi]
  rw [hpi]
  let μ:Fin 4→ Measure ℝ:=fun i=>volume.restrict (Set.Ioc (a i) (b i))
  have h23:∀ i:Fin 4,IsFiniteMeasure (μ i):=fun i=>by
    constructor;simp [μ,Real.volume_Ioc]
  have h4:Integrable H (Measure.pi μ):=by
    have h0:IsCompact (Set.univ.pi (fun i:Fin 4=>Icc (a i) (b i))) :=
      isCompact_univ_pi fun i=>isCompact_Icc
    obtain ⟨C,hC⟩:=h0.exists_bound_of_continuousOn hH.continuousOn
    refine Integrable.of_bound hH.aestronglyMeasurable C ?_
    rw [← hpi,ae_restrict_iff' (MeasurableSet.univ_pi fun i=>measurableSet_Ioc)]
    exact Eventually.of_forall fun x hx=>hC x fun i _=>Set.Ioc_subset_Icc_self (hx i trivial)
  have h13:=(measurePreserving_piFinSuccAbove μ 0).symm
  simp only [Fin.zero_succAbove] at h13
  rw [← h13.integral_comp']
  have h5:(fun p:ℝ × (Fin 3→ ℝ)=>H ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 4=>ℝ) 0).symm p)) =
      fun p=>H (Fin.cons p.1 p.2):=by
    ext p;congr 1;ext j;fin_cases j <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have h16:Integrable (fun p:ℝ × (Fin 3→ ℝ)=>H (Fin.cons p.1 p.2))
      ((μ 0).prod (Measure.pi fun i:Fin 3=>μ i.succ)):=by
    rw [← h5]
    exact (h13.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h4
  rw [h5,integral_prod _ h16,← integral_of_le (hab 0)]
  refine integral_congr fun x0 _=>?_
  have hH1:Continuous (fun y:Fin 3→ ℝ=>H (Fin.cons x0 y)) :=
    hH.comp (continuous_pi fun j=>by fin_cases j <;> [exact ctsConst;exact continuous_apply 0;exact continuous_apply 1;exact continuous_apply 2])
  have h2:Integrable (fun y:Fin 3→ ℝ=>H (Fin.cons x0 y))
      (Measure.pi fun i:Fin 3=>μ i.succ):=by
    have h0:IsCompact (Set.univ.pi (fun i:Fin 3=>Icc (a i.succ) (b i.succ))) :=
      isCompact_univ_pi fun i=>isCompact_Icc
    obtain ⟨C,hC⟩:=h0.exists_bound_of_continuousOn hH1.continuousOn
    refine Integrable.of_bound hH1.aestronglyMeasurable C ?_
    have h20:Measure.pi (fun i:Fin 3=>μ i.succ) =
        (volume:Measure (Fin 3→ ℝ)).restrict (Set.univ.pi fun i:Fin 3=>Set.Ioc (a i.succ) (b i.succ)):=by
      rw [volume_pi,Measure.restrict_pi_pi]
    rw [h20,ae_restrict_iff' (MeasurableSet.univ_pi fun i=>measurableSet_Ioc)]
    exact Eventually.of_forall fun y hy=>hC y fun i _=>Set.Ioc_subset_Icc_self (hy i trivial)
  have h14:=(measurePreserving_piFinSuccAbove (fun i:Fin 3=>μ i.succ) 0).symm
  simp only [Fin.zero_succAbove,Fin.succ_zero_eq_one] at h14
  rw [← h14.integral_comp']
  have h6:(fun p:ℝ × (Fin 2→ ℝ)=>H (Fin.cons x0 ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm p))) =
      fun p=>H (Fin.cons x0 (Fin.cons p.1 p.2)):=by
    ext p;congr 2;ext j;fin_cases j <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have h17:Integrable (fun p:ℝ × (Fin 2→ ℝ)=>H (Fin.cons x0 (Fin.cons p.1 p.2)))
      ((μ 1).prod (Measure.pi fun i:Fin 2=>μ i.succ.succ)):=by
    rw [← h6]
    exact (h14.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h2
  rw [h6,integral_prod _ h17,← integral_of_le (hab 1)]
  refine integral_congr fun x1 _=>?_
  have hH2:Continuous (fun z:Fin 2→ ℝ=>H (Fin.cons x0 (Fin.cons x1 z))) :=
    hH.comp (continuous_pi fun j=>by fin_cases j <;> [exact ctsConst;exact ctsConst;exact continuous_apply 0;exact continuous_apply 1])
  have h3:Integrable (fun z:Fin 2→ ℝ=>H (Fin.cons x0 (Fin.cons x1 z)))
      (Measure.pi fun i:Fin 2=>μ i.succ.succ):=by
    have h0:IsCompact (Set.univ.pi (fun i:Fin 2=>Icc (a i.succ.succ) (b i.succ.succ))) :=
      isCompact_univ_pi fun i=>isCompact_Icc
    obtain ⟨C,hC⟩:=h0.exists_bound_of_continuousOn hH2.continuousOn
    refine Integrable.of_bound hH2.aestronglyMeasurable C ?_
    have h21:Measure.pi (fun i:Fin 2=>μ i.succ.succ) =
        (volume:Measure (Fin 2→ ℝ)).restrict (Set.univ.pi fun i:Fin 2=>Set.Ioc (a i.succ.succ) (b i.succ.succ)):=by
      rw [volume_pi,Measure.restrict_pi_pi]
    rw [h21,ae_restrict_iff' (MeasurableSet.univ_pi fun i=>measurableSet_Ioc)]
    exact Eventually.of_forall fun z hz=>hC z fun i _=>Set.Ioc_subset_Icc_self (hz i trivial)
  have h12:=(measurePreserving_piFinSuccAbove (fun i:Fin 2=>μ i.succ.succ) 0).symm
  simp only [Fin.zero_succAbove,Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at h12
  have hμ3_eq:(fun j:Fin 1=>μ j.succ.succ.succ)=fun _:Fin 1=>μ 3:=by
    ext j;fin_cases j;rfl
  rw [hμ3_eq] at h12
  rw [← h12.integral_comp']
  have h10:(fun p:ℝ × (Fin 1→ ℝ)=>H (Fin.cons x0 (Fin.cons x1 ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 2=>ℝ) 0).symm p)))) =
      fun p=>H (Fin.cons x0 (Fin.cons x1 (Fin.cons p.1 p.2))):=by
    ext p;congr 3;ext j;fin_cases j <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  have h18:Integrable (fun p:ℝ × (Fin 1→ ℝ)=>H (Fin.cons x0 (Fin.cons x1 (Fin.cons p.1 p.2))))
      ((μ 2).prod (Measure.pi fun _:Fin 1=>μ 3)):=by
    rw [← h10]
    exact (h12.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr h3
  rw [h10,integral_prod _ h18,← integral_of_le (hab 2)]
  refine integral_congr fun x2 _=>?_
  have h22:=(measurePreserving_piFinSuccAbove (fun _:Fin 1=>μ 3) 0).symm
  rw [← h22.integral_comp']
  have h15:(fun p:ℝ × (Fin 0→ ℝ)=>H (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 ((MeasurableEquiv.piFinSuccAbove (fun _:Fin 1=>ℝ) 0).symm p))))) =
      fun p=>H ![x0,x1,x2,p.1]:=by
    ext p;congr 1
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero]
    ext j;fin_cases j <;> rfl
  rw [h15]
  have h19:Measure.pi (fun i:Fin 0=>(fun _:Fin 1=>μ 3) i.succ) Set.univ=1 :=
    Measure.pi_empty_univ _
  have:IsProbabilityMeasure (Measure.pi (fun i:Fin 0=>(fun _:Fin 1=>μ 3) i.succ)) :=
    ⟨h19⟩
  have h1:(fun p:ℝ × (Fin 0→ ℝ)=>H ![x0,x1,x2,p.1])=fun p=>H ![x0,x1,x2,p.1]*(1:ℝ):=by
    ext p;simp
  rw [h1,integral_prod_mul (f:=fun x3=>H ![x0,x1,x2,x3]) (g:=fun _:Fin 0→ ℝ=>(1:ℝ)),
    MeasureTheory.integral_const,smul_eq_mul]
  simp only [probReal_univ,mul_one,μ,← integral_of_le (hab 3)]
lemma q5 {ε δ:ℝ} (hε:0< ε) (hδ:0< δ) :
    (∫ x in {x:R₄ | ∑ j:Fin 4,x j^2< ε^2},
      4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3) =
    (ε^4/(ε^2+δ^2)^2)*(2*pi^2):=by
  let P:R₄ → R₄ :=fun y =>
    ![y 0*cos (y 1)*cos (y 2),
      y 0*cos (y 1)*sin (y 2),
      y 0*sin (y 1)*cos (y 3),
      y 0*sin (y 1)*sin (y 3)]
  let U:Set R₄ :=Set.univ.pi ![Ioo 0 ε,Ioo 0 (pi/2),Ioo 0 (2*pi),Ioo 0 (2*pi)]
  let B:Set R₄ :={x:R₄ | ∑ j:Fin 4,x j^2< ε^2}
  have h10:Smooth P:=by
    rw [Smooth,contDiff_pi];intro j
    fin_cases j
    · exact ((contDiff_apply ℝ ℝ (0:Fin 4)).mul (contDiff_cos.comp (contDiff_apply ℝ ℝ (1:Fin 4)))).mul
        (contDiff_cos.comp (contDiff_apply ℝ ℝ (2:Fin 4)))
    · exact ((contDiff_apply ℝ ℝ (0:Fin 4)).mul (contDiff_cos.comp (contDiff_apply ℝ ℝ (1:Fin 4)))).mul
        (contDiff_sin.comp (contDiff_apply ℝ ℝ (2:Fin 4)))
    · exact ((contDiff_apply ℝ ℝ (0:Fin 4)).mul (contDiff_sin.comp (contDiff_apply ℝ ℝ (1:Fin 4)))).mul
        (contDiff_cos.comp (contDiff_apply ℝ ℝ (3:Fin 4)))
    · exact ((contDiff_apply ℝ ℝ (0:Fin 4)).mul (contDiff_sin.comp (contDiff_apply ℝ ℝ (1:Fin 4)))).mul
        (contDiff_sin.comp (contDiff_apply ℝ ℝ (3:Fin 4)))
  have h5:∀ y:R₄,∑ j:Fin 4,P y j^2=y 0^2:=fun y=>by
    simp only [sum_univ_four,P,cons_val_zero,cons_val_one,cons_val]
    have h1:=cos_sq_add_sin_sq (y 1)
    have h2:=cos_sq_add_sin_sq (y 2)
    have h3:=cos_sq_add_sin_sq (y 3)
    linear_combination (y 0^2*cos (y 1)^2)*h2+(y 0^2*sin (y 1)^2)*h3+y 0^2*h1
  have h31:∀ y:R₄,(fderiv ℝ P y).det=-(y 0^3*cos (y 1)*sin (y 1)):=fun y=>by
    have h48:LinearMap.toMatrix' ((fderiv ℝ P y:R₄  →L[ℝ] R₄ ).toLinearMap) =
        Matrix.of fun r c=>a8 P y c r:=by
      ext r c;simp [LinearMap.toMatrix'_apply,a8]
    have h26:(fderiv ℝ P y).det=(Matrix.of fun r c=>a8 P y c r).det:=by
      change LinearMap.det (fderiv ℝ P y:R₄  →ₗ[ℝ] R₄ )=_
      rw [← LinearMap.det_toMatrix' _,h48]
    rw [h26]
    have hpd:∀ (r c:Fin 4),a8 P y c r=a8 (fun z=>P z r) y c:=fun r c=>by
      have h1:=hasDerivAt_update_pderiv' (h10.differentiable (by simp) y) c
      have h2:=hasDerivAt_update_pderiv' (((contDiff_pi.mp h10) r).differentiable (by simp) y) c
      exact ((hasDerivAt_pi.mp h1) r).unique h2
    have h49:∀ (j k:Fin 4) (F:R₄ → ℝ),
        (∀ s,F (update y k s)=F y)→ DifferentiableAt ℝ F y→ a8 F y k=0:=fun j k F hc hd=>by
      have h1:=hasDerivAt_update_pderiv' hd k
      have h2:HasDerivAt (fun s=>F (update y k s)) 0 (y k):=by
        simp_rw [hc];exact hasDerivAt_const _ _
      exact h1.unique h2
    have h50:∀ (r c:Fin 4),a8 (fun z=>P z r) y c =
        match r,c with
        | 0,0=>cos (y 1)*cos (y 2)
        | 0,1=>-(y 0*sin (y 1)*cos (y 2))
        | 0,2=>-(y 0*cos (y 1)*sin (y 2))
        | 0,3=>0
        | 1,0=>cos (y 1)*sin (y 2)
        | 1,1=>-(y 0*sin (y 1)*sin (y 2))
        | 1,2=>y 0*cos (y 1)*cos (y 2)
        | 1,3=>0
        | 2,0=>sin (y 1)*cos (y 3)
        | 2,1=>y 0*cos (y 1)*cos (y 3)
        | 2,2=>0
        | 2,3=>-(y 0*sin (y 1)*sin (y 3))
        | 3,0=>sin (y 1)*sin (y 3)
        | 3,1=>y 0*cos (y 1)*sin (y 3)
        | 3,2=>0
        | 3,3=>y 0*sin (y 1)*cos (y 3):=by
      intro r c
      have hd:=((contDiff_pi.mp h10) r).differentiable (by simp) y
      have h1:=hasDerivAt_update_pderiv' hd c
      fin_cases r <;> fin_cases c <;> simp [P] at h1
      · exact h1.unique (by simpa using ((hasDerivAt_id (y 0)).mul_const (cos (y 1))).mul_const (cos (y 2)))
      · exact h1.unique ((((hasDerivAt_cos (y 1)).const_mul (y 0)).mul_const (cos (y 2))).congr_deriv (by ring))
      · exact h1.unique (((hasDerivAt_cos (y 2)).const_mul (y 0*cos (y 1))).congr_deriv (by ring))
      · exact h1.unique (hasDerivAt_const (y 3) _)
      · exact h1.unique (by simpa using ((hasDerivAt_id (y 0)).mul_const (cos (y 1))).mul_const (sin (y 2)))
      · exact h1.unique ((((hasDerivAt_cos (y 1)).const_mul (y 0)).mul_const (sin (y 2))).congr_deriv (by ring))
      · exact h1.unique (((hasDerivAt_sin (y 2)).const_mul (y 0*cos (y 1))).congr_deriv (by ring))
      · exact h1.unique (hasDerivAt_const (y 3) _)
      · exact h1.unique (by simpa using ((hasDerivAt_id (y 0)).mul_const (sin (y 1))).mul_const (cos (y 3)))
      · exact h1.unique ((((hasDerivAt_sin (y 1)).const_mul (y 0)).mul_const (cos (y 3))).congr_deriv (by ring))
      · exact h1.unique (hasDerivAt_const (y 2) _)
      · exact h1.unique (((hasDerivAt_cos (y 3)).const_mul (y 0*sin (y 1))).congr_deriv (by ring))
      · exact h1.unique (by simpa using ((hasDerivAt_id (y 0)).mul_const (sin (y 1))).mul_const (sin (y 3)))
      · exact h1.unique ((((hasDerivAt_sin (y 1)).const_mul (y 0)).mul_const (sin (y 3))).congr_deriv (by ring))
      · exact h1.unique (hasDerivAt_const (y 2) _)
      · exact h1.unique (((hasDerivAt_sin (y 3)).const_mul (y 0*sin (y 1))).congr_deriv (by ring))
    simp only [g3,of_apply,hpd,h50]
    have h1:=cos_sq_add_sin_sq (y 1)
    have h2:=cos_sq_add_sin_sq (y 2)
    have h3:=cos_sq_add_sin_sq (y 3)
    linear_combination -((y 0^3*cos (y 1)*sin (y 1) *
      (cos (y 1)^2+sin (y 1)^2)*(cos (y 2)^2+sin (y 2)^2))*h3 +
      (y 0^3*cos (y 1)*sin (y 1)*(cos (y 1)^2+sin (y 1)^2))*h2 +
      (y 0^3*cos (y 1)*sin (y 1))*h1)
  have h32:InjOn P U:=by
    intro y hy z hz hPz
    have hy0:0< y 0:=(hy 0 trivial).1
    have hz0:0< z 0:=(hz 0 trivial).1
    have hy1:y 1∈Ioo 0 (pi/2):=hy 1 trivial
    have hz1:z 1∈Ioo 0 (pi/2):=hz 1 trivial
    have hy2:y 2∈Ioo 0 (2*pi):=hy 2 trivial
    have hz2:z 2∈Ioo 0 (2*pi):=hz 2 trivial
    have hy3:y 3∈Ioo 0 (2*pi):=hy 3 trivial
    have hz3:z 3∈Ioo 0 (2*pi):=hz 3 trivial
    have h0:y 0=z 0:=by
      have hsq:y 0^2=z 0^2:=by rw [← h5 y,← h5 z,hPz]
      nlinarith
    have h45:0< cos (y 1):=Real.cos_pos_of_mem_Ioo ⟨by linarith [hy1.1,pi_pos],hy1.2⟩
    have h18:0< cos (z 1):=Real.cos_pos_of_mem_Ioo ⟨by linarith [hz1.1,pi_pos],hz1.2⟩
    have h46:0< sin (y 1):=Real.sin_pos_of_pos_of_lt_pi hy1.1 (by linarith [hy1.2,pi_pos])
    have h19:0< sin (z 1):=Real.sin_pos_of_pos_of_lt_pi hz1.1 (by linarith [hz1.2,pi_pos])
    have h1:y 1=z 1:=by
      have h36:(P y 0)^2+(P y 1)^2=(P z 0)^2+(P z 1)^2:=by rw [hPz]
      have hL:(P y 0)^2+(P y 1)^2=y 0^2*cos (y 1)^2:=by
        simp only [P,cons_val_zero,cons_val_one]
        linear_combination (y 0^2*cos (y 1)^2)*cos_sq_add_sin_sq (y 2)
      have hR:(P z 0)^2+(P z 1)^2=z 0^2*cos (z 1)^2:=by
        simp only [P,cons_val_zero,cons_val_one]
        linear_combination (z 0^2*cos (z 1)^2)*cos_sq_add_sin_sq (z 2)
      rw [hL,hR,h0] at h36
      have h47:cos (y 1)^2=cos (z 1)^2:=mul_left_cancel₀ (pow_ne_zero 2 hz0.ne') h36
      have h27:cos (y 1)=cos (z 1):=by nlinarith
      exact Real.injOn_cos ⟨hy1.1.le,by linarith [hy1.2,pi_pos]⟩ ⟨hz1.1.le,by linarith [hz1.2,pi_pos]⟩ h27
    have h37:∀ a b:ℝ,a∈Ioo 0 (2*pi)→ b∈Ioo 0 (2*pi) →
        cos a=cos b→ sin a=sin b→ a=b:=fun a b ha hb hca hsa=>by
      have h51:exp ((a:ℂ)*I)=exp ((b:ℂ)*I):=by
        rw [exp_mul_I,exp_mul_I,← ofReal_cos,← ofReal_sin,
          ← ofReal_cos,← ofReal_sin,hca,hsa]
      have h1:exp (((a - b:ℝ):ℂ)*I)=1:=by
        rw [ofReal_sub,sub_mul,exp_sub,h51,div_self (Complex.exp_ne_zero _)]
      rcases exp_eq_one_iff.mp h1 with ⟨k,hk⟩
      have hre:a - b=(k:ℝ)*(2*pi):=by
        have hm:=congr_arg (fun w:ℂ=>(w/I).re) hk
        simp only [mul_div_cancel_right₀ _ I_ne_zero,ofReal_re] at hm
        have h57:((k:ℂ)*(2*(pi:ℂ)*I)/I).re=(k:ℝ)*(2*pi):=by
          have:(k:ℂ)*(2*(pi:ℂ)*I)/I=Complex.ofReal ((k:ℝ)*(2*pi)):=by
            field_simp [I_ne_zero];push_cast;ring
          rw [this,ofReal_re]
        linarith
      have hlt:|a - b|< 2*pi:=abs_lt.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
      have hk0:k=0:=by
        by_contra hne
        have hge:(1:ℝ)≤ |(k:ℝ)|:=by exact_mod_cast Int.one_le_abs hne
        rw [hre,abs_mul,abs_of_pos (by linarith [pi_pos]:0< 2*pi)] at hlt
        nlinarith [pi_pos]
      rw [hk0,Int.cast_zero,zero_mul] at hre;linarith
    have h2:y 2=z 2:=by
      have h0e:P y 0=P z 0:=congr_fun hPz 0
      have h1e:P y 1=P z 1:=congr_fun hPz 1
      simp only [P,cons_val_zero,cons_val_one,h0,h1] at h0e h1e
      have hne:z 0*cos (z 1)≠0:=(mul_pos hz0 h18).ne'
      exact h37 (y 2) (z 2) hy2 hz2 (mul_left_cancel₀ hne h0e) (mul_left_cancel₀ hne h1e)
    have h3:y 3=z 3:=by
      have h2e:P y 2=P z 2:=congr_fun hPz 2
      have h3e:P y 3=P z 3:=congr_fun hPz 3
      simp only [P,cons_val,h0,h1] at h2e h3e
      have hne:z 0*sin (z 1)≠0:=(mul_pos hz0 h19).ne'
      exact h37 (y 3) (z 3) hy3 hz3 (mul_left_cancel₀ hne h2e) (mul_left_cancel₀ hne h3e)
    ext j;fin_cases j <;> assumption
  have h33:(P '' U:Set R₄ ) =ᵐ[volume] B:=by
    have h38:P '' U⊆B:=by
      rintro _ ⟨y,hy,rfl⟩
      simp only [B,mem_ofPred_eq,h5]
      have hy0:=hy 0 trivial
      nlinarith [hy0.1,hy0.2]
    have h39:B \ P '' U⊆{x:R₄ | x 1=0} ∪ {x:R₄ | x 3=0}:=by
      intro x ⟨hxB,hxnot⟩
      by_contra h28
      simp only [Set.mem_union,mem_ofPred_eq,not_or] at h28
      rcases h28 with ⟨hx1,hx3⟩
      apply hxnot
      have h6:0< x 0^2+x 1^2:=by nlinarith [sq_nonneg (x 0),mul_self_pos.mpr hx1]
      have h11:0< x 2^2+x 3^2:=by nlinarith [sq_nonneg (x 2),mul_self_pos.mpr hx3]
      let t:ℝ:=sqrt (∑ j:Fin 4,x j^2)
      have h4:0< t:=sqrt_pos.mpr (by simp only [sum_univ_four];linarith)
      have h40:t< ε:=by
        have hsq:t^2< ε^2:=by rw [sq_sqrt (by simp only [sum_univ_four];linarith)];exact hxB
        nlinarith [h4,hε]
      let r1:ℝ:=sqrt (x 0^2+x 1^2)
      let r2:ℝ:=sqrt (x 2^2+x 3^2)
      have h30:0< r1:=sqrt_pos.mpr h6
      have h41:0< r2:=sqrt_pos.mpr h11
      have h20:r1< t:=by
        have hsq:r1^2< t^2:=by
          rw [sq_sqrt h6.le,sq_sqrt (by simp only [sum_univ_four];linarith)]
          simp only [sum_univ_four];linarith
        nlinarith
      let r:ℝ:=arccos (r1/t)
      have h34:r∈Ioo 0 (pi/2):=by
        have h21:0< r1/t:=div_pos h30 h4
        have h42:r1/t< 1:=(div_lt_one h4).mpr h20
        constructor
        · exact Real.arccos_pos.mpr h42
        · rw [← Real.arccos_zero];exact Real.arccos_lt_arccos (by linarith) h21 h42.le
      have h22:cos r=r1/t:=Real.cos_arccos (by linarith [div_pos h30 h4]) ((div_le_one h4).mpr h20.le)
      have h23:sin r=r2/t:=by
        rw [Real.sin_arccos]
        have h52:1 - (r1/t)^2=(r2/t)^2:=by
          rw [div_pow,div_pow,sq_sqrt h6.le,sq_sqrt h11.le,
            sq_sqrt (by simp only [sum_univ_four];linarith)]
          simp only [sum_univ_four];field_simp [(by linarith:x 0^2+x 1^2+x 2^2+x 3^2≠0)];ring
        rw [h52,Real.sqrt_sq (div_nonneg h41.le h4.le)]
      have h12:∀ (u v:ℝ),v≠0→ ∃ θ∈Ioo (0:ℝ) (2*pi),
          sqrt (u^2+v^2)*cos θ=u∧sqrt (u^2+v^2)*sin θ=v:=fun u v hv=>by
        let w:ℂ:=⟨u,v⟩
        have h13:w≠0:=fun h0=>hv (congr_arg Complex.im h0)
        have h14:‖w‖=sqrt (u^2+v^2):=by
          rw [norm_def,normSq_apply];simp [w,sq]
        let θ:ℝ:=if 0< arg w then arg w else arg w+2*pi
        have h24:arg w≠0:=fun h0=>hv ((Complex.arg_eq_zero_iff.mp h0).2)
        have hθ_mem:θ∈Ioo (0:ℝ) (2*pi):=by
          have hl:=Complex.neg_pi_lt_arg w;have hu:=Complex.arg_le_pi w
          by_cases hp:0< arg w
          · simp only [θ,hp,↓reduceIte];exact ⟨hp,by linarith [pi_pos]⟩
          · simp only [θ,hp,↓reduceIte]
            have h58:arg w< 0:=lt_of_le_of_ne (not_lt.mp hp) h24
            exact ⟨by linarith [pi_pos],by linarith⟩
        refine ⟨θ,hθ_mem,?_,?_⟩
        · have h53:cos θ=u/‖w‖:=by
            by_cases hp:0< arg w
            · simp only [θ,hp,↓reduceIte];exact Complex.cos_arg h13
            · simp only [θ,hp,↓reduceIte,Real.cos_add_two_pi];exact Complex.cos_arg h13
          rw [← h14,h53,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h13)]
        · have h54:sin θ=v/‖w‖:=by
            by_cases hp:0< arg w
            · simp only [θ,hp,↓reduceIte];exact Complex.sin_arg w
            · simp only [θ,hp,↓reduceIte,Real.sin_add_two_pi];exact Complex.sin_arg w
          rw [← h14,h54,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr h13)]
      obtain ⟨α,hα_mem,hα_c,hα_s⟩:=h12 (x 0) (x 1) hx1
      obtain ⟨β,hβ_mem,hβ_c,hβ_s⟩:=h12 (x 2) (x 3) hx3
      refine ⟨![t,r,α,β],?_,?_⟩
      · intro j _;fin_cases j <;> simp [cons_val_zero,cons_val_one,cons_val,h4,h40,h34,hα_mem,hβ_mem]
      · ext j;fin_cases j
        · simp only [P,cons_val_zero,cons_val_one,cons_val,h22,mul_div_cancel₀ _ h4.ne'];exact hα_c
        · simp only [P,cons_val_zero,cons_val_one,cons_val,h22,mul_div_cancel₀ _ h4.ne'];exact hα_s
        · simp only [P,cons_val_zero,cons_val_one,cons_val,h23,mul_div_cancel₀ _ h4.ne'];exact hβ_c
        · simp only [P,cons_val_zero,cons_val_one,cons_val,h23,mul_div_cancel₀ _ h4.ne'];exact hβ_s
    have h15:∀ k:Fin 4,volume {x:R₄ | x k=0}=0:=fun k=>by
      let S:Submodule ℝ R₄ :=LinearMap.ker (LinearMap.proj k)
      have hne:S≠⊤:=by
        intro htop
        have h28:(single k (1:ℝ):R₄)∈S:=by rw [htop];trivial
        simp [S] at h28
      have hEq:{x:R₄ | x k=0}=(S:Set R₄ ):=rfl
      rw [hEq]
      exact Measure.addHaar_submodule volume S hne
    have h35:volume (B \ P '' U)=0 :=
      measure_mono_null h39 (measure_union_null (h15 1) (h15 3))
    rw [ae_eq_set]
    exact ⟨measure_mono_null (sdiff_eq_empty.mpr h38).le (by simp),h35⟩
  rw [← setIntegral_congr_set h33]
  have h16:MeasurableSet U:=MeasurableSet.univ_pi fun i=>by fin_cases i <;> exact measurableSet_Ioo
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume h16
    (fun y _=>(h10.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt) h32]
  have h25:∀ y∈U,
      |(fderiv ℝ P y).det|•(4*δ^2/((∑ j:Fin 4,P y j^2)+δ^2)^3) =
      (4*δ^2*y 0^3/(y 0^2+δ^2)^3)*(cos (y 1)*sin (y 1)):=by
    intro y hy
    have hy0:0< y 0:=(hy 0 trivial).1
    have hy1:y 1∈Ioo 0 (pi/2):=hy 1 trivial
    have h21:0≤ y 0^3*cos (y 1)*sin (y 1):=by
      have hc:=(Real.cos_pos_of_mem_Ioo ⟨by linarith [hy1.1,pi_pos],hy1.2⟩).le
      have hs:=(Real.sin_pos_of_pos_of_lt_pi hy1.1 (by linarith [hy1.2,pi_pos])).le
      positivity
    rw [h31 y,h5 y,abs_neg,abs_of_nonneg h21,smul_eq_mul];ring
  rw [setIntegral_congr_fun h16 h25]
  have h17:Continuous (fun y:R₄ =>
      (4*δ^2*y 0^3/(y 0^2+δ^2)^3)*(cos (y 1)*sin (y 1))):=by
    fun_prop (disch:=intro y;exact pow_ne_zero 3 (by positivity:(0:ℝ)< y 0^2+δ^2).ne')
  have hab:∀ i:Fin 4,(![0,0,0,0]:R₄) i≤ ![ε,pi/2,2*pi,2*pi] i:=fun i=>by
    fin_cases i <;> simp <;> linarith [hε,pi_pos]
  have h43:U=Set.univ.pi (fun i:Fin 4=>Ioo ((![0,0,0,0]:R₄) i) (![ε,pi/2,2*pi,2*pi] i)):=by
    ext y;simp only [U,Set.mem_univ_pi];refine forall_congr' fun i=>?_;fin_cases i <;> rfl
  rw [h43,n8 hab h17]
  simp only [cons_val_zero,cons_val_one,cons_val,
    integral_const,smul_eq_mul,sub_zero]
  simp_rw [integral_const_mul]
  have h55:(∫ t in (0:ℝ)..ε,4*δ^2*t^3/(t^2+δ^2)^3)=ε^4/(ε^2+δ^2)^2:=by
    have hd:∀ t∈uIcc (0:ℝ) ε,
        HasDerivAt (fun u:ℝ=>u^4/(u^2+δ^2)^2) (4*δ^2*t^3/(t^2+δ^2)^3) t:=fun t _=>by
      have h29:(t^2+δ^2)^2≠0:=pow_ne_zero 2 (by positivity)
      have h1:HasDerivAt (fun u:ℝ=>u^4) (4*t^3) t:=by simpa using hasDerivAt_pow 4 t
      have h2:HasDerivAt (fun u:ℝ=>(u^2+δ^2)^2) (4*t*(t^2+δ^2)) t:=by
        have hb:HasDerivAt (fun u:ℝ=>u^2+δ^2) (2*t) t:=by simpa using (hasDerivAt_pow 2 t).add_const (δ^2)
        exact (hb.pow 2).congr_deriv (by ring)
      refine (h1.div h2 h29).congr_deriv ?_
      have h21:t^2+δ^2≠0:=by positivity
      field_simp [h21];ring
    have h44:Continuous (fun t:ℝ=>4*δ^2*t^3/(t^2+δ^2)^3) :=
      (ctsConst.mul (continuous_pow 3)).div (((continuous_pow 2).add ctsConst).pow 3)
        (fun t=>pow_ne_zero 3 (by positivity))
    have h:=integral_eq_sub_of_hasDerivAt hd (h44.intervalIntegrable 0 ε)
    simpa using h
  have h56:(∫ r in (0:ℝ)..(pi/2),cos r*sin r)=1/2:=by
    have hd:∀ r∈uIcc (0:ℝ) (pi/2),
        HasDerivAt (fun u:ℝ=>sin u^2/2) (cos r*sin r) r:=fun r _=>by
      exact (((hasDerivAt_sin r).pow 2).div_const 2).congr_deriv (by ring)
    have h:=integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable 0 (pi/2))
    simpa [sin_pi_div_two] using h
  rw [h56,intervalIntegral.integral_mul_const,h55]
  ring
lemma cg (K v0 v1 v2 v3:R₄) :
    (∑ j:Fin 4,K j*v0 j)*det (Matrix.of ![K,v1,v2,v3]) -
    (∑ j:Fin 4,K j*v1 j)*det (Matrix.of ![K,v0,v2,v3]) +
    (∑ j:Fin 4,K j*v2 j)*det (Matrix.of ![K,v0,v1,v3]) -
    (∑ j:Fin 4,K j*v3 j)*det (Matrix.of ![K,v0,v1,v2]) =
    (∑ j:Fin 4,K j^2)*det (Matrix.of ![v0,v1,v2,v3]):=by
  simp only [sum_univ_four,g3,of_apply,cons_val_zero,cons_val_one,cons_val]
  ring
lemma t9 {n:ℕ} {M:(Fin n→ ℝ)→ Fin 4→ R₄}
    (hM:∀ r c:Fin 4,Smooth (fun y=>M y r c)) (y:Fin n→ ℝ) (k:Fin n) :
    a8 (fun z=>det (Matrix.of (M z))) y k =
      det (Matrix.of ![a8 (fun z=>M z 0) y k,M y 1,M y 2,M y 3]) +
      det (Matrix.of ![M y 0,a8 (fun z=>M z 1) y k,M y 2,M y 3]) +
      det (Matrix.of ![M y 0,M y 1,a8 (fun z=>M z 2) y k,M y 3]) +
      det (Matrix.of ![M y 0,M y 1,M y 2,a8 (fun z=>M z 3) y k]):=by
  have h5:∀ (r c:Fin 4),a8 (fun z=>M z r) y k c=a8 (fun z=>M z r c) y k:=fun r c=>by
    have hsm:Smooth (fun z=>M z r):=contDiff_pi.mpr fun j=>hM r j
    have h1:=hasDerivAt_update_pderiv' (hsm.differentiable (by simp) y) k
    have h2:=hasDerivAt_update_pderiv' ((hM r c).differentiable (by simp) y) k
    exact ((hasDerivAt_pi.mp h1) c).unique h2
  have h6:Smooth (fun z=>det (Matrix.of (M z))):=by
    simp only [g3,of_apply]
    unfold Smooth at *; fun_prop (disch:=simp)
  have h11:=hasDerivAt_update_pderiv' (h6.differentiable (by simp) y) k
  have hE:∀ r c:Fin 4,HasDerivAt (fun s=>M (update y k s) r c) (a8 (fun z=>M z r c) y k) (y k) :=
    fun r c=>hasDerivAt_update_pderiv' ((hM r c).differentiable (by simp) y) k
  have h0:∀ a b c d:Fin 4,
      HasDerivAt (fun s=>M (update y k s) 0 a*M (update y k s) 1 b *
          M (update y k s) 2 c*M (update y k s) 3 d)
        (a8 (fun z=>M z 0 a) y k*M y 1 b*M y 2 c*M y 3 d +
         M y 0 a*a8 (fun z=>M z 1 b) y k*M y 2 c*M y 3 d +
         M y 0 a*M y 1 b*a8 (fun z=>M z 2 c) y k*M y 3 d +
         M y 0 a*M y 1 b*M y 2 c*a8 (fun z=>M z 3 d) y k) (y k):=fun a b c d=>by
    have h:=(((hE 0 a).fun_mul (hE 1 b)).fun_mul (hE 2 c)).fun_mul (hE 3 d)
    simp only [update_eq_self] at h
    exact h.congr_deriv (by ring)
  have h10:∀ z,det (Matrix.of (M z)) =
      (M z 0 0*M z 1 1*M z 2 2*M z 3 3 - M z 0 0*M z 1 1*M z 2 3*M z 3 2 -
       M z 0 0*M z 1 2*M z 2 1*M z 3 3+M z 0 0*M z 1 2*M z 2 3*M z 3 1 +
       M z 0 0*M z 1 3*M z 2 1*M z 3 2 - M z 0 0*M z 1 3*M z 2 2*M z 3 1) +
      (-(M z 0 1*M z 1 0*M z 2 2*M z 3 3)+M z 0 1*M z 1 0*M z 2 3*M z 3 2 +
       M z 0 1*M z 1 2*M z 2 0*M z 3 3 - M z 0 1*M z 1 2*M z 2 3*M z 3 0 -
       M z 0 1*M z 1 3*M z 2 0*M z 3 2+M z 0 1*M z 1 3*M z 2 2*M z 3 0) +
      (M z 0 2*M z 1 0*M z 2 1*M z 3 3 - M z 0 2*M z 1 0*M z 2 3*M z 3 1 -
       M z 0 2*M z 1 1*M z 2 0*M z 3 3+M z 0 2*M z 1 1*M z 2 3*M z 3 0 +
       M z 0 2*M z 1 3*M z 2 0*M z 3 1 - M z 0 2*M z 1 3*M z 2 1*M z 3 0) +
      (-(M z 0 3*M z 1 0*M z 2 1*M z 3 2)+M z 0 3*M z 1 0*M z 2 2*M z 3 1 +
       M z 0 3*M z 1 1*M z 2 0*M z 3 2 - M z 0 3*M z 1 1*M z 2 2*M z 3 0 -
       M z 0 3*M z 1 2*M z 2 0*M z 3 1+M z 0 3*M z 1 2*M z 2 1*M z 3 0):=fun z=>by
    simp only [g3,of_apply];ring
  have h12:HasDerivAt (fun s=>det (Matrix.of (M (update y k s))))
      (det (Matrix.of ![a8 (fun z=>M z 0) y k,M y 1,M y 2,M y 3]) +
       det (Matrix.of ![M y 0,a8 (fun z=>M z 1) y k,M y 2,M y 3]) +
       det (Matrix.of ![M y 0,M y 1,a8 (fun z=>M z 2) y k,M y 3]) +
       det (Matrix.of ![M y 0,M y 1,M y 2,a8 (fun z=>M z 3) y k])) (y k):=by
    simp_rw [h10]
    have h1:=((((((h0 0 1 2 3).fun_sub (h0 0 1 3 2)).fun_sub (h0 0 2 1 3)).fun_add (h0 0 2 3 1)).fun_add (h0 0 3 1 2)).fun_sub (h0 0 3 2 1))
    have h2:=((((((h0 1 0 2 3).fun_neg.fun_add (h0 1 0 3 2)).fun_add (h0 1 2 0 3)).fun_sub (h0 1 2 3 0)).fun_sub (h0 1 3 0 2)).fun_add (h0 1 3 2 0))
    have h3:=((((((h0 2 0 1 3).fun_sub (h0 2 0 3 1)).fun_sub (h0 2 1 0 3)).fun_add (h0 2 1 3 0)).fun_add (h0 2 3 0 1)).fun_sub (h0 2 3 1 0))
    have h4:=((((((h0 3 0 1 2).fun_neg.fun_add (h0 3 0 2 1)).fun_add (h0 3 1 0 2)).fun_sub (h0 3 1 2 0)).fun_sub (h0 3 2 0 1)).fun_add (h0 3 2 1 0))
    refine (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv ?_
    simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val,h5]
    ring
  exact h11.unique h12
private lemma smoothDet : ∀ (V0 V1 V2 V3:R₄ → R₄ ),
    Smooth V0→ Smooth V1→ Smooth V2→ Smooth V3 →
    Smooth (fun z=>det (Matrix.of ![V0 z,V1 z,V2 z,V3 z])):=fun V0 V1 V2 V3 h0 h1 h2 h3=>by
  simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val]
  have hc0:∀ j,Smooth (fun z=>V0 z j):=fun j=>(contDiff_pi.mp h0) j
  have hc1:∀ j,Smooth (fun z=>V1 z j):=fun j=>(contDiff_pi.mp h1) j
  have hc2:∀ j,Smooth (fun z=>V2 z j):=fun j=>(contDiff_pi.mp h2) j
  have hc3:∀ j,Smooth (fun z=>V3 z j):=fun j=>(contDiff_pi.mp h3) j
  unfold Smooth at *; fun_prop (disch:=simp)

lemma x8 {K:R₄ → R₄ } (hK:Smooth K)
    {ρ:ℝ→ ℝ} (hρ:Smooth ρ) (y:R₄) :
    let A0:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 1,a8 K z 2,a8 K z 3])
    let A1:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 2,a8 K z 3])
    let A2:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 1,a8 K z 3])
    let A3:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 1,a8 K z 2])
    let R:R₄ → ℝ:=fun z=>ρ (∑ j:Fin 4,K z j^2)
    a8 (fun z=>R z*A0 z) y 0 - a8 (fun z=>R z*A1 z) y 1 +
    a8 (fun z=>R z*A2 z) y 2 - a8 (fun z=>R z*A3 z) y 3 =
      (4*ρ (∑ j:Fin 4,K y j^2)+2*(∑ j:Fin 4,K y j^2)*deriv ρ (∑ j:Fin 4,K y j^2)) *
      (fderiv ℝ K y).det:=by
  intro A0 A1 A2 A3 R
  have h4:∀ k:Fin 4,Smooth (fun z=>a8 K z k):=fun k =>
    (hK.fderiv_right (m:=∞) (by simp)).clm_apply smConst
  have h5 := @smoothDet
  have h17:Smooth A0:=h5 _ _ _ _ hK (h4 1) (h4 2) (h4 3)
  have h18:Smooth A1:=h5 _ _ _ _ hK (h4 0) (h4 2) (h4 3)
  have h19:Smooth A2:=h5 _ _ _ _ hK (h4 0) (h4 1) (h4 3)
  have h20:Smooth A3:=h5 _ _ _ _ hK (h4 0) (h4 1) (h4 2)
  have h14:Smooth (fun z=>∑ j:Fin 4,K z j^2) :=
    ContDiff.sum fun j _=>((contDiff_pi.mp hK) j).pow 2
  have h16:Smooth R:=hρ.comp h14
  have h11:∀ k:Fin 4,a8 R y k=2*deriv ρ (∑ j:Fin 4,K y j^2)*∑ j:Fin 4,K y j*a8 K y k j:=fun k=>by
    have h1:=hasDerivAt_update_pderiv' (h16.differentiable (by simp) y) k
    have h29:=hasDerivAt_update_pderiv' (hK.differentiable (by simp) y) k
    have h22:HasDerivAt (fun s=>∑ j:Fin 4,K (update y k s) j^2)
        (2*∑ j:Fin 4,K y j*a8 K y k j) (y k):=by
      have h23:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin 4)))
        (fun j _=>((hasDerivAt_pi.mp h29) j).pow 2)
      simp only [update_eq_self] at h23
      refine h23.congr_deriv ?_
      rw [mul_sum];refine sum_congr rfl fun j _=>by ring
    have hρ_d:HasDerivAt ρ (deriv ρ (∑ j:Fin 4,K y j^2)) (∑ j:Fin 4,K (update y k (y k)) j^2):=by
      rw [update_eq_self];exact (hρ.differentiable (by simp) _).hasDerivAt
    have h24:HasDerivAt (fun s=>R (update y k s))
        (deriv ρ (∑ j:Fin 4,K y j^2)*(2*∑ j:Fin 4,K y j*a8 K y k j)) (y k) :=
      hρ_d.comp (y k) h22
    rw [h1.unique h24];ring
  have h25:a8 A0 y 0 - a8 A1 y 1+a8 A2 y 2 - a8 A3 y 3 =
      4*det (Matrix.of ![a8 K y 0,a8 K y 1,a8 K y 2,a8 K y 3]):=by
    have hA0':=t9 (M:=fun z=>![K z,a8 K z 1,a8 K z 2,a8 K z 3])
      (fun r c=>by fin_cases r <;> [exact (contDiff_pi.mp hK) c;exact (contDiff_pi.mp (h4 1)) c;exact (contDiff_pi.mp (h4 2)) c;exact (contDiff_pi.mp (h4 3)) c]) y 0
    have hA1':=t9 (M:=fun z=>![K z,a8 K z 0,a8 K z 2,a8 K z 3])
      (fun r c=>by fin_cases r <;> [exact (contDiff_pi.mp hK) c;exact (contDiff_pi.mp (h4 0)) c;exact (contDiff_pi.mp (h4 2)) c;exact (contDiff_pi.mp (h4 3)) c]) y 1
    have hA2':=t9 (M:=fun z=>![K z,a8 K z 0,a8 K z 1,a8 K z 3])
      (fun r c=>by fin_cases r <;> [exact (contDiff_pi.mp hK) c;exact (contDiff_pi.mp (h4 0)) c;exact (contDiff_pi.mp (h4 1)) c;exact (contDiff_pi.mp (h4 3)) c]) y 2
    have hA3':=t9 (M:=fun z=>![K z,a8 K z 0,a8 K z 1,a8 K z 2])
      (fun r c=>by fin_cases r <;> [exact (contDiff_pi.mp hK) c;exact (contDiff_pi.mp (h4 0)) c;exact (contDiff_pi.mp (h4 1)) c;exact (contDiff_pi.mp (h4 2)) c]) y 3
    have h6:∀ a b:Fin 4,a8 (fun z=>a8 K z b) y a=a8 (fun z=>a8 K z a) y b:=fun a b =>
      cc (hK.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) a b
    have h15:∀ v0 v1 v2 v3:R₄,det (Matrix.of ![v1,v0,v2,v3])=-det (Matrix.of ![v0,v1,v2,v3]):=fun v0 v1 v2 v3=>by
      simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val];ring
    have h26:∀ v0 v1 v2 v3:R₄,det (Matrix.of ![v2,v0,v1,v3])=det (Matrix.of ![v0,v1,v2,v3]):=fun v0 v1 v2 v3=>by
      simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val];ring
    have h27:∀ v0 v1 v2 v3:R₄,det (Matrix.of ![v3,v0,v1,v2])=-det (Matrix.of ![v0,v1,v2,v3]):=fun v0 v1 v2 v3=>by
      simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val];ring
    have h12:∀ v0 v1 v2 v3:R₄,det (Matrix.of ![v0,v1,v3,v2])=-det (Matrix.of ![v0,v1,v2,v3]):=fun v0 v1 v2 v3=>by
      simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val];ring
    have h13:∀ v0 v1 v2 v3:R₄,det (Matrix.of ![v0,v2,v1,v3])=-det (Matrix.of ![v0,v1,v2,v3]):=fun v0 v1 v2 v3=>by
      simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val];ring
    have h30:a8 A0 y 0=_:=hA0'
    have h31:a8 A1 y 1=_:=hA1'
    have h32:a8 A2 y 2=_:=hA2'
    have h33:a8 A3 y 3=_:=hA3'
    rw [h30,h31,h32,h33]
    simp only [cons_val_zero,cons_val_one,cons_val]
    rw [h6 0 1,h6 0 2,h6 0 3,h6 1 2,h6 1 3,h6 2 3,
      h15 (a8 K y 0) (a8 K y 1),h26 (a8 K y 0) (a8 K y 1) (a8 K y 2),
      h27 (a8 K y 0) (a8 K y 1) (a8 K y 2),
      h13 (K y) (a8 K y 1) (a8 (fun z=>a8 K z 0) y 2),
      h13 (K y) (a8 K y 1) (a8 (fun z=>a8 K z 0) y 3),
      h12 (K y) (a8 K y 1) (a8 K y 2) (a8 (fun z=>a8 K z 0) y 3),
      h12 (K y) (a8 K y 0) (a8 K y 2) (a8 (fun z=>a8 K z 1) y 3)]
    ring
  have h10:det (Matrix.of ![a8 K y 0,a8 K y 1,a8 K y 2,a8 K y 3])=(fderiv ℝ K y).det:=by
    have h34:LinearMap.toMatrix' ((fderiv ℝ K y:R₄  →L[ℝ] R₄ ).toLinearMap) =
        (Matrix.of ![a8 K y 0,a8 K y 1,a8 K y 2,a8 K y 3])ᵀ:=by
      ext r c;simp only [LinearMap.toMatrix'_apply,transpose_apply,of_apply,a8]
      fin_cases c <;> rfl
    change _=LinearMap.det (fderiv ℝ K y:R₄  →ₗ[ℝ] R₄ )
    rw [← LinearMap.det_toMatrix' _,h34,Matrix.det_transpose]
  have hRd:=h16.differentiable (by simp) y
  rw [o5 hRd (h17.differentiable (by simp) y) 0,
      o5 hRd (h18.differentiable (by simp) y) 1,
      o5 hRd (h19.differentiable (by simp) y) 2,
      o5 hRd (h20.differentiable (by simp) y) 3]
  have h21:(a8 R y 0*A0 y+R y*a8 A0 y 0) - (a8 R y 1*A1 y+R y*a8 A1 y 1) +
      (a8 R y 2*A2 y+R y*a8 A2 y 2) - (a8 R y 3*A3 y+R y*a8 A3 y 3) =
      R y*(a8 A0 y 0 - a8 A1 y 1+a8 A2 y 2 - a8 A3 y 3) +
      (a8 R y 0*A0 y - a8 R y 1*A1 y+a8 R y 2*A2 y - a8 R y 3*A3 y):=by ring
  rw [h21,h25,h11 0,h11 1,h11 2,h11 3]
  have h28:=cg (K y) (a8 K y 0) (a8 K y 1) (a8 K y 2) (a8 K y 3)
  have h35:2*deriv ρ (∑ j:Fin 4,K y j^2)*(∑ j:Fin 4,K y j*a8 K y 0 j)*A0 y -
      2*deriv ρ (∑ j:Fin 4,K y j^2)*(∑ j:Fin 4,K y j*a8 K y 1 j)*A1 y +
      2*deriv ρ (∑ j:Fin 4,K y j^2)*(∑ j:Fin 4,K y j*a8 K y 2 j)*A2 y -
      2*deriv ρ (∑ j:Fin 4,K y j^2)*(∑ j:Fin 4,K y j*a8 K y 3 j)*A3 y =
      2*deriv ρ (∑ j:Fin 4,K y j^2) *
        ((∑ j:Fin 4,K y j*a8 K y 0 j)*A0 y - (∑ j:Fin 4,K y j*a8 K y 1 j)*A1 y +
         (∑ j:Fin 4,K y j*a8 K y 2 j)*A2 y - (∑ j:Fin 4,K y j*a8 K y 3 j)*A3 y):=by ring
  rw [h35]
  change R y*(4*det (Matrix.of ![a8 K y 0,a8 K y 1,a8 K y 2,a8 K y 3])) +
    2*deriv ρ (∑ j:Fin 4,K y j^2)*_=_
  rw [h28,h10]
  simp only [R];ring
noncomputable def h9 (F:C₂ → C₂ ):ℝ :=
  let G:(Fin 3→ ℝ)→ R₄ :=fun x=>e5 (F (c4 x))
  ∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
    det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2])
private lemma continuousThree : ∀ {F:R₄ → ℝ},Continuous F→ ∀ (t0:ℝ),
    Continuous (fun r=>∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),F ![t0,r,α,β]) ∧
    (∀ r,Continuous (fun α=>∫ β in (0:ℝ)..(2*pi),F ![t0,r,α,β])) ∧
    (∀ r α,Continuous (fun β=>F ![t0,r,α,β])):=fun {F} hF t0=>by
  have hcβ:Continuous (uncurry fun (p:ℝ × ℝ) (β:ℝ)=>F ![t0,p.1,p.2,β]) :=
    hF.comp (continuous_pi fun j=>by
      fin_cases j <;> [exact ctsConst;exact continuous_fst.comp continuous_fst;exact continuous_snd.comp continuous_fst;exact continuous_snd])
  have hcα:Continuous (uncurry fun (r α:ℝ)=>∫ β in (0:ℝ)..(2*pi),F ![t0,r,α,β]) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcβ _ _
  have hcr:Continuous (fun r=>∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),F ![t0,r,α,β]) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcα _ _
  exact ⟨hcr,fun r=>hcα.comp ((ctsConst (y:=r)).prodMk continuous_id),
    fun r α=>hcβ.comp ((ctsConst (y:=(r,α))).prodMk continuous_id)⟩

private lemma continuousFour : ∀ {f:R₄ → ℝ},Continuous f →
    Continuous (fun t=>∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β]) ∧
    (∀ t,Continuous (fun r=>∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β])) ∧
    (∀ t r,Continuous (fun α=>∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β])) ∧
    (∀ t r α,Continuous (fun β=>f ![t,r,α,β])):=fun {f} hf=>by
  have hcβ:Continuous (uncurry fun (p:(ℝ × ℝ) × ℝ) (β:ℝ)=>f ![p.1.1,p.1.2,p.2,β]) :=
    hf.comp (continuous_pi fun j=>by
      fin_cases j
      · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd)
  have hcα:Continuous (uncurry fun (p:ℝ × ℝ) (α:ℝ)=>∫ β in (0:ℝ)..(2*pi),f ![p.1,p.2,α,β]) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcβ _ _
  have hcr:Continuous (uncurry fun (t r:ℝ)=>∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β]) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcα _ _
  have hct:Continuous (fun t=>∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β]) :=
    continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) hcr _ _
  exact ⟨hct,fun t=>hcr.comp ((ctsConst (y:=t)).prodMk continuous_id),
    fun t r=>hcα.comp ((ctsConst (y:=(t,r))).prodMk continuous_id),
    fun t r α=>hcβ.comp ((ctsConst (y:=((t,r),α))).prodMk continuous_id)⟩

private lemma integralFourAdd : ∀ {f g:R₄ → ℝ},Continuous f→ Continuous g →
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),(f ![t,r,α,β]+g ![t,r,α,β])) =
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β]) +
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),g ![t,r,α,β]):=fun {f g} hf hg=>by
  simp_rw [integral_add (((continuousFour hf).2.2.2 _ _ _).intervalIntegrable _ _) (((continuousFour hg).2.2.2 _ _ _).intervalIntegrable _ _)]
  simp_rw [integral_add (((continuousFour hf).2.2.1 _ _).intervalIntegrable _ _) (((continuousFour hg).2.2.1 _ _).intervalIntegrable _ _)]
  simp_rw [integral_add (((continuousFour hf).2.1 _).intervalIntegrable _ _) (((continuousFour hg).2.1 _).intervalIntegrable _ _)]
  exact integral_add ((continuousFour hf).1.intervalIntegrable _ _) ((continuousFour hg).1.intervalIntegrable _ _)

private lemma integralFourSub : ∀ {f g:R₄ → ℝ},Continuous f→ Continuous g →
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),(f ![t,r,α,β] - g ![t,r,α,β])) =
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f ![t,r,α,β]) -
    (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),g ![t,r,α,β]):=fun {f g} hf hg=>by
  simp_rw [integral_sub (((continuousFour hf).2.2.2 _ _ _).intervalIntegrable _ _) (((continuousFour hg).2.2.2 _ _ _).intervalIntegrable _ _)]
  simp_rw [integral_sub (((continuousFour hf).2.2.1 _ _).intervalIntegrable _ _) (((continuousFour hg).2.2.1 _ _).intervalIntegrable _ _)]
  simp_rw [integral_sub (((continuousFour hf).2.1 _).intervalIntegrable _ _) (((continuousFour hg).2.1 _).intervalIntegrable _ _)]
  exact integral_sub ((continuousFour hf).1.intervalIntegrable _ _) ((continuousFour hg).1.intervalIntegrable _ _)

set_option maxHeartbeats 600000 in
lemma l4 {Φ:ℝ→ C₂ → C₂ } (hΦ_sm:Smooth (uncurry Φ))
    (hΦ_S3:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,Φ h z∈S3) :
    h9 (Φ 1)=h9 (Φ 0):=by
  let K:R₄ → R₄ :=fun y=>e5 (Φ (y 0) (c4 ![y 1,y 2,y 3]))
  have h5:Smooth K :=
    e5.contDiff.comp (hΦ_sm.comp ((contDiff_apply ℝ ℝ (0:Fin 4)).prodMk
      (g6.comp (contDiff_pi.mpr fun j=>by
        fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 4);exact contDiff_apply ℝ ℝ (2:Fin 4);exact contDiff_apply ℝ ℝ (3:Fin 4)]))))
  have h4:∀ k:Fin 4,Smooth (fun y=>a8 K y k):=fun k =>
    (h5.fderiv_right (m:=∞) (by simp)).clm_apply smConst
  let A0:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 1,a8 K z 2,a8 K z 3])
  let A1:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 2,a8 K z 3])
  let A2:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 1,a8 K z 3])
  let A3:R₄ → ℝ:=fun z=>det (Matrix.of ![K z,a8 K z 0,a8 K z 1,a8 K z 2])
  have h6 := @smoothDet
  have h10:Smooth A0:=h6 _ _ _ _ h5 (h4 1) (h4 2) (h4 3)
  have h13:Smooth A1:=h6 _ _ _ _ h5 (h4 0) (h4 2) (h4 3)
  have h14:Smooth A2:=h6 _ _ _ _ h5 (h4 0) (h4 1) (h4 3)
  have h15:Smooth A3:=h6 _ _ _ _ h5 (h4 0) (h4 1) (h4 2)
  have h30:∀ t∈Ioo (0:ℝ) 1,∀ r α β:ℝ,
      a8 A0 ![t,r,α,β] 0 - a8 A1 ![t,r,α,β] 1 +
      a8 A2 ![t,r,α,β] 2 - a8 A3 ![t,r,α,β] 3=0:=by
    intro t ht r α β
    set y:R₄:=![t,r,α,β]
    have h31:=x8 h5 (ρ:=fun _=>(1:ℝ)) smConst y
    simp only [one_mul,deriv_const,mul_zero,add_zero] at h31
    rw [h31]
    have h19:∀ z:R₄,z 0∈Ioo (0:ℝ) 1→ ∑ j:Fin 4,K z j^2=1:=fun z hz=>by
      simp only [K,o2]
      exact hΦ_S3 (z 0) ⟨hz.1.le,hz.2.le⟩ (c4 _) (i0 _)
    have h32:∀ k:Fin 4,∑ j:Fin 4,K y j*a8 K y k j=0:=fun k=>by
      have hnb:(fun s=>∑ j:Fin 4,K (update y k s) j^2) =ᶠ[nhds (y k)] fun _=>1:=by
        have h33:IsOpen {s:ℝ | update y k s 0∈Ioo (0:ℝ) 1} :=
          isOpen_Ioo.preimage (by
            by_cases hk:k=0
            · subst hk;simp only [update_self];exact continuous_id
            · simp only [update_of_ne (Ne.symm hk)];exact ctsConst)
        filter_upwards [h33.mem_nhds (by simpa [y] using ht)] with s hs
        exact h19 _ hs
      have hKd:=hasDerivAt_update_pderiv' (h5.differentiable (by simp) y) k
      have hd1:HasDerivAt (fun s=>∑ j:Fin 4,K (update y k s) j^2)
          (2*∑ j:Fin 4,K y j*a8 K y k j) (y k):=by
        have h34:=HasDerivAt.fun_sum (u:=(Finset.univ:Finset (Fin 4)))
          (fun j _=>((hasDerivAt_pi.mp hKd) j).pow 2)
        simp only [update_eq_self] at h34
        refine h34.congr_deriv ?_;rw [mul_sum];exact sum_congr rfl fun j _=>by ring
      have hd2:HasDerivAt (fun s=>∑ j:Fin 4,K (update y k s) j^2) 0 (y k) :=
        (hasDerivAt_const (y k) (1:ℝ)).congr_of_eventuallyEq hnb
      linarith [hd1.unique hd2]
    have h35:(fderiv ℝ K y).det=0:=by
      have h36:K y≠0:=by
        intro h0;have:=h19 y ht;simp [h0] at this
      have h40:LinearMap.toMatrix' ((fderiv ℝ K y:R₄  →L[ℝ] R₄ ).toLinearMap) =
          Matrix.of fun r c=>a8 K y c r:=by ext r c;simp [LinearMap.toMatrix'_apply,a8]
      change LinearMap.det (fderiv ℝ K y:R₄  →ₗ[ℝ] R₄ )=0
      rw [← LinearMap.det_toMatrix' _,h40,← Matrix.det_transpose]
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨K y,h36,?_⟩
      ext c;simp only [mulVec,dotProduct,transpose_apply,of_apply,Pi.zero_apply]
      simpa [mul_comm] using h32 c
    rw [h35,mul_zero]
  have h20:∀ t∈Icc (0:ℝ) 1,∀ r α β:ℝ,
      a8 A0 ![t,r,α,β] 0 - a8 A1 ![t,r,α,β] 1 +
      a8 A2 ![t,r,α,β] 2 - a8 A3 ![t,r,α,β] 3=0:=by
    intro t ht r α β
    let F:ℝ→ ℝ:=fun u=>a8 A0 ![u,r,α,β] 0 - a8 A1 ![u,r,α,β] 1 +
      a8 A2 ![u,r,α,β] 2 - a8 A3 ![u,r,α,β] 3
    have h21:Continuous F:=by
      have h22:Continuous (fun u:ℝ=>(![u,r,α,β]:R₄)) :=
        continuous_pi fun j=>by fin_cases j <;> [exact continuous_id;exact ctsConst;exact ctsConst;exact ctsConst]
      exact ((((e2 h10 0).comp h22).sub ((e2 h13 1).comp h22)).add
        ((e2 h14 2).comp h22)).sub ((e2 h15 3).comp h22)
    have hcl:t∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo zero_ne_one];exact ht
    have heq:∀ u∈Ioo (0:ℝ) 1,F u=0:=fun u hu=>h30 u hu r α β
    exact (isClosed_eq h21 ctsConst).closure_subset_iff.mpr heq hcl
  have hper_α:∀ (t r β:ℝ),A2 ![t,r,2*pi,β]=A2 ![t,r,0,β]:=fun t r β=>by
    have h12:∀ y:R₄,K (y+single 2 (2*pi))=K y:=fun y=>by
      simp only [K,c4,cons_val_zero,cons_val_one,cons_val,
        Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,ofReal_add,add_mul,
        exp_add]
      have he:exp ((2*pi:ℂ)*I)=1:=by
        simpa [mul_assoc] using exp_two_pi_mul_I
      simp [he]
    have hpt:![t,r,2*pi,β]=![t,r,0,β]+single 2 (2*pi):=by ext j;fin_cases j <;> simp
    have h16:∀ k,a8 K (![t,r,0,β]+single 2 (2*pi)) k=a8 K ![t,r,0,β] k:=fun k=>by
      simp only [a8];conv_rhs=>rw [(funext h12).symm];rw [fderiv_comp_add_right]
    simp only [A2,hpt,h12,h16]
  have hper_β:∀ (t r α:ℝ),A3 ![t,r,α,2*pi]=A3 ![t,r,α,0]:=fun t r α=>by
    have h12:∀ y:R₄,K (y+single 3 (2*pi))=K y:=fun y=>by
      simp only [K,c4,cons_val_zero,cons_val_one,cons_val,
        Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,ofReal_add,add_mul,
        exp_add]
      have he:exp ((2*pi:ℂ)*I)=1:=by
        simpa [mul_assoc] using exp_two_pi_mul_I
      simp [he]
    have hpt:![t,r,α,2*pi]=![t,r,α,0]+single 3 (2*pi):=by ext j;fin_cases j <;> simp
    have h16:∀ k,a8 K (![t,r,α,0]+single 3 (2*pi)) k=a8 K ![t,r,α,0] k:=fun k=>by
      simp only [a8];conv_rhs=>rw [(funext h12).symm];rw [fderiv_comp_add_right]
    simp only [A3,hpt,h12,h16]
  have h41:∀ t α β:ℝ,A1 ![t,0,α,β]=0:=fun t α β=>by
    have h25:a8 K ![t,0,α,β] 3=0:=by
      have h17:(fun s=>K (update ![t,0,α,β] 3 s))=fun _=>K ![t,0,α,β]:=by
        ext s j;simp [K,c4]
      have h1:=hasDerivAt_update_pderiv' (h5.differentiable (by simp) ![t,0,α,β]) 3
      have h2:HasDerivAt (fun s=>K (update ![t,0,α,β] 3 s)) 0 β:=by
        rw [h17];exact hasDerivAt_const β _
      exact h1.unique h2
    simp [A1,h25,g3]
  have h26:∀ t α β:ℝ,A1 ![t,pi/2,α,β]=0:=fun t α β=>by
    have h27:a8 K ![t,pi/2,α,β] 2=0:=by
      have h17:(fun s=>K (update ![t,pi/2,α,β] 2 s))=fun _=>K ![t,pi/2,α,β]:=by
        ext s j;simp [K,c4]
      have h1:=hasDerivAt_update_pderiv' (h5.differentiable (by simp) ![t,pi/2,α,β]) 2
      have h2:HasDerivAt (fun s=>K (update ![t,pi/2,α,β] 2 s)) 0 α:=by
        rw [h17];exact hasDerivAt_const α _
      exact h1.unique h2
    simp [A1,h27,g3]
  have h11 :
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
        (a8 A0 ![t,r,α,β] 0 - a8 A1 ![t,r,α,β] 1+a8 A2 ![t,r,α,β] 2 - a8 A3 ![t,r,α,β] 3))=0:=by
    calc _=∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),(0:ℝ):=by
          refine integral_congr fun t ht=>integral_congr fun r _ =>
            integral_congr fun α _=>integral_congr fun β _=>?_
          rw [uIcc_of_le zero_le_one] at ht
          exact h20 t ht r α β
      _=0:=by simp
  have h28:∀ (f0 f1 f2 f3:R₄ → ℝ),
      Continuous f0→ Continuous f1→ Continuous f2→ Continuous f3 →
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
        (f0 ![t,r,α,β] - f1 ![t,r,α,β]+f2 ![t,r,α,β] - f3 ![t,r,α,β])) =
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f0 ![t,r,α,β]) -
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f1 ![t,r,α,β]) +
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f2 ![t,r,α,β]) -
      (∫ t in (0:ℝ)..1,∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),f3 ![t,r,α,β]):=by
    intro f0 f1 f2 f3 hf0 hf1 hf2 hf3
    have h37 := @integralFourAdd
    have h24 := @integralFourSub
    rw [h24 (f:=fun y=>f0 y - f1 y+f2 y) (g:=f3) ((hf0.sub hf1).add hf2) hf3,
        h37 (f:=fun y=>f0 y - f1 y) (g:=f2) (hf0.sub hf1) hf2,h24 hf0 hf1]
  rw [h28 _ _ _ _ (e2 h10 0) (e2 h13 1)
    (e2 h14 2) (e2 h15 3),
    ae h10,z8 h13,ac h14,af h15] at h11
  simp only [h26,h41,hper_α,hper_β,sub_self,integral_zero,sub_zero,add_zero] at h11
  have h29:∀ (t0 r α β:ℝ),
      A0 ![t0,r,α,β]=det (Matrix.of ![e5 (Φ t0 (c4 ![r,α,β])),
        a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 0,
        a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 1,
        a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 2]):=fun t0 r α β=>by
    have h18:∀ k:Fin 3,a8 K ![t0,r,α,β] k.succ =
        a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] k:=fun k=>by
      have h38:Smooth (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) :=
        e5.contDiff.comp (hΦ_sm.comp (smConst.prodMk g6))
      have h1:=hasDerivAt_update_pderiv' (h5.differentiable (by simp) ![t0,r,α,β]) k.succ
      have h2:=hasDerivAt_update_pderiv' (h38.differentiable (by simp) ![r,α,β]) k
      have ht:(![t0,r,α,β] k.succ)=(![r,α,β] k):=by fin_cases k <;> rfl
      have h39:(fun s=>K (update ![t0,r,α,β] k.succ s)) =
          fun s=>e5 (Φ t0 (c4 (update ![r,α,β] k s))):=by
        funext s
        have h0:update ![t0,r,α,β] k.succ s 0=t0:=by fin_cases k <;> simp
        have h42:![update ![t0,r,α,β] k.succ s 1,update ![t0,r,α,β] k.succ s 2,
            update ![t0,r,α,β] k.succ s 3]=update ![r,α,β] k s:=by
          ext j;fin_cases k <;> fin_cases j <;> simp
        simp only [K,h0,h42]
      rw [h39,ht] at h1;exact h1.unique h2
    have h43:a8 K ![t0,r,α,β] 1=a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 0:=h18 0
    have h27:a8 K ![t0,r,α,β] 2=a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 1:=h18 1
    have h25:a8 K ![t0,r,α,β] 3=a8 (fun x:Fin 3→ ℝ=>e5 (Φ t0 (c4 x))) ![r,α,β] 2:=h18 2
    simp only [A0,h43,h27,h25]
    simp only [K,cons_val_zero,cons_val_one,cons_val]
  have h23:(∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
      (A0 ![1,r,α,β] - A0 ![0,r,α,β]))=h9 (Φ 1) - h9 (Φ 0):=by
    have hc3 := @continuousThree
    have hcA:=hc3 h10.continuous
    simp_rw [integral_sub (((hcA 1).2.2 _ _).intervalIntegrable _ _) (((hcA 0).2.2 _ _).intervalIntegrable _ _)]
    simp_rw [integral_sub (((hcA 1).2.1 _).intervalIntegrable _ _) (((hcA 0).2.1 _).intervalIntegrable _ _)]
    rw [integral_sub ((hcA 1).1.intervalIntegrable _ _) ((hcA 0).1.intervalIntegrable _ _)]
    simp only [h9,h29]
  rw [h23] at h11;linarith
lemma y5 {F:C₂ → C₂ } (hF_sm:Smooth F)
    (hF_S1:∀ z∈S3,∀ θ:ℝ,
      F (exp ((θ:ℂ)*I)*z.1,exp ((θ:ℂ)*I)*z.2)=F z) :
    h9 F=0:=by
  let G:(Fin 3→ ℝ)→ R₄ :=fun x=>e5 (F (c4 x))
  have h5:Smooth G:=e5.contDiff.comp (hF_sm.comp g6)
  have h6:∀ r α β:ℝ,
      det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2])=0:=by
    intro r α β
    have h3:∀ θ:ℝ,G ![r,α+θ,β+θ]=G ![r,α,β]:=fun θ=>by
      have h10:c4 ![r,α+θ,β+θ] =
          (exp ((θ:ℂ)*I)*(c4 ![r,α,β]).1,
           exp ((θ:ℂ)*I)*(c4 ![r,α,β]).2):=by
        simp only [c4,cons_val_zero,cons_val_one,cons_val,
          ofReal_add,add_mul,exp_add]
        apply Prod.ext <;> ring
      simp only [G,h10,hF_S1 _ (i0 _) θ]
    have h4:HasDerivAt (fun θ:ℝ=>(![r,α+θ,β+θ]:Fin 3→ ℝ)) (single 1 1+single 2 1) 0:=by
      rw [hasDerivAt_pi];intro j
      fin_cases j
      · simpa using hasDerivAt_const (0:ℝ) r
      · simpa using (hasDerivAt_id (0:ℝ)).const_add α
      · simpa using (hasDerivAt_id (0:ℝ)).const_add β
    have hfd:=(h5.differentiable (by simp) ![r,α,β]).hasFDerivAt
    rw [show (![r,α,β]:Fin 3→ ℝ)=![r,α+(0:ℝ),β+(0:ℝ)] by simp] at hfd
    have h1:=hfd.comp_hasDerivAt (0:ℝ) h4
    have h2:HasDerivAt (fun θ:ℝ=>G ![r,α+θ,β+θ]) 0 0:=by
      simp_rw [h3];exact hasDerivAt_const 0 _
    have h0:=h1.unique h2
    simp only [add_zero,map_add] at h0
    have h11:a8 G ![r,α,β] 2=-a8 G ![r,α,β] 1:=eq_neg_of_add_eq_zero_right h0
    rw [h11]
    simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val,Pi.neg_apply]
    ring
  change (∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
    det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2]))=0
  simp only [h6,integral_zero]
noncomputable def k4 (z:C₂):C₂:=(star z.1,star z.2)
lemma p8:Smooth k4 :=
  (cCJ.comp smFst).prodMk (cCJ.comp smSnd)
lemma an {z:C₂} (hz:z∈S3):k4 z∈S3:=by
  simpa [S3,k4,star_def,normSq_conj] using hz.out
lemma cp (z:C₂):k4 (ω3*z.1,ω3*z.2)=(ω3^2*(k4 z).1,ω3^2*(k4 z).2):=by
  simp only [k4,star_mul',← ω3_sq_eq_star]
lemma bv:h9 k4=-(2*pi^2):=by
  let G:(Fin 3→ ℝ)→ R₄ :=fun x=>e5 (k4 (c4 x))
  have h0:∀ x:Fin 3→ ℝ,G x =
      ![cos (x 0)*cos (x 1),-(cos (x 0)*sin (x 1)),
        sin (x 0)*cos (x 2),-(sin (x 0)*sin (x 2))]:=fun x=>by
    ext j;fin_cases j <;>
      simp [G,e5,k4,c4,exp_mul_I,← ofReal_cos,← ofReal_sin]
  have h4:Smooth G:=e5.contDiff.comp (p8.comp g6)
  have h5:∀ r α β:ℝ,
      det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2]) =
      -(cos r*sin r):=fun r α β=>by
    have h6:a8 G ![r,α,β] 0 =
        ![-(sin r*cos α),sin r*sin α,cos r*cos β,-(cos r*sin β)]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 0
      have h2:HasDerivAt (fun s=>G (update ![r,α,β] 0 s))
          ![-(sin r*cos α),sin r*sin α,cos r*cos β,-(cos r*sin β)] r:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(1:Fin 3)≠0),
          update_of_ne (by decide:(2:Fin 3)≠0),
          cons_val_zero,cons_val_one,cons_val]
        fin_cases j
        · exact ((hasDerivAt_cos r).mul_const (cos α)).congr_deriv (by simp)
        · exact ((hasDerivAt_cos r).mul_const (sin α)).neg.congr_deriv (by simp)
        · exact ((hasDerivAt_sin r).mul_const (cos β)).congr_deriv (by simp)
        · exact ((hasDerivAt_sin r).mul_const (sin β)).neg.congr_deriv (by simp)
      exact h1.unique h2
    have h10:a8 G ![r,α,β] 1 =
        ![-(cos r*sin α),-(cos r*cos α),0,0]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 1
      have h2:HasDerivAt (fun s=>G (update ![r,α,β] 1 s))
          ![-(cos r*sin α),-(cos r*cos α),0,0] α:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(0:Fin 3)≠1),
          update_of_ne (by decide:(2:Fin 3)≠1),
          cons_val_zero,cons_val]
        fin_cases j
        · exact ((hasDerivAt_cos α).const_mul (cos r)).congr_deriv (by simp)
        · exact ((hasDerivAt_sin α).const_mul (cos r)).neg.congr_deriv (by simp)
        · exact hasDerivAt_const α _
        · exact hasDerivAt_const α _
      exact h1.unique h2
    have h11:a8 G ![r,α,β] 2 =
        ![0,0,-(sin r*sin β),-(sin r*cos β)]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 2
      have h2:HasDerivAt (fun s=>G (update ![r,α,β] 2 s))
          ![0,0,-(sin r*sin β),-(sin r*cos β)] β:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(0:Fin 3)≠2),
          update_of_ne (by decide:(1:Fin 3)≠2),
          cons_val_zero,cons_val_one]
        fin_cases j
        · exact hasDerivAt_const β _
        · exact hasDerivAt_const β _
        · exact ((hasDerivAt_cos β).const_mul (sin r)).congr_deriv (by simp)
        · exact ((hasDerivAt_sin β).const_mul (sin r)).neg.congr_deriv (by simp)
      exact h1.unique h2
    rw [h6,h10,h11,h0]
    simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val]
    have h1:=cos_sq_add_sin_sq r
    have h2:=cos_sq_add_sin_sq α
    have h3:=cos_sq_add_sin_sq β
    linear_combination -((cos r*sin r *
      (cos r^2+sin r^2)*(cos α^2+sin α^2))*h3 +
      (cos r*sin r*(cos r^2+sin r^2))*h2 +
      (cos r*sin r)*h1)
  simp only [h9]
  change (∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
    det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2]))=_
  simp_rw [h5,integral_const,smul_eq_mul,sub_zero]
  rw [integral_const_mul,integral_const_mul,integral_neg]
  have h12:(∫ r in (0:ℝ)..(pi/2),cos r*sin r)=1/2:=by
    have hd:∀ r∈uIcc (0:ℝ) (pi/2),
        HasDerivAt (fun u:ℝ=>sin u^2/2) (cos r*sin r) r:=fun r _ =>
      (((hasDerivAt_sin r).pow 2).div_const 2).congr_deriv (by ring)
    simpa [sin_pi_div_two] using
      integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable 0 (pi/2))
  rw [h12];ring
lemma o4 {F₁ F₂:C₂ → C₂ } (h:∀ z∈S3,F₁ z=F₂ z) :
    h9 F₁=h9 F₂:=by
  have hpt:∀ x:Fin 3→ ℝ,e5 (F₁ (c4 x))=e5 (F₂ (c4 x)):=fun x =>
    congr_arg e5 (h _ (i0 x))
  have heq:(fun x:Fin 3→ ℝ=>e5 (F₁ (c4 x)))=fun x=>e5 (F₂ (c4 x)):=funext hpt
  simp only [h9,hpt]
lemma au {F:C₂ → C₂ } (hF_sm:Smooth F)
    {c s:ℝ→ ℝ} (hc_sm:Smooth c) (hs_sm:Smooth s)
    (hcs:∀ r,c r^2+s r^2=1) (hs0:s 0=0) (hs1:s (pi/2)=1)
    (m n:ℤ)
    (hF_eq:∀ r α β:ℝ,F (c4 ![r,α,β]) =
      ((c r:ℂ)*exp ((((m:ℝ)*α:ℝ):ℂ)*I),
       (s r:ℂ)*exp ((((n:ℝ)*β:ℝ):ℂ)*I))) :
    h9 F=-((m*n:ℤ):ℝ)*(2*pi^2):=by
  let G:(Fin 3→ ℝ)→ R₄ :=fun x=>e5 (F (c4 x))
  have h4:Smooth G:=e5.contDiff.comp (hF_sm.comp g6)
  have h0:∀ x:Fin 3→ ℝ,G x =
      ![c (x 0)*cos ((m:ℝ)*x 1),c (x 0)*sin ((m:ℝ)*x 1),
        s (x 0)*cos ((n:ℝ)*x 2),s (x 0)*sin ((n:ℝ)*x 2)]:=fun x=>by
    have hx:x=![x 0,x 1,x 2]:=by ext j;fin_cases j <;> rfl
    conv_lhs=>rw [hx]
    have hce:∀ r:ℝ,exp ((r:ℂ)*I)=(cos r:ℂ)+(sin r:ℂ)*I:=fun r=>by
      rw [exp_mul_I,← ofReal_cos,← ofReal_sin]
    simp only [G,hF_eq,c2ToR4_apply,hce]
    ext j;fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
      cons_val_zero,cons_val_one,cons_val,
      mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,
      I_re,I_im,mul_zero,zero_mul,add_zero,zero_add,mul_one,sub_zero]
  have h5:∀ r α β:ℝ,
      det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2]) =
      -((m:ℝ)*(n:ℝ))*(s r*deriv s r):=fun r α β=>by
    have hcd:HasDerivAt c (deriv c r) r:=(hc_sm.differentiable (by simp) r).hasDerivAt
    have hsd:HasDerivAt s (deriv s r) r:=(hs_sm.differentiable (by simp) r).hasDerivAt
    have h6:c r*deriv c r+s r*deriv s r=0:=by
      have h1:HasDerivAt (fun u=>c u^2+s u^2) (2*(c r*deriv c r+s r*deriv s r)) r :=
        ((hcd.pow 2).add (hsd.pow 2)).congr_deriv (by ring)
      have h2:HasDerivAt (fun u=>c u^2+s u^2) 0 r:=by
        simpa only [hcs] using hasDerivAt_const r (1:ℝ)
      linarith [h1.unique h2]
    have h11:a8 G ![r,α,β] 0 =
        ![deriv c r*cos ((m:ℝ)*α),deriv c r*sin ((m:ℝ)*α),
          deriv s r*cos ((n:ℝ)*β),deriv s r*sin ((n:ℝ)*β)]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 0
      have h2:HasDerivAt (fun u=>G (update ![r,α,β] 0 u))
          ![deriv c r*cos ((m:ℝ)*α),deriv c r*sin ((m:ℝ)*α),
            deriv s r*cos ((n:ℝ)*β),deriv s r*sin ((n:ℝ)*β)] r:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(1:Fin 3)≠0),
          update_of_ne (by decide:(2:Fin 3)≠0),cons_val_zero,cons_val_one,cons_val]
        fin_cases j <;> first | exact hcd.mul_const _ | exact hsd.mul_const _
      exact h1.unique h2
    have h12:a8 G ![r,α,β] 1 =
        ![-(c r*sin ((m:ℝ)*α)*(m:ℝ)),c r*cos ((m:ℝ)*α)*(m:ℝ),0,0]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 1
      have h2:HasDerivAt (fun u=>G (update ![r,α,β] 1 u))
          ![-(c r*sin ((m:ℝ)*α)*(m:ℝ)),c r*cos ((m:ℝ)*α)*(m:ℝ),0,0] α:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(0:Fin 3)≠1),
          update_of_ne (by decide:(2:Fin 3)≠1),cons_val_zero,cons_val]
        fin_cases j
        · simpa [comp_def] using (((hasDerivAt_cos ((m:ℝ)*α)).comp α ((hasDerivAt_id α).const_mul (m:ℝ))).const_mul (c r)).congr_deriv (by ring)
        · simpa [comp_def] using (((hasDerivAt_sin ((m:ℝ)*α)).comp α ((hasDerivAt_id α).const_mul (m:ℝ))).const_mul (c r)).congr_deriv (by ring)
        · exact hasDerivAt_const α _
        · exact hasDerivAt_const α _
      exact h1.unique h2
    have h13:a8 G ![r,α,β] 2 =
        ![0,0,-(s r*sin ((n:ℝ)*β)*(n:ℝ)),s r*cos ((n:ℝ)*β)*(n:ℝ)]:=by
      have h1:=hasDerivAt_update_pderiv' (h4.differentiable (by simp) ![r,α,β]) 2
      have h2:HasDerivAt (fun u=>G (update ![r,α,β] 2 u))
          ![0,0,-(s r*sin ((n:ℝ)*β)*(n:ℝ)),s r*cos ((n:ℝ)*β)*(n:ℝ)] β:=by
        rw [hasDerivAt_pi];intro j
        simp only [h0,update_self,update_of_ne (by decide:(0:Fin 3)≠2),
          update_of_ne (by decide:(1:Fin 3)≠2),cons_val_zero,cons_val_one]
        fin_cases j
        · exact hasDerivAt_const β _
        · exact hasDerivAt_const β _
        · simpa [comp_def] using (((hasDerivAt_cos ((n:ℝ)*β)).comp β ((hasDerivAt_id β).const_mul (n:ℝ))).const_mul (s r)).congr_deriv (by ring)
        · simpa [comp_def] using (((hasDerivAt_sin ((n:ℝ)*β)).comp β ((hasDerivAt_id β).const_mul (n:ℝ))).const_mul (s r)).congr_deriv (by ring)
      exact h1.unique h2
    rw [h11,h12,h13,h0]
    simp only [g3,of_apply,cons_val_zero,cons_val_one,cons_val]
    have h1:=cos_sq_add_sin_sq ((m:ℝ)*α)
    have h2:=cos_sq_add_sin_sq ((n:ℝ)*β)
    have h3:=hcs r
    linear_combination
      -((m:ℝ)*(n:ℝ)*c r*s r*(c r*deriv s r - deriv c r*s r) *
        (cos ((m:ℝ)*α)^2+sin ((m:ℝ)*α)^2))*h2 -
      ((m:ℝ)*(n:ℝ)*c r*s r*(c r*deriv s r - deriv c r*s r))*h1 -
      ((m:ℝ)*(n:ℝ)*s r*deriv s r)*h3 +
      ((m:ℝ)*(n:ℝ)*s r^2)*h6
  simp only [h9]
  change (∫ r in (0:ℝ)..(pi/2),∫ α in (0:ℝ)..(2*pi),∫ β in (0:ℝ)..(2*pi),
    det (Matrix.of ![G ![r,α,β],a8 G ![r,α,β] 0,a8 G ![r,α,β] 1,a8 G ![r,α,β] 2]))=_
  simp_rw [h5,integral_const,smul_eq_mul,sub_zero]
  rw [integral_const_mul,integral_const_mul,integral_const_mul]
  have h14:(∫ r in (0:ℝ)..(pi/2),s r*deriv s r)=1/2:=by
    have hd:∀ r∈uIcc (0:ℝ) (pi/2),HasDerivAt (fun u=>s u^2/2) (s r*deriv s r) r:=fun r _ =>
      ((((hs_sm.differentiable (by simp) r).hasDerivAt).pow 2).div_const 2).congr_deriv (by ring)
    have h10:Continuous (fun r=>s r*deriv s r) :=
      hs_sm.continuous.mul ((contDiff_infty_iff_deriv.mp hs_sm).2.continuous)
    rw [integral_eq_sub_of_hasDerivAt hd (h10.intervalIntegrable 0 (pi/2)),hs1,hs0];ring
  rw [h14];push_cast;ring
noncomputable def l9 (k:ℤ) (z:C₂):C₂ :=
  let r:=sqrt (d7 ((1/2:ℝ)^k.natAbs) (normSq (l2 k z.1)+normSq (l2 k z.2)))
  (((r⁻¹:ℝ):ℂ)*l2 k z.1,((r⁻¹:ℝ):ℂ)*l2 k z.2)
lemma m5 (k:ℤ):Smooth (l9 k):=by
  have hns:∀ (g:C₂ → ℂ),Smooth g→ Smooth (fun z=>normSq (g z)):=fun g hg=>by
    have heq:(fun z=>normSq (g z))=fun z=>(g z).re*(g z).re+(g z).im*(g z).im:=by
      ext z;simp [normSq_apply]
    rw [heq];exact ((cRE.comp hg).mul (cRE.comp hg)).add
      ((cIM.comp hg).mul (cIM.comp hg))
  have hc1:Smooth (fun z:C₂=>l2 k z.1):=(u5 k).comp smFst
  have hc2:Smooth (fun z:C₂=>l2 k z.2):=(u5 k).comp smSnd
  have h0:(0:ℝ)< (1/2:ℝ)^k.natAbs:=by positivity
  have hpf:Smooth (fun z:C₂=>d7 ((1/2:ℝ)^k.natAbs) (normSq (l2 k z.1)+normSq (l2 k z.2))) :=
    (d6 ((1/2:ℝ)^k.natAbs)).comp ((hns _ hc1).add (hns _ hc2))
  have h1:=cOR.comp ((hpf.sqrt (fun z=>(c8 h0 _).ne')).inv
    (fun z=>(sqrt_pos.mpr (c8 h0 _)).ne'))
  exact (h1.mul hc1).prodMk (h1.mul hc2)
lemma r6 (k:ℤ) {z:C₂} (hz:z∈S3):l9 k z∈S3:=by
  have h4:normSq z.1+normSq z.2=1:=hz.out
  have hge:(1/2:ℝ)^k.natAbs≤ normSq (l2 k z.1)+normSq (l2 k z.2):=by
    rw [p0,p0]
    by_cases h1:1/2≤ normSq z.1
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by norm_num) h1 _) (pow_nonneg (normSq_nonneg _) _)
    · have h2:1/2≤ normSq z.2:=by linarith
      exact le_add_of_nonneg_of_le (pow_nonneg (normSq_nonneg _) _) (pow_le_pow_left₀ (by norm_num) h2 _)
  have h0:(0:ℝ)< (1/2:ℝ)^k.natAbs:=by positivity
  have h3:0< normSq (l2 k z.1)+normSq (l2 k z.2):=lt_of_lt_of_le h0 hge
  simp only [S3,mem_ofPred_eq,l9,b4 h0 hge,normSq_mul,normSq_ofReal]
  have hsq:sqrt (normSq (l2 k z.1)+normSq (l2 k z.2))^2 =
      normSq (l2 k z.1)+normSq (l2 k z.2):=sq_sqrt h3.le
  have hne:sqrt (normSq (l2 k z.1)+normSq (l2 k z.2))≠0:=sqrt_ne_zero'.mpr h3
  field_simp [hne];linarith
lemma bt (k:ℤ) (α:ℝ) (z:C₂) :
    l9 k (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
    (exp (((k:ℤ):ℂ)*(α:ℂ)*I)*(l9 k z).1,
     exp (((k:ℤ):ℂ)*(α:ℂ)*I)*(l9 k z).2):=by
  have he:normSq (exp ((α:ℂ)*I))=1:=by
    rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  have hce:l2 k (exp ((α:ℂ)*I))=exp (((k:ℤ):ℂ)*(α:ℂ)*I):=by
    rw [y8];congr 1;push_cast;ring
  have hne:normSq (l2 k (exp ((α:ℂ)*I)))=1:=by rw [p0,he,one_pow]
  simp only [l9,w6,normSq_mul,hne,one_mul]
  rw [hce];apply Prod.ext <;> ring
noncomputable def m4 {α:Type*} (H1 H2:ℝ→ α) (t:ℝ):α :=
  if t≤ 1/2 then H1 (e7 (1/8) (3/8) t) else H2 (e7 (5/8) (7/8) t)
lemma r5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H1 H2:ℝ→ C₂ → E} (h1:Smooth (uncurry H1)) (h2:Smooth (uncurry H2))
    (hmatch:∀ z,H1 1 z=H2 0 z) :
    Smooth (uncurry (m4 H1 H2)):=by
  rw [Smooth,contDiff_iff_contDiffAt];intro p
  by_cases hlt:p.1< 5/8
  · have hev:uncurry (m4 H1 H2) =ᶠ[nhds p] fun q:ℝ × C₂ =>H1 (e7 (1/8) (3/8) q.1) q.2:=by
      filter_upwards [(isOpen_lt continuous_fst ctsConst).mem_nhds hlt] with q hq
      by_cases hle:q.1≤ 1/2
      · simp only [uncurry,m4,hle,↓reduceIte]
      · push Not at hle
        have h1s:e7 (1/8) (3/8) q.1=1:=e3 (by norm_num) (by linarith)
        have h2s:e7 (5/8) (7/8) q.1=0:=e4 (by norm_num) hq.le
        simp only [uncurry,m4,not_le.mpr hle,↓reduceIte,h1s,h2s,hmatch]
    exact (h1.comp (((f4 _ _).comp smFst).prodMk smSnd)).contDiffAt.congr_of_eventuallyEq hev
  · push Not at hlt
    have hev:uncurry (m4 H1 H2) =ᶠ[nhds p] fun q:ℝ × C₂ =>H2 (e7 (5/8) (7/8) q.1) q.2:=by
      filter_upwards [(isOpen_lt ctsConst continuous_fst).mem_nhds (show (1/2:ℝ)< p.1 by linarith)] with q hq
      simp only [uncurry,m4,not_le.mpr hq,↓reduceIte]
    exact (h2.comp (((f4 _ _).comp smFst).prodMk smSnd)).contDiffAt.congr_of_eventuallyEq hev
lemma x6 {α:Type*} (H1 H2:ℝ→ α):m4 H1 H2 0=H1 0:=by
  simp only [m4,show (0:ℝ)≤ 1/2 by norm_num,↓reduceIte,
    e4 (by norm_num:(1/8:ℝ)< 3/8) (by norm_num:(0:ℝ)≤ 1/8)]
lemma bb {α:Type*} (H1 H2:ℝ→ α):m4 H1 H2 1=H2 1:=by
  simp only [m4,show ¬ ((1:ℝ)≤ 1/2) by norm_num,↓reduceIte,
    e3 (by norm_num:(5/8:ℝ)< 7/8) (by norm_num:(7/8:ℝ)≤ 1)]
private lemma smoothProduct : ∀ {A B:ℝ→ C₂ → i8},Smooth (uncurry A)→ Smooth (uncurry B) →
    Smooth (uncurry fun t z=>A t z*B t z):=fun hA hB=>by
  rw [a9];intro r c;simp only [uncurry,mul_apply]
  exact ContDiff.sum fun m _=>(a9.mp hA r m).mul (a9.mp hB m c)

lemma s6 {R:C₂ → i8} (hR_sm:Smooth R) (hR_u:∀ z∈S3,c9 (R z))
    (hR_S1:∀ z∈S3,∀ α:ℝ,
      R (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=R z) :
    ∃ Ha:ℝ→ C₂ → i8,
      Smooth (uncurry Ha) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (Ha t z)) ∧
      (∀ z∈S3,Ha 0 z=R z) ∧
      (∀ z∈S3,∀ α:ℝ,
        Ha 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=Ha 1 z) ∧
      (∀ z∈S3,∀ r:Fin 3,Ha 1 z r 0=if r=0 then 1 else 0) ∧
      (∀ z∈S3,∀ c:Fin 3,Ha 1 z 0 c=if c=0 then 1 else 0):=by
  have h11 := @smoothProduct
  let h2:C₂ → C₃ :=fun z r=>R z r 0
  have h5:Smooth h2:=by rw [Smooth,contDiff_pi];intro r;exact a9.mp hR_sm r 0
  let h10:(Fin 2→ ℝ)→ (Fin 6→ ℝ):=fun x j =>
    let v:=h2 (c4 ![x 0,x 1,0])
    match j with | 0=>(v 0).re | 1=>(v 0).im | 2=>(v 1).re | 3=>(v 1).im | 4=>(v 2).re | 5=>(v 2).im
  have h4:Smooth h10:=by
    have hv:Smooth (fun x:Fin 2→ ℝ=>h2 (c4 ![x 0,x 1,0])) :=
      h5.comp (g6.comp (contDiff_pi.mpr fun j=>by
        fin_cases j <;> [exact contDiff_apply ℝ ℝ (0:Fin 2);exact contDiff_apply ℝ ℝ (1:Fin 2);exact smConst]))
    rw [Smooth,contDiff_pi];intro j;fin_cases j
    · exact cRE.comp ((contDiff_pi.mp hv) 0)
    · exact cIM.comp ((contDiff_pi.mp hv) 0)
    · exact cRE.comp ((contDiff_pi.mp hv) 1)
    · exact cIM.comp ((contDiff_pi.mp hv) 1)
    · exact cRE.comp ((contDiff_pi.mp hv) 2)
    · exact cIM.comp ((contDiff_pi.mp hv) 2)
  obtain ⟨a6,ha6_n,ha6_av⟩:=l3 (k:=2) (n:=6) (by omega) h4
  let a:C₃:=fun j=>match j with | 0=>⟨-a6 0,-a6 1⟩ | 1=>⟨-a6 2,-a6 3⟩ | 2=>⟨-a6 4,-a6 5⟩
  have h12:a7 a a=1:=by
    rw [c5]
    have h23:∑ j:Fin 3,normSq (a j)=1:=by
      simp only [sum_univ_three,a,normSq_apply];have h6:=ha6_n;simp only [sum_univ_six,sq] at h6;linarith
    rw [h23,ofReal_one]
  have h16:∀ z∈S3,1+a7 a (h2 z)≠0:=by
    intro z hz h0
    have hre:(a7 a (h2 z)).re=-1:=by
      have:=congr_arg Complex.re h0;simp only [add_re,Complex.one_re,zero_re] at this;linarith
    have h20:∑ j:Fin 3,normSq (a j+h2 z j)=0:=by
      have h1:a7 (a+h2 z) (a+h2 z)=0:=by
        have h24:a7 (a+h2 z) (a+h2 z)=a7 a a+a7 a (h2 z)+star (a7 a (h2 z))+a7 (h2 z) (h2 z):=by
          simp only [a7,Pi.add_apply,star_add,add_mul,mul_add,sum_add_distrib,star_sum,star_mul',star_star]
          have h21:∑ j:Fin 3,star (h2 z j)*a j=∑ j:Fin 3,a j*star (h2 z j):=sum_congr rfl fun j _=>mul_comm _ _
          rw [h21];ring
        rw [h24,h12,show a7 (h2 z) (h2 z)=1 by simpa [h2] using b8.mp (hR_u z hz) 0 0]
        have h25:a7 a (h2 z)+star (a7 a (h2 z))=(2*(a7 a (h2 z)).re:ℂ):=by exact Complex.ext (by simp;ring) (by simp)
        rw [add_assoc (1:ℂ),h25,hre];push_cast;ring
      rw [c5] at h1;exact_mod_cast h1
    have h26:∀ j:Fin 3,h2 z j=-a j:=fun j=>eq_neg_of_add_eq_zero_right (normSq_eq_zero.mp (le_antisymm
      (by rw [← h20];exact single_le_sum (f:=fun m=>normSq (a m+h2 z m)) (fun m _=>normSq_nonneg _) (mem_univ j))
      (normSq_nonneg _)))
    obtain ⟨x,hx⟩:=p2 hz
    have h27:c4 ![x 0,x 1 - x 2,0]=(exp (((-x 2:ℝ):ℂ)*I)*z.1,
        exp (((-x 2:ℝ):ℂ)*I)*z.2):=by
      rw [← hx];apply Prod.ext
      · simp only [c4,cons_val_zero,cons_val_one,cons_val,
          ofReal_sub,sub_mul,exp_sub,ofReal_neg,neg_mul,exp_neg]
        rw [div_eq_mul_inv];ring
      · simp only [c4,cons_val_zero,cons_val_one,cons_val,
          ofReal_neg,neg_mul,exp_neg,ofReal_zero,zero_mul,exp_zero,mul_one]
        rw [mul_left_comm,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
    have h15:h2 (c4 ![x 0,x 1 - x 2,0])=h2 z:=by simp only [h2,h27,hR_S1 z hz (-x 2)]
    apply ha6_av ![x 0,x 1 - x 2]
    ext j;fin_cases j <;> simp only [h10,cons_val_zero,cons_val_one,h15,h26] <;> simp [a]
  obtain ⟨Huv,hHuv_sm,hHuv_u,hHuv_0,hHuv_1⟩:=q4 h12 h5
    (fun z hz=>by simpa [h2] using b8.mp (hR_u z hz) 0 0) h16
  obtain ⟨c1,c2,ha_c1,ha_c2,hc1_u,hc2_u,hc12⟩:=n1 h12
  let Pa:i8:=Matrix.of fun r c=>match c with | 0=>a r | 1=>c1 r | 2=>c2 r
  have h22:c9 Pa:=by
    rw [b8];intro i j
    have h13:a7 c1 a=0:=by rw [← d3,ha_c1,star_zero]
    have h14:a7 c2 a=0:=by rw [← d3,ha_c2,star_zero]
    have h18:a7 c2 c1=0:=by rw [← d3,hc12,star_zero]
    fin_cases i <;> fin_cases j <;> simp only [Pa,of_apply,↓reduceIte]
    · exact h12
    · exact ha_c1
    · exact ha_c2
    · exact h13
    · exact hc1_u
    · exact hc12
    · exact h14
    · exact h18
    · exact hc2_u
  obtain ⟨γPa,hγPa_sm,hγPa_u,hγPa_0,hγPa_1⟩:=n2 (g7 h22)
  let Ha:ℝ→ C₂ → i8:=fun t z=>γPa t*Huv t z*R z
  have h19:Smooth (uncurry Ha):=h11 (h11 (hγPa_sm.comp smFst) hHuv_sm) (hR_sm.comp smSnd)
  have h17:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (Ha t z):=fun t ht z hz =>
    d9 (d9 (hγPa_u t ht) (hHuv_u t ht z hz)) (hR_u z hz)
  have h3:∀ z∈S3,∀ r:Fin 3,Ha 1 z r 0=if r=0 then 1 else 0:=fun z hz=>by
    have h28:(Ha 1 z).mulVec (single 0 1)=single 0 1:=by
      have h1:Paᴴ.mulVec ((s9 a (h2 z)).mulVec (h2 z))=single 0 1:=by
        rw [l6,w8 h12 (by simpa [h2] using b8.mp (hR_u z hz) 0 0) (h16 z hz)]
        have h13:a7 c1 a=0:=by rw [← d3,ha_c1,star_zero]
        have h14:a7 c2 a=0:=by rw [← d3,ha_c2,star_zero]
        have h0':∑ j:Fin 3,(starRingEnd ℂ) (a j)*a j=1:=by simpa [a7,star_def] using h12
        have h1':∑ j:Fin 3,(starRingEnd ℂ) (c1 j)*a j=0:=by simpa [a7,star_def] using h13
        have h2':∑ j:Fin 3,(starRingEnd ℂ) (c2 j)*a j=0:=by simpa [a7,star_def] using h14
        ext r;fin_cases r <;> simp [Pa,mulVec,dotProduct,conjTranspose_apply,h0',h1',h2']
      have hRv:(R z).mulVec (single 0 1)=h2 z:=by ext r;simp [h2,mulVec,dotProduct,single_apply]
      rw [show Ha 1 z=Paᴴ*(s9 a (h2 z)*R z) by simp only [Ha,hγPa_1,hHuv_1 z hz,Matrix.mul_assoc],
        ← mulVec_mulVec,← mulVec_mulVec,hRv];exact h1
    intro r;have hr:=congr_fun h28 r;simpa [mulVec,dotProduct,single_apply] using hr
  refine ⟨Ha,h19,h17,fun z hz=>by simp [Ha,hγPa_0,hHuv_0 z hz],?_,h3,?_⟩
  · intro z hz α
    have hz':(exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)∈S3:=by
      have hn:normSq (exp ((α:ℂ)*I))=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      simpa [S3,normSq_mul,hn] using hz.out
    simp only [Ha,hHuv_1 _ hz',hHuv_1 z hz,h2,hR_S1 z hz α]
  · intro z hz c
    by_cases hc:c=0
    · subst hc;exact h3 z hz 0
    · have h0c:=b8.mp (h17 1 ⟨zero_le_one,le_rfl⟩ z hz) 0 c
      simp only [a7,sum_univ_three,h3 z hz,↓reduceIte,reduceEq,star_one,star_zero,one_mul,zero_mul,add_zero,Ne.symm hc] at h0c
      simpa [hc] using h0c
set_option maxHeartbeats 800000 in
lemma u6 {R1:C₂ → i8} (hR1_sm:Smooth R1) (hR1_u:∀ z∈S3,c9 (R1 z))
    (hR1_S1:∀ z∈S3,∀ α:ℝ,
      R1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=R1 z)
    (hR1_col0:∀ z∈S3,∀ r:Fin 3,R1 z r 0=if r=0 then 1 else 0)
    (hR1_row0:∀ z∈S3,∀ c:Fin 3,R1 z 0 c=if c=0 then 1 else 0) :
    ∃ H:ℝ→ C₂ → i8,
      Smooth (uncurry H) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H t z)) ∧
      (∀ z∈S3,H 0 z=R1 z)∧(∀ z∈S3,H 1 z=1):=by
  have h32 := @smoothProduct
  let h10:C₂ → ℂ:=fun z=>R1 z 1 1*R1 z 2 2 - R1 z 2 1*R1 z 1 2
  have h26:Smooth h10 :=
    ((a9.mp hR1_sm 1 1).mul (a9.mp hR1_sm 2 2)).sub
      ((a9.mp hR1_sm 2 1).mul (a9.mp hR1_sm 1 2))
  have h33:∀ z∈S3,‖h10 z‖=1:=fun z hz=>by
    set a1:=R1 z 1 1;set b1:=R1 z 2 1;set c1':=R1 z 1 2;set d1:=R1 z 2 2
    have hab':star a1*a1+star b1*b1=1:=by
      have h11:=b8.mp (hR1_u z hz) 1 1
      simpa [a7,sum_univ_three,hR1_row0 z hz 1] using h11
    have hcd':star c1'*c1'+star d1*d1=1:=by
      have h22:=b8.mp (hR1_u z hz) 2 2
      simpa [a7,sum_univ_three,hR1_row0 z hz 2] using h22
    have hor:star a1*c1'+star b1*d1=0:=by
      have h12:=b8.mp (hR1_u z hz) 1 2
      simpa [a7,sum_univ_three,hR1_row0 z hz 1,hR1_row0 z hz 2] using h12
    have hns:(normSq (h10 z):ℂ)=1:=by
      rw [← mul_conj,← star_def];simp only [h10,a1,b1,c1',d1,star_sub,star_mul'] at *
      linear_combination (star c1'*c1'+star d1*d1)*hab'+hcd' - (star c1'*a1+star d1*b1)*hor
    have hR:normSq (h10 z)=1:=by exact_mod_cast hns
    have hsq:‖h10 z‖^2=1:=by rw [sq_norm,hR]
    nlinarith [norm_nonneg (h10 z)]
  obtain ⟨Θ,hΘ_sm,hΘ_eq⟩:=n3 h26 h33
  let Hb:ℝ→ C₂ → i8:=fun t z=>R1 z*diagonal ![1,1,exp (((-(t*Θ z):ℝ):ℂ)*I)]
  have h27:Smooth (uncurry Hb):=by
    refine h32 (hR1_sm.comp smSnd) ?_
    rw [a9];intro r c;fin_cases r <;> fin_cases c <;> simp only
    all_goals first | exact smConst | exact contDiff_exp.comp ((cOR.comp (smFst.mul (hΘ_sm.comp smSnd)).neg).mul smConst)
  have h48:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (Hb t z):=fun t _ z hz=>by
    refine d9 (hR1_u z hz) ?_
    ext i j;simp only [mul_apply,conjTranspose_apply,diagonal_apply,one_apply,sum_univ_three]
    have he:star (exp (((-(t*Θ z):ℝ):ℂ)*I))*exp (((-(t*Θ z):ℝ):ℂ)*I)=1:=by
      rw [mul_comm,star_def,mul_conj,← sq_norm,norm_exp_ofReal_mul_I,one_pow,ofReal_one]
    simp only [star_def,ofReal_neg,ofReal_mul,neg_mul] at he
    fin_cases i <;> fin_cases j <;> simp [he]
  let ab:C₂ → C₂ :=fun z=>(R1 z 1 1,R1 z 2 1)
  have h18:Smooth ab:=(a9.mp hR1_sm 1 1).prodMk (a9.mp hR1_sm 2 1)
  have h19:∀ z∈S3,ab z∈S3:=fun z hz=>by
    have h11:=b8.mp (hR1_u z hz) 1 1
    simp only [a7,sum_univ_three,hR1_row0 z hz 1,reduceEq,↓reduceIte,star_zero,zero_mul,zero_add] at h11
    have hm:=starNorm
    rw [hm,hm,← ofReal_add] at h11;exact_mod_cast h11
  have h34:∀ z∈S3,Hb 1 z=Matrix.of ![![1,0,0],![0,(ab z).1,-star (ab z).2],![0,(ab z).2,star (ab z).1]]:=fun z hz=>by
    set a1:=R1 z 1 1;set b1:=R1 z 2 1;set c1':=R1 z 1 2;set d1:=R1 z 2 2
    have hab':star a1*a1+star b1*b1=1:=by
      have h11:=b8.mp (hR1_u z hz) 1 1
      simpa [a7,sum_univ_three,hR1_row0 z hz 1] using h11
    have hor:star a1*c1'+star b1*d1=0:=by
      have h12:=b8.mp (hR1_u z hz) 1 2
      simpa [a7,sum_univ_three,hR1_row0 z hz 1,hR1_row0 z hz 2] using h12
    have h14:h10 z=a1*d1 - b1*c1':=rfl
    have h49:c1'=-star b1*h10 z:=by linear_combination -c1'*hab'+a1*hor+star b1*h14
    have h50:d1=star a1*h10 z:=by linear_combination -d1*hab'+b1*hor - star a1*h14
    have h28:h10 z*exp (((-Θ z:ℝ):ℂ)*I)=1:=by
      rw [← hΘ_eq z hz,← exp_add];simp
    ext r j;simp only [Hb,mul_apply,diagonal_apply,sum_univ_three,one_mul]
    fin_cases r <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
      hR1_col0 z hz,hR1_row0 z hz,reduceEq,↓reduceIte,
      of_apply,cons_val_zero,cons_val_one,cons_val,ab,
      mul_one,zero_mul,mul_zero,add_zero,zero_add]
    · change c1'*exp _=-star b1;rw [h49,mul_assoc,h28,mul_one]
    · change d1*exp _=star a1;rw [h50,mul_assoc,h28,mul_one]
  let h29:(Fin 2→ ℝ)→ R₄ :=fun x=>e5 (ab (c4 ![x 0,x 1,0]))
  have h20:Smooth h29 :=
    e5.contDiff.comp (h18.comp (g6.comp (contDiff_pi.mpr fun j=>by
      fin_cases j <;> [exact contDiff_apply ℝ ℝ (0:Fin 2);exact contDiff_apply ℝ ℝ (1:Fin 2);exact smConst])))
  obtain ⟨p4,hp4_n,hp4_av⟩:=l3 (k:=2) (n:=4) (by omega) h20
  let p:C₂:=(⟨-p4 0,-p4 1⟩,⟨-p4 2,-p4 3⟩)
  have h23:p∈S3:=by
    simp only [S3,mem_ofPred_eq,p,normSq_apply];have h4:=hp4_n;simp only [sum_univ_four,sq] at h4;linarith
  have h51:∀ z∈S3,ab z≠(-p.1,-p.2):=fun z hz heq=>by
    obtain ⟨x,hx⟩:=p2 hz
    have h55:c4 ![x 0,x 1 - x 2,0]=(exp (((-x 2:ℝ):ℂ)*I)*z.1,
        exp (((-x 2:ℝ):ℂ)*I)*z.2):=by
      rw [← hx];apply Prod.ext
      · simp only [c4,cons_val_zero,cons_val_one,cons_val,
          ofReal_sub,sub_mul,exp_sub,ofReal_neg,neg_mul,exp_neg]
        rw [div_eq_mul_inv];ring
      · simp only [c4,cons_val_zero,cons_val_one,cons_val,
          ofReal_neg,neg_mul,exp_neg,ofReal_zero,zero_mul,exp_zero,mul_one]
        rw [mul_left_comm,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]
    have h44:ab (c4 ![x 0,x 1 - x 2,0])=ab z:=by simp only [ab,h55,hR1_S1 z hz (-x 2)]
    apply hp4_av ![x 0,x 1 - x 2]
    ext j;fin_cases j <;> simp [h29,h44,heq,p]
  let h3:ℝ→ C₂ → C₂ :=fun t z =>
    (((1 - t:ℝ):ℂ)*(ab z).1+(t:ℂ)*p.1,((1 - t:ℝ):ℂ)*(ab z).2+(t:ℂ)*p.2)
  have h6:Smooth (uncurry h3) :=
    (((cOR.comp (smConst.sub smFst)).mul (smFst.comp (h18.comp smSnd))).add
      ((cOR.comp smFst).mul smConst)).prodMk
    (((cOR.comp (smConst.sub smFst)).mul (smSnd.comp (h18.comp smSnd))).add
      ((cOR.comp smFst).mul smConst))
  have h30:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,0< f8 (h3 t z):=fun t ht z hz=>by
    by_contra hle;push Not at hle
    have h0:f8 (h3 t z)=0:=le_antisymm hle (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    simp only [f8] at h0
    have h1:(h3 t z).1=0:=normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (h3 t z).2]) (normSq_nonneg _))
    have h2:(h3 t z).2=0:=normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (h3 t z).1]) (normSq_nonneg _))
    have h35:((1 - t:ℝ):ℂ)*(ab z).1=-((t:ℂ)*p.1):=eq_neg_of_add_eq_zero_left h1
    have h36:((1 - t:ℝ):ℂ)*(ab z).2=-((t:ℂ)*p.2):=eq_neg_of_add_eq_zero_left h2
    have h56:=congr_arg normSq h35;have h57:=congr_arg normSq h36
    simp only [normSq_neg,normSq_mul,normSq_ofReal] at h56 h57
    have h45:(1 - t)*(1 - t)*(normSq (ab z).1+normSq (ab z).2) =
        t*t*(normSq p.1+normSq p.2):=by linarith
    rw [(h19 z hz).out,h23.out,mul_one,mul_one] at h45
    have h58:t=1/2:=by nlinarith [ht.1,ht.2]
    rw [h58] at h35 h36
    apply h51 z hz
    have hne:((1 - (1/2:ℝ):ℝ):ℂ)≠0:=by norm_num
    apply Prod.ext
    · exact mul_left_cancel₀ hne (by push_cast at h35 ⊢;linear_combination h35)
    · exact mul_left_cancel₀ hne (by push_cast at h36 ⊢;linear_combination h36)
  obtain ⟨pMinW,hpMinW_mem,hpMinW⟩:=(isCompact_Icc.prod j4).exists_isMinOn
    ⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩ (j7.comp h6).continuous.continuousOn
  set cW:ℝ:=f8 (h3 pMinW.1 pMinW.2)
  have h5:0< cW:=h30 pMinW.1 hpMinW_mem.1 pMinW.2 hpMinW_mem.2
  let wt:ℝ→ C₂ → C₂ :=fun t z =>
    let r:=(sqrt (d7 cW (f8 (h3 t z))))⁻¹
    ((r:ℂ)*(h3 t z).1,(r:ℂ)*(h3 t z).2)
  have h16:Smooth (uncurry wt):=by
    have h52:=cOR.comp (((d6 cW).comp (j7.comp h6)).sqrt
      (fun q=>(c8 h5 _).ne') |>.inv (fun q=>(sqrt_pos.mpr (c8 h5 _)).ne'))
    exact (h52.mul (smFst.comp h6)).prodMk (h52.mul (smSnd.comp h6))
  have h46:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,wt t z∈S3:=fun t ht z hz=>by
    have hge:cW≤ f8 (h3 t z):=by simpa [comp_apply,uncurry] using isMinOn_iff.mp hpMinW (t,z) ⟨ht,hz⟩
    have h53:=lt_of_lt_of_le h5 hge
    simp only [S3,mem_ofPred_eq,wt,b4 h5 hge,normSq_mul,normSq_ofReal]
    have hsq:=sq_sqrt h53.le
    change _*_*normSq (h3 t z).1+_*_*normSq (h3 t z).2=1
    have h45:normSq (h3 t z).1+normSq (h3 t z).2=f8 (h3 t z):=rfl
    rw [← mul_add,h45,← sq,inv_pow,hsq,inv_mul_cancel₀ h53.ne']
  let h13:C₂ → i8:=fun w=>Matrix.of ![![1,0,0],![0,w.1,-star w.2],![0,w.2,star w.1]]
  have h15:∀ w∈S3,c9 (h13 w):=fun w hw=>by
    have hcs:star w.1*w.1+star w.2*w.2=1:=by
      have hm:=starNorm
      rw [hm,hm,← ofReal_add,hw.out,ofReal_one]
    rw [c9];ext i j;simp only [mul_apply,conjTranspose_apply,sum_univ_three,h13,
      of_apply,one_apply]
    fin_cases i <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
      cons_val_zero,cons_val_one,cons_val,
      reduceEq,↓reduceIte,star_zero,star_one,star_neg,star_star,
      mul_zero,zero_mul,add_zero,zero_add,mul_one] <;>
      first | rfl | (linear_combination hcs) | ring
  obtain ⟨γP,hγP_sm,hγP_u,hγP_0,hγP_1⟩:=n2 (h15 p h23)
  let Hc:ℝ→ C₂ → i8:=fun t z=>h13 (wt t z)
  have h31:Smooth (uncurry Hc):=by
    rw [a9];intro i j;fin_cases i <;> fin_cases j <;> simp only [uncurry,Hc,h13,of_apply]
    · exact smConst
    · exact smConst
    · exact smConst
    · exact smConst
    · exact smFst.comp h16
    · exact (cCJ.comp (smSnd.comp h16)).neg
    · exact smConst
    · exact smSnd.comp h16
    · exact cCJ.comp (smFst.comp h16)
  let Hd:ℝ→ C₂ → i8:=fun t _=>γP (1 - t)
  have h47:Smooth (uncurry Hd):=hγP_sm.comp (smConst.sub smFst)
  have h37:cW≤ 1:=by
    have hle:cW≤ f8 (h3 1 (1,0)):=by simpa [comp_apply,uncurry] using isMinOn_iff.mp hpMinW (1,(1,0)) ⟨⟨zero_le_one,le_rfl⟩,by simp [S3]⟩
    have h1:h3 1 (1,0)=p:=by simp [h3]
    rw [h1,show f8 p=1 from h23.out] at hle;exact hle
  have h24:∀ z,Hc 1 z=Hd 0 z:=fun z=>by
    have h59:h3 1 z=p:=by simp [h3]
    have h60:wt 1 z=p:=by
      simp only [wt,h59,show f8 p=1 from h23.out,b4 h5 h37,sqrt_one,inv_one,
        ofReal_one,one_mul]
    simp only [Hc,Hd,h60,sub_zero,hγP_1]
  have h17:∀ z∈S3,Hb 1 z=Hc 0 z:=fun z hz=>by
    have h43:h3 0 z=ab z:=by simp [h3]
    have hge:cW≤ f8 (h3 0 z):=by simpa [comp_apply,uncurry] using isMinOn_iff.mp hpMinW (0,z) ⟨⟨le_rfl,zero_le_one⟩,hz⟩
    rw [h43,show f8 (ab z)=1 from (h19 z hz).out] at hge
    have h61:wt 0 z=ab z:=by
      simp only [wt,h43,show f8 (ab z)=1 from (h19 z hz).out,b4 h5 hge,
        sqrt_one,inv_one,ofReal_one,one_mul]
    rw [h34 z hz];simp only [Hc,h13,h61]
  let Hc':ℝ→ C₂ → i8:=fun t z =>
    Hc t z+((1 - e7 (1/8) (3/8) t:ℝ):ℂ)•(Hb 1 z - Hc 0 z)
  have h38:Smooth (uncurry Hc'):=by
    have h54:Smooth (fun p:ℝ × C₂ =>Hb 1 p.2 - Hc 0 p.2):=by
      change Smooth (fun p:ℝ × C₂ =>uncurry Hb (1,p.2) - uncurry Hc (0,p.2))
      exact (h27.comp ((smConst (c:=(1:ℝ))).prodMk smSnd)).sub
        (h31.comp ((smConst (c:=(0:ℝ))).prodMk smSnd))
    have hsc:Smooth (fun p:ℝ × C₂ =>((1 - e7 (1/8) (3/8) p.1:ℝ):ℂ)) :=
      cOR.comp (smConst.sub ((f4 _ _).comp smFst))
    exact h31.add (hsc.smul h54)
  have h39:∀ (t:ℝ) (z:C₂),z∈S3→ Hc' t z=Hc t z:=fun t z hz=>by
    simp only [Hc',h17 z hz,sub_self,smul_zero,add_zero]
  let Hcd:=m4 Hc' Hd
  let h40:=m4 Hb Hcd
  have h25:∀ z,Hc' 1 z=Hd 0 z:=fun z=>by
    simp only [Hc',e3 (by norm_num:(1/8:ℝ)< 3/8) (by norm_num:(3/8:ℝ)≤ 1),
      sub_self,ofReal_zero,zero_smul,add_zero,h24]
  have h41:Smooth (uncurry Hcd):=r5 h38 h47 h25
  have h42:∀ z,Hb 1 z=Hcd 0 z:=fun z=>by
    simp only [Hcd,x6,Hc',
      e4 (by norm_num:(1/8:ℝ)< 3/8) (by norm_num:(0:ℝ)≤ 1/8),
      sub_zero,ofReal_one,one_smul,add_sub_cancel]
  refine ⟨h40,r5 h27 h41 h42,?_,?_,?_⟩
  · intro t _ z hz
    have h21:∀ a b:ℝ,a< b→ ∀ x:ℝ,e7 a b x∈Icc (0:ℝ) 1:=fun a b _ x =>
      ⟨j9 a b x,j8 a b x⟩
    simp only [h40,Hcd,m4]
    split_ifs
    · exact h48 _ (h21 _ _ (by norm_num) _) z hz
    · rw [h39 _ z hz];exact h15 _ (h46 _ (h21 _ _ (by norm_num) _) z hz)
    · have h1:=h21 (5/8) (7/8) (by norm_num) (e7 (5/8) (7/8) t)
      exact hγP_u _ ⟨by linarith [h1.2],by linarith [h1.1]⟩
  · intro z hz
    have hD1:diagonal ![(1:ℂ),1,1]=(1:i8):=by ext i j;fin_cases i <;> fin_cases j <;> simp
    simp only [h40,x6,Hb,zero_mul,neg_zero,ofReal_zero,exp_zero,hD1,Matrix.mul_one]
  · intro z hz
    simp only [h40,Hcd,bb,Hd,sub_self,hγP_0]
lemma ag {R:C₂ → i8} (hR_sm:Smooth R) (hR_u:∀ z∈S3,c9 (R z))
    (hR_S1:∀ z∈S3,∀ α:ℝ,
      R (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=R z) :
    ∃ H:ℝ→ C₂ → i8,
      Smooth (uncurry H) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H t z)) ∧
      (∀ z∈S3,H 0 z=R z)∧(∀ z∈S3,H 1 z=1):=by
  obtain ⟨Ha,hHa_sm,hHa_u,hHa_0,hR1_S1,hR1_col0,hR1_row0⟩:=s6 hR_sm hR_u hR_S1
  obtain ⟨Hb,hHb_sm,hHb_u,hHb_0,hHb_1⟩:=u6
    (hHa_sm.comp (smConst.prodMk smId)) (fun z hz=>hHa_u 1 ⟨zero_le_one,le_rfl⟩ z hz)
    hR1_S1 hR1_col0 hR1_row0
  let Hb':ℝ→ C₂ → i8:=fun t z=>Hb t z+((1 - e7 (1/8) (3/8) t:ℝ):ℂ)•(Ha 1 z - Hb 0 z)
  have h1:Smooth (uncurry Hb'):=by
    have h3:Smooth (fun p:ℝ × C₂ =>Ha 1 p.2 - Hb 0 p.2) :=
      (hHa_sm.comp ((smConst (c:=(1:ℝ))).prodMk smSnd)).sub
        (hHb_sm.comp ((smConst (c:=(0:ℝ))).prodMk smSnd))
    have hsc:Smooth (fun p:ℝ × C₂ =>((1 - e7 (1/8) (3/8) p.1:ℝ):ℂ)) :=
      cOR.comp (smConst.sub ((f4 _ _).comp smFst))
    exact hHb_sm.add (hsc.smul h3)
  have h0:∀ t z,z∈S3→ Hb' t z=Hb t z:=fun t z hz=>by simp [Hb',hHb_0 z hz]
  have h2:∀ z,Ha 1 z=Hb' 0 z:=fun z=>by
    simp only [Hb',e4 (by norm_num:(1/8:ℝ)< 3/8) (by norm_num:(0:ℝ)≤ 1/8),
      sub_zero,ofReal_one,one_smul,add_sub_cancel]
  refine ⟨m4 Ha Hb',r5 hHa_sm h1 h2,?_,
    fun z hz=>by simp [x6,hHa_0 z hz],
    fun z hz=>by simp [bb,h0 1 z hz,hHb_1 z hz]⟩
  intro t _ z hz;simp only [m4];split_ifs
  · exact hHa_u _ ⟨j9 _ _ _,j8 _ _ _⟩ z hz
  · rw [h0 _ z hz];exact hHb_u _ ⟨j9 _ _ _,j8 _ _ _⟩ z hz
noncomputable def x9 (w:C₂):i8:=Matrix.of ![![w.1,-star w.2,0],![w.2,star w.1,0],![0,0,1]]
noncomputable def y0 (w:C₂):i8 :=
  let s:ℂ:=((sqrt (1+normSq w.1):ℝ):ℂ)
  Matrix.of ![![1,0,0],![0,w.1^2,-star w.2*s],![0,w.2*s,star (w.1^2)]]
def ah:i8:=Matrix.of ![![0,1,0],![0,0,1],![1,0,0]]
def cw:i8:=Matrix.of ![![0,1,0],![-1,0,0],![0,0,1]]
noncomputable def cd (w:C₂):i8:=x9 w*y0 w*ah
noncomputable def m7 (w:C₂):i8:=x9 w*(ah*y0 w*ahᴴ)*cw
lemma t5:Smooth x9:=by
  rw [a9];intro i j;fin_cases i <;> fin_cases j <;> simp only [x9,of_apply]
  · exact smFst
  · exact (cCJ.comp smSnd).neg
  · exact smConst
  · exact smSnd
  · exact cCJ.comp smFst
  · exact smConst
  · exact smConst
  · exact smConst
  · exact smConst
lemma t3:Smooth y0:=by
  have hs:Smooth (fun w:C₂=>((sqrt (1+normSq w.1):ℝ):ℂ)):=by
    have hns:Smooth (fun w:C₂=>normSq w.1):=by
      have heq:(fun w:C₂=>normSq w.1)=fun w=>w.1.re*w.1.re+w.1.im*w.1.im:=by ext w;simp [normSq_apply]
      rw [heq];exact ((cRE.comp smFst).mul (cRE.comp smFst)).add
        ((cIM.comp smFst).mul (cIM.comp smFst))
    exact cOR.comp ((smConst.add hns).sqrt (fun w=>by linarith [normSq_nonneg w.1]))
  rw [a9];intro i j;fin_cases i <;> fin_cases j <;> simp only [y0,of_apply]
  · exact smConst
  · exact smConst
  · exact smConst
  · exact smConst
  · exact smFst.pow 2
  · exact (cCJ.comp smSnd).neg.mul hs
  · exact smConst
  · exact smSnd.mul hs
  · exact cCJ.comp (smFst.pow 2)
lemma r4 {w:C₂} (hw:w∈S3):c9 (x9 w):=by
  have hcs:star w.1*w.1+star w.2*w.2=1:=by
    have hm:=starNorm
    rw [hm,hm,← ofReal_add,hw.out,ofReal_one]
  rw [c9];ext i j;simp only [mul_apply,conjTranspose_apply,sum_univ_three,x9,
    of_apply,one_apply]
  fin_cases i <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
    cons_val_zero,cons_val_one,cons_val,
    reduceEq,↓reduceIte,star_zero,star_one,star_neg,star_star,
    mul_zero,zero_mul,add_zero,zero_add,mul_one] <;>
    first | rfl | (linear_combination hcs) | ring
lemma r3 {w:C₂} (hw:w∈S3):c9 (y0 w):=by
  set s:ℝ:=sqrt (1+normSq w.1)
  have hs2:s^2=1+normSq w.1:=sq_sqrt (by linarith [normSq_nonneg w.1])
  have hcs:star (w.1^2)*w.1^2+star (w.2*(s:ℂ))*(w.2*(s:ℂ))=1:=by
    have hm:=starNorm
    rw [hm,hm,map_pow normSq,normSq_mul,normSq_ofReal,← sq,hs2,← ofReal_add]
    have h1:normSq w.1^2+normSq w.2*(1+normSq w.1)=1:=by
      have hS:=hw.out;nlinarith
    rw [h1,ofReal_one]
  simp only [s,star_mul',star_pow,star_def,conj_ofReal] at hcs
  rw [c9];ext i j;simp only [mul_apply,conjTranspose_apply,sum_univ_three,y0,
    of_apply,one_apply]
  fin_cases i <;> fin_cases j <;> simp only [zero_eta,mk_one,reduceFinMk,
    cons_val_zero,cons_val_one,cons_val,
    reduceEq,↓reduceIte,star_zero,star_one,star_neg,star_mul',star_pow,
    star_def,conj_ofReal,conj_conj,mul_zero,zero_mul,add_zero,zero_add,mul_one] <;>
    first | rfl | (linear_combination hcs) | ring
lemma k1:c9 ah:=by
  rw [c9];ext i j;fin_cases i <;> fin_cases j <;> simp [ah,mul_apply,sum_univ_three]
lemma bs:Smooth cd:=by
  have hm:∀ {A B:C₂ → i8},Smooth A→ Smooth B→ Smooth (fun w=>A w*B w):=fun hA hB=>by
    rw [a9];intro r c;simp only [mul_apply]
    exact ContDiff.sum fun m _=>(a9.mp hA r m).mul (a9.mp hB m c)
  exact hm (hm t5 t3) smConst
lemma z3:c9 cw:=by
  rw [c9];ext i j;fin_cases i <;> fin_cases j <;> simp [cw,mul_apply,sum_univ_three]
lemma bc {w:C₂} (hw:w∈S3):c9 (cd w) :=
  d9 (d9 (r4 hw) (r3 hw)) k1
lemma br (α:ℝ) (w:C₂) :
    cd (exp ((α:ℂ)*I)*w.1,exp ((α:ℂ)*I)*w.2) =
    cd w*diagonal ![exp (((-(2:ℤ):ℂ))*(α:ℂ)*I),
                               exp ((α:ℂ)*I),
                               exp ((α:ℂ)*I)]:=by
  set e:ℂ:=exp ((α:ℂ)*I)
  have h2:normSq e=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
  have h0:star e*e=1:=by rw [mul_comm,star_def,mul_conj,h2,ofReal_one]
  have h3:exp (((-(2:ℤ):ℂ))*(α:ℂ)*I)=star e^2:=by
    have h1:star e=exp (-((α:ℂ)*I)):=by
      rw [star_def,← exp_conj];congr 1;simp [conj_I]
    rw [h1,sq,← exp_add];congr 1;push_cast;ring
  have h1:normSq (e*w.1)=normSq w.1:=by rw [normSq_mul,h2,one_mul]
  ext r c
  simp only [cd,x9,y0,ah,h1,mul_apply,of_apply,diagonal_apply,sum_univ_three,h3]
  fin_cases r <;> fin_cases c <;> simp only [zero_eta,mk_one,reduceFinMk,
    cons_val_zero,cons_val_one,cons_val,
    reduceEq,↓reduceIte,mul_zero,zero_mul,add_zero,zero_add,
    one_mul,mul_one,star_mul',star_pow,mul_pow,neg_mul] <;>
    first
    | ring1
    | linear_combination -(w.2*(sqrt (1+normSq w.1):ℂ)*star w.2*e)*h0
    | linear_combination -(w.2*(sqrt (1+normSq w.1):ℂ)*star w.1*e)*h0
    | linear_combination -(w.1^2*star w.2*e)*h0
    | linear_combination (w.1^2*star w.1*e)*h0
lemma t8 (w:C₂) :
    let s:ℂ:=((sqrt (1+normSq w.1):ℝ):ℂ)
    m7 w 2 0=0∧m7 w 2 1=0 ∧
    m7 w 0 1=w.1^3 - ((normSq w.2:ℝ):ℂ)*s ∧
    m7 w 1 1=w.2*(w.1^2+star w.1*s):=by
  have hhm:star w.2*w.2=(normSq w.2:ℂ):=by rw [mul_comm,star_def,mul_conj]
  refine ⟨?_,?_,?_,?_⟩
  · simp [m7,x9,y0,ah,cw,mul_apply,conjTranspose_apply,Matrix.vecMul,dotProduct,sum_univ_three]
  · simp [m7,x9,y0,ah,cw,mul_apply,conjTranspose_apply,Matrix.vecMul,dotProduct,sum_univ_three]
  · simp only [m7,x9,y0,ah,cw,mul_apply,conjTranspose_apply,of_apply,
      sum_univ_three,cons_val_zero,cons_val_one,cons_val,star_zero,star_one,
      mul_zero,zero_mul,add_zero,zero_add,one_mul,mul_one,neg_mul,mul_neg]
    linear_combination -((sqrt (1+normSq w.1):ℝ):ℂ)*hhm
  · simp only [m7,x9,y0,ah,cw,mul_apply,conjTranspose_apply,of_apply,
      sum_univ_three,cons_val_zero,cons_val_one,cons_val,star_zero,star_one,
      mul_zero,zero_mul,add_zero,zero_add,one_mul,mul_one,neg_mul,mul_neg]
    ring
lemma l1 {b0 c1 c2:C₃}
    (hb0:a7 b0 b0=1) (hb0_c1:a7 b0 c1=0) (hb0_c2:a7 b0 c2=0)
    (hc1:a7 c1 c1=1) (hc2:a7 c2 c2=1) (hc12:a7 c1 c2=0)
    {v0 v1:ℝ→ C₂ → C₃ }
    (hv0_sm:Smooth (uncurry v0)) (hv1_sm:Smooth (uncurry v1))
    (hv_on:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,
      a7 (v0 h z) (v0 h z)=1∧a7 (v1 h z) (v1 h z)=1∧a7 (v0 h z) (v1 h z)=0)
    (hav:∀ h∈Icc (0:ℝ) 1,∀ z∈S3,1+a7 b0 (v0 h z)≠0)
    {F0 F1:C₂ → C₂ }
    (hF0:∀ z∈S3,F0 z=m2 b0 c1 c2 (v0 0 z) (v1 0 z))
    (hF1:∀ z∈S3,F1 z=m2 b0 c1 c2 (v0 1 z) (v1 1 z)) :
    h9 F1=h9 F0:=by
  obtain ⟨Φ,hΦ_sm,hΦ_eq,hΦ_S3⟩:=f7 hb0 hb0_c1 hb0_c2 hc1 hc2 hc12 hv0_sm hv1_sm hv_on hav
  rw [o4 (fun z hz=>by rw [hF1 z hz,← hΦ_eq 1 ⟨zero_le_one,le_rfl⟩ z hz]),
      l4 hΦ_sm hΦ_S3,
      o4 (fun z hz=>by rw [hΦ_eq 0 ⟨le_rfl,zero_le_one⟩ z hz,← hF0 z hz])]
lemma be {A:i8} (hA:c9 A) (hA2:∀ r:Fin 3,A r 2=if r=2 then 1 else 0)
    {F:C₂ → C₂ } (hF_sm:Smooth F) (hF_S3:∀ z∈S3,F z∈S3) :
    h9 (fun z=>(A 0 0*(F z).1+A 0 1*(F z).2,A 1 0*(F z).1+A 1 1*(F z).2))=h9 F:=by
  have h4:∀ c:Fin 3,A 2 c=if c=2 then 1 else 0:=fun c=>by
    by_cases hc:c=2
    · subst hc;exact hA2 2
    · have h2c:=b8.mp hA 2 c
      simp only [a7,sum_univ_three,hA2,reduceEq,↓reduceIte,star_zero,star_one,zero_mul,one_mul,
        zero_add,Ne.symm hc] at h2c
      simpa [hc] using h2c
  set a:=A 0 0;set b:=A 1 0;set c:=A 0 1;set d:=A 1 1
  have hab:normSq a+normSq b=1:=by
    have h00:=b8.mp hA 0 0
    simp only [a7,sum_univ_three,h4 0,reduceEq,↓reduceIte,star_zero,zero_mul,add_zero] at h00
    have hm:=starNorm
    change star a*a+star b*b=1 at h00;rw [hm,hm,← ofReal_add] at h00;exact_mod_cast h00
  have hab':star a*a+star b*b=1:=by
    have hm:=starNorm
    rw [hm,hm,← ofReal_add,hab,ofReal_one]
  have hcd':star c*c+star d*d=1:=by
    have h11:=b8.mp hA 1 1
    simpa [a7,sum_univ_three,h4 1] using h11
  have hor:star a*c+star b*d=0:=by
    have h01:=b8.mp hA 0 1
    simpa [a7,sum_univ_three,h4 0,h4 1] using h01
  have hor':star c*a+star d*b=0:=by
    have:=congr_arg star hor;simp only [star_add,star_mul',star_star,star_zero] at this;linear_combination this
  set h2:ℂ:=a*d - b*c
  have h3:h2=a*d - b*c:=rfl
  have h10:‖h2‖=1:=by
    have hns:(normSq h2:ℂ)=1:=by
      rw [← mul_conj,← star_def];simp only [h2,star_sub,star_mul']
      linear_combination (star c*c+star d*d)*hab'+hcd' - (star c*a+star d*b)*hor
    have hR:normSq h2=1:=by exact_mod_cast hns
    have hsq:‖h2‖^2=1:=by rw [sq_norm,hR]
    nlinarith [norm_nonneg h2]
  have h6:exp ((arg h2:ℂ)*I)=h2:=by
    have:=norm_mul_exp_arg_mul_I h2;rw [h10,ofReal_one,one_mul] at this;exact this
  have h5:c=-star b*h2∧d=star a*h2 :=
    ⟨by linear_combination -c*hab'+a*hor+star b*h3,
     by linear_combination -d*hab'+b*hor - star a*h3⟩
  obtain ⟨x,hx⟩:=p2 (z:=(a,b)) hab
  let r:=x 0;let α:=x 1;let β:=x 2;let θ:=arg h2
  let Φ:ℝ→ C₂ → C₂ :=fun t z =>
    let ct:ℂ:=(cos (t*r):ℂ)*exp (((t*α:ℝ):ℂ)*I)
    let st:ℂ:=(sin (t*r):ℂ)*exp (((t*β:ℝ):ℂ)*I)
    let dt:ℂ:=exp (((t*θ:ℝ):ℂ)*I)
    (ct*(F z).1+(-star st*dt)*(F z).2,st*(F z).1+(star ct*dt)*(F z).2)
  have hΦ_sm:Smooth (uncurry Φ):=by
    have hct:Smooth (fun p:ℝ × C₂ =>(cos (p.1*r):ℂ)*exp (((p.1*α:ℝ):ℂ)*I)) :=
      (cOR.comp (contDiff_cos.comp (smFst.mul smConst))).mul
        (contDiff_exp.comp ((cOR.comp (smFst.mul smConst)).mul smConst))
    have hst:Smooth (fun p:ℝ × C₂ =>(sin (p.1*r):ℂ)*exp (((p.1*β:ℝ):ℂ)*I)) :=
      (cOR.comp (contDiff_sin.comp (smFst.mul smConst))).mul
        (contDiff_exp.comp ((cOR.comp (smFst.mul smConst)).mul smConst))
    have hdt:Smooth (fun p:ℝ × C₂ =>exp (((p.1*θ:ℝ):ℂ)*I)) :=
      contDiff_exp.comp ((cOR.comp (smFst.mul smConst)).mul smConst)
    have hF1:Smooth (fun p:ℝ × C₂ =>(F p.2).1):=smFst.comp (hF_sm.comp smSnd)
    have hF2:Smooth (fun p:ℝ × C₂ =>(F p.2).2):=smSnd.comp (hF_sm.comp smSnd)
    exact ((hct.mul hF1).add (((cCJ.comp hst).neg.mul hdt).mul hF2)).prodMk
      ((hst.mul hF1).add (((cCJ.comp hct).mul hdt).mul hF2))
  have hΦ_S3:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,Φ t z∈S3:=fun t _ z hz=>by
    set ct:ℂ:=(cos (t*r):ℂ)*exp (((t*α:ℝ):ℂ)*I)
    set st:ℂ:=(sin (t*r):ℂ)*exp (((t*β:ℝ):ℂ)*I)
    set dt:ℂ:=exp (((t*θ:ℝ):ℂ)*I)
    have hcs:star ct*ct+star st*st=1:=by
      have h1:normSq ct+normSq st=1:=by simpa [c4,ct,st] using (i0 ![t*r,t*α,t*β]).out
      have hm:=starNorm
      rw [hm,hm,← ofReal_add,h1,ofReal_one]
    have hdn:star dt*dt=1:=by
      rw [mul_comm,star_def,mul_conj,← sq_norm,norm_exp_ofReal_mul_I,one_pow,ofReal_one]
    have hFn:star (F z).1*(F z).1+star (F z).2*(F z).2=1:=by
      have hm:=starNorm
      rw [hm,hm,← ofReal_add,(hF_S3 z hz).out,ofReal_one]
    have hC:((normSq (Φ t z).1+normSq (Φ t z).2:ℝ):ℂ)=1:=by
      have hm:∀ u:ℂ,(normSq u:ℂ)=star u*u:=fun u=>by rw [mul_comm,star_def,mul_conj]
      rw [ofReal_add,hm,hm]
      change star (ct*(F z).1+(-star st*dt)*(F z).2)*(ct*(F z).1+(-star st*dt)*(F z).2) +
        star (st*(F z).1+(star ct*dt)*(F z).2)*(st*(F z).1+(star ct*dt)*(F z).2)=1
      simp only [star_add,star_mul',star_neg,star_star]
      linear_combination (star (F z).1*(F z).1+star (F z).2*(F z).2*(star dt*dt))*hcs +
        (star (F z).2*(F z).2)*hdn+hFn
    exact_mod_cast hC
  have h1:Φ 1=fun z=>(A 0 0*(F z).1+A 0 1*(F z).2,A 1 0*(F z).1+A 1 1*(F z).2):=by
    have ha:(cos r:ℂ)*exp ((α:ℂ)*I)=a:=by simpa [c4,r,α] using congr_arg Prod.fst hx
    have hb:(sin r:ℂ)*exp ((β:ℂ)*I)=b:=by simpa [c4,r,β] using congr_arg Prod.snd hx
    ext z <;> simp only [Φ,one_mul,ha,hb,θ,h6,h5.1,h5.2,a,b,c,d]
  have h0:Φ 0=F:=by ext z <;> simp [Φ]
  rw [← h1,l4 hΦ_sm hΦ_S3,h0]
lemma z7 {b0 c1 c2:C₃}
    (hb0_u:a7 b0 b0=1) (hb0_c1:a7 b0 c1=0) (hb0_c2:a7 b0 c2=0)
    (hc1_u:a7 c1 c1=1) (hc2_u:a7 c2 c2=1) (hc12:a7 c1 c2=0)
    (hb0_2_ne:b0 2≠0) {k:ℤ} (hk0:k≠0)
    {F:C₂ → C₂ }
    (hF_eq:∀ z∈S3,F z=m2 b0 c1 c2
      (fun r=>m7 (l9 k z) r 0) (fun r=>m7 (l9 k z) r 1)) :
    h9 F=-(((3*k)*k:ℤ):ℝ)*(2*pi^2):=by
  have h73 := @smoothProduct
  let e2':C₃:=fun j=>if j=2 then b0 2/(‖b0 2‖:ℂ) else 0
  have h19:a7 e2' e2'=1:=by
    have hn:‖b0 2/(‖b0 2‖:ℂ)‖=1:=by
      rw [norm_div,norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hb0_2_ne)]
    rw [c5]
    simp only [sum_univ_three,e2',reduceEq,↓reduceIte,normSq_zero,zero_add]
    rw [← sq_norm,hn,one_pow,ofReal_one]
  have hb0_e2':a7 b0 e2'=(‖b0 2‖:ℂ):=by
    have hne:(‖b0 2‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hb0_2_ne
    simp only [a7,sum_univ_three,e2',reduceEq,↓reduceIte,mul_zero,zero_add]
    rw [mul_div_assoc',mul_comm (star (b0 2)),star_def,mul_conj,← sq_norm,
      ofReal_pow,sq,mul_div_cancel_right₀ _ hne]
  have h12:1+a7 b0 e2'≠0:=by
    rw [hb0_e2'];have h18:(0:ℝ)< 1+‖b0 2‖:=by linarith [norm_pos_iff.mpr hb0_2_ne]
    have:(1:ℂ)+(‖b0 2‖:ℂ)=((1+‖b0 2‖:ℝ):ℂ):=by push_cast;ring
    rw [this];exact_mod_cast h18.ne'
  let h16:ℝ→ C₃ :=fun t=>((1 - t:ℝ):ℂ)•b0+(t:ℂ)•e2'
  have h23:Smooth h16 :=
    ((cOR.comp (smConst.sub smId)).smul smConst).add
      ((cOR.comp smId).smul smConst)
  obtain ⟨tMB,htMB_mem,htMB⟩:=isCompact_Icc.exists_isMinOn ⟨0,le_rfl,zero_le_one⟩ (g0 h23).continuous.continuousOn
  set cMB:ℝ:=∑ j:Fin 3,normSq (h16 tMB j)
  have h13:0< cMB:=(k8 hb0_u h19 h12 htMB_mem).1
  let h4:ℝ→ C₃ :=fun t=>(((sqrt (d7 cMB (∑ j:Fin 3,normSq (h16 t j))))⁻¹:ℝ):ℂ)•h16 t
  have h14:Smooth h4 :=
    (cOR.comp (((d6 cMB).comp (g0 h23)).sqrt
      (fun t=>(c8 h13 _).ne') |>.inv (fun t=>(sqrt_pos.mpr (c8 h13 _)).ne'))).smul h23
  have h24:∀ t∈Icc (0:ℝ) 1,a7 (h4 t) (h4 t)=1:=fun t ht=>by
    have hge:=isMinOn_iff.mp htMB t ht;have h18:=(k8 hb0_u h19 h12 ht).1
    rw [c5];simp only [h4,b4 h13 hge,Pi.smul_apply,smul_eq_mul,
      normSq_mul,normSq_ofReal,← mul_sum]
    have hsq:=sq_sqrt h18.le
    have h1:(sqrt (∑ j:Fin 3,normSq (h16 t j)))⁻¹ *
        (sqrt (∑ j:Fin 3,normSq (h16 t j)))⁻¹*(∑ j:Fin 3,normSq (h16 t j))=1:=by
      rw [← sq,inv_pow,hsq,inv_mul_cancel₀ h18.ne']
    rw [h1,ofReal_one]
  have h20:∀ t∈Icc (0:ℝ) 1,1+a7 b0 (h4 t)≠0:=fun t ht=>by
    have hge:=isMinOn_iff.mp htMB t ht
    simpa only [h4,b4 h13 hge] using (k8 hb0_u h19 h12 ht).2
  have h37:∀ t∈Icc (0:ℝ) 1,h4 t 2≠0:=fun t ht=>by
    have hge:=isMinOn_iff.mp htMB t ht;have h18:=(k8 hb0_u h19 h12 ht).1
    have h79:(((sqrt (∑ j:Fin 3,normSq (h16 t j)))⁻¹:ℝ):ℂ)≠0:=by
      exact_mod_cast (inv_pos.mpr (sqrt_pos.mpr h18)).ne'
    simp only [h4,b4 h13 hge,Pi.smul_apply,smul_eq_mul]
    refine mul_ne_zero h79 ?_
    have h80:0< (1 - t)+t/‖b0 2‖:=by
      have h1:0< ‖b0 2‖:=norm_pos_iff.mpr hb0_2_ne
      have hle:‖b0 2‖≤ 1:=by
        have hsq:normSq (b0 2)≤ 1:=by
          have hs:∑ j:Fin 3,normSq (b0 j)=1:=by have:=hb0_u;rw [c5] at this;exact_mod_cast this
          rw [← hs];exact single_le_sum (fun m _=>normSq_nonneg _) (mem_univ 2)
        have h2:‖b0 2‖^2≤ 1:=by rwa [sq_norm]
        nlinarith [norm_nonneg (b0 2)]
      have g35:1≤ 1/‖b0 2‖:=(one_le_div h1).mpr hle
      nlinarith [ht.1,ht.2,show t/‖b0 2‖=t*(1/‖b0 2‖) by ring]
    have h98:h16 t 2=((((1 - t)+t/‖b0 2‖:ℝ):ℂ))*b0 2:=by
      simp only [h16,e2',Pi.add_apply,Pi.smul_apply,smul_eq_mul,↓reduceIte];push_cast;ring
    rw [h98];exact mul_ne_zero (by exact_mod_cast h80.ne') hb0_2_ne
  have h25:Smooth (fun t:ℝ=>1+a7 b0 (h4 t)):=smConst.add (g4 smConst h14)
  have h53:Smooth (fun t:ℝ=>normSq (1+a7 b0 (h4 t))):=by
    have heq:(fun t:ℝ=>normSq (1+a7 b0 (h4 t))) =
        fun t=>(1+a7 b0 (h4 t)).re*(1+a7 b0 (h4 t)).re +
                 (1+a7 b0 (h4 t)).im*(1+a7 b0 (h4 t)).im:=by ext t;simp [normSq_apply]
    rw [heq];exact ((cRE.comp h25).mul (cRE.comp h25)).add
      ((cIM.comp h25).mul (cIM.comp h25))
  obtain ⟨tMD,htMD_mem,htMD⟩:=isCompact_Icc.exists_isMinOn ⟨0,le_rfl,zero_le_one⟩ h53.continuous.continuousOn
  set cMD:ℝ:=normSq (1+a7 b0 (h4 tMD))
  have h38:0< cMD:=normSq_pos.mpr (h20 tMD htMD_mem)
  let h57:ℝ→ ℂ:=fun t=>star (1+a7 b0 (h4 t))*(((d7 cMD (normSq (1+a7 b0 (h4 t))))⁻¹:ℝ):ℂ)
  have h54:Smooth h57 :=
    (cCJ.comp h25).mul
      (cOR.comp (((d6 cMD).comp h53).inv (fun t=>(c8 h38 _).ne')))
  let Ub:ℝ→ i8:=fun t=>Matrix.of fun r c =>
    let x:C₃:=single c 1
    let vx:=a7 (h4 t) x
    let xp:=x - vx•h4 t
    (vx•b0+xp - (a7 b0 xp*h57 t)•(h4 t+b0)) r
  have h81:Smooth Ub:=by
    rw [a9];intro r c
    let x:C₃:=single c 1
    have hvx:=g4 h14 (smConst (c:=x))
    have hxp:Smooth (fun t:ℝ=>x - a7 (h4 t) x•h4 t) :=
      (smConst (c:=x)).sub (hvx.smul h14)
    exact (contDiff_pi.mp (((hvx.smul smConst).add hxp).sub (((g4 smConst hxp).mul h54).smul (h14.add smConst)))) r
  have h32:∀ t∈Icc (0:ℝ) 1,Ub t=s9 b0 (h4 t):=fun t ht=>by
    have hge:=isMinOn_iff.mp htMD t ht
    ext r c;simp only [Ub,s9,k2,of_apply,h57,b4 h38 hge,Complex.inv_def,star_def]
  have h58:∀ t∈Icc (0:ℝ) 1,c9 (Ub t):=fun t ht=>by
    rw [h32 t ht];exact w2 hb0_u (h24 t ht) (h20 t ht)
  have h59:h4 0=b0:=by
    have h0I:=zeroInUnit
    have hge:cMB≤ ∑ j:Fin 3,normSq (h16 0 j):=isMinOn_iff.mp htMB 0 h0I
    have h39:h16 0=b0:=by simp [h16]
    have hns:∑ j:Fin 3,normSq (b0 j)=1:=by have:=hb0_u;rw [c5] at this;exact_mod_cast this
    rw [h39,hns] at hge
    simp only [h4,h39,hns,b4 h13 hge,sqrt_one,inv_one,ofReal_one,one_smul]
  have h40:h4 1=e2':=by
    have h1I:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
    have hge:cMB≤ ∑ j:Fin 3,normSq (h16 1 j):=isMinOn_iff.mp htMB 1 h1I
    have h41:h16 1=e2':=by simp [h16]
    have hns:∑ j:Fin 3,normSq (e2' j)=1:=by have:=h19;rw [c5] at this;exact_mod_cast this
    rw [h41,hns] at hge
    simp only [h4,h41,hns,b4 h13 hge,sqrt_one,inv_one,ofReal_one,one_smul]
  have h99:Ub 0=1:=by rw [h32 0 ⟨le_rfl,zero_le_one⟩,h59,ci hb0_u]
  have g1:Ub 1=s9 b0 e2':=by rw [h32 1 ⟨zero_le_one,le_rfl⟩,h40]
  let H4:ℝ→ C₂ → i8:=fun t z=>Ub t*m7 (l9 k z)
  have h50:Smooth m7:=by
    have hm:∀ {A B:C₂ → i8},Smooth A→ Smooth B→ Smooth (fun w=>A w*B w):=fun hA hB=>by
      rw [a9];intro r c;simp only [mul_apply]
      exact ContDiff.sum fun m _=>(a9.mp hA r m).mul (a9.mp hB m c)
    exact hm (hm t5 (hm (hm smConst t3) smConst)) smConst
  have h22:∀ w∈S3,c9 (m7 w):=fun w hw =>
    d9 (d9 (r4 hw)
      (d9 (d9 k1 (r3 hw)) (g7 k1))) z3
  have h60:Smooth (uncurry H4):=h73 (h81.comp smFst) ((h50.comp (m5 k)).comp smSnd)
  have h61:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H4 t z):=fun t ht z hz =>
    d9 (h58 t ht) (h22 _ (r6 k hz))
  let h28:ℝ→ C₂ → C₃ :=fun t z r=>H4 t z r 0
  let h29:ℝ→ C₂ → C₃ :=fun t z r=>H4 t z r 1
  have h62:Smooth (uncurry h28):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h60 r 0
  have h63:Smooth (uncurry h29):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h60 r 1
  have h82:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
      a7 (h28 t z) (h28 t z)=1∧a7 (h29 t z) (h29 t z)=1∧a7 (h28 t z) (h29 t z)=0:=fun t ht z hz =>
    ⟨by simpa [h28] using b8.mp (h61 t ht z hz) 0 0,
     by simpa [h29] using b8.mp (h61 t ht z hz) 1 1,
     by simpa [h28,h29] using b8.mp (h61 t ht z hz) 0 1⟩
  have h30:∀ t∈Icc (0:ℝ) 1,∀ x:C₃,a7 b0 ((Ub t).mulVec x)=a7 (h4 t) x:=fun t ht x=>by
    have g2:(Ub t).mulVec (h4 t)=b0:=by
      rw [h32 t ht,l6,w8 hb0_u (h24 t ht) (h20 t ht)]
    rw [← g2];exact n7 (h58 t ht) (h4 t) x
  have h83:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,1+a7 b0 (h28 t z)≠0:=fun t ht z hz h0=>by
    let mc0:C₃:=fun r=>m7 (l9 k z) r 0
    have h64:h28 t z=(Ub t).mulVec mc0:=by ext r;simp [h28,H4,mc0,mulVec,dotProduct,mul_apply]
    rw [h64,h30 t ht mc0] at h0
    have hre:(a7 (h4 t) mc0).re=-1:=by
      have:=congr_arg Complex.re h0;simp only [add_re,Complex.one_re,zero_re] at this;linarith
    have h84:a7 mc0 mc0=1:=by simpa [mc0] using b8.mp (h22 _ (r6 k hz)) 0 0
    have g10:∑ j:Fin 3,normSq (h4 t j+mc0 j)=0:=by
      have h1:a7 (h4 t+mc0) (h4 t+mc0)=0:=by
        have g22:a7 (h4 t+mc0) (h4 t+mc0)=a7 (h4 t) (h4 t)+a7 (h4 t) mc0+star (a7 (h4 t) mc0)+a7 mc0 mc0:=by
          simp only [a7,Pi.add_apply,star_add,add_mul,mul_add,sum_add_distrib,star_sum,star_mul',star_star]
          have g11:∑ j:Fin 3,star (mc0 j)*h4 t j=∑ j:Fin 3,h4 t j*star (mc0 j):=sum_congr rfl fun j _=>mul_comm _ _
          rw [g11];ring
        rw [g22,h24 t ht,h84]
        have g23:a7 (h4 t) mc0+star (a7 (h4 t) mc0)=(2*(a7 (h4 t) mc0).re:ℂ):=by exact Complex.ext (by simp;ring) (by simp)
        rw [add_assoc (1:ℂ),g23,hre];push_cast;ring
      rw [c5] at h1;exact_mod_cast h1
    have h65:h4 t 2+mc0 2=0:=by
      refine normSq_eq_zero.mp (le_antisymm ?_ (normSq_nonneg _))
      rw [← g10]
      exact single_le_sum (f:=fun m=>normSq (h4 t m+mc0 m))
        (fun m _=>normSq_nonneg _) (mem_univ 2)
    have h85:mc0 2=0:=(t8 (l9 k z)).1
    rw [h85,add_zero] at h65
    exact h37 t ht h65
  let h33:C₂ → C₂ :=fun w =>
    let s:ℂ:=((sqrt (1+normSq w.1):ℝ):ℂ)
    (w.1^3 - ((normSq w.2:ℝ):ℂ)*s,w.2*(w.1^2+star w.1*s))
  have h26:Smooth h33:=by
    have h74:Smooth (fun w:C₂=>normSq w.1):=by
      have heq:(fun w:C₂=>normSq w.1)=fun w=>w.1.re*w.1.re+w.1.im*w.1.im:=by ext w;simp [normSq_apply]
      rw [heq];exact ((cRE.comp smFst).mul (cRE.comp smFst)).add
        ((cIM.comp smFst).mul (cIM.comp smFst))
    have g24:Smooth (fun w:C₂=>normSq w.2):=by
      have heq:(fun w:C₂=>normSq w.2)=fun w=>w.2.re*w.2.re+w.2.im*w.2.im:=by ext w;simp [normSq_apply]
      rw [heq];exact ((cRE.comp smSnd).mul (cRE.comp smSnd)).add
        ((cIM.comp smSnd).mul (cIM.comp smSnd))
    have hs:Smooth (fun w:C₂=>((sqrt (1+normSq w.1):ℝ):ℂ)) :=
      cOR.comp ((smConst.add h74).sqrt (fun w=>by linarith [normSq_nonneg w.1]))
    exact ((smFst.pow 3).sub ((cOR.comp g24).mul hs)).prodMk
      (smSnd.mul ((smFst.pow 2).add ((cCJ.comp smFst).mul hs)))
  have h42:∀ w∈S3,h33 w∈S3:=fun w hw=>by
    have h11:=b8.mp (h22 w hw) 1 1
    have ⟨_,h21,h01,h11'⟩:=t8 w
    simp only [c5,sum_univ_three,h21,h01,h11',normSq_zero,add_zero,↓reduceIte] at h11
    simp only [S3,mem_ofPred_eq,h33]
    exact_mod_cast h11
  let h75:i8:=Matrix.of fun r c=>match c with | 0=>c1 r | 1=>c2 r | 2=>b0 r
  have h76:c9 h75:=by
    rw [b8];intro i j
    have h51:a7 c1 b0=0:=by rw [← d3,hb0_c1,star_zero]
    have h52:a7 c2 b0=0:=by rw [← d3,hb0_c2,star_zero]
    have h86:a7 c2 c1=0:=by rw [← d3,hc12,star_zero]
    fin_cases i <;> fin_cases j <;> simp only [h75,of_apply,↓reduceIte]
    · exact hc1_u
    · exact hc12
    · exact h51
    · exact h86
    · exact hc2_u
    · exact h52
    · exact hb0_c1
    · exact hb0_c2
    · exact hb0_u
  let D2:i8:=diagonal ![1,1,b0 2/(‖b0 2‖:ℂ)]
  have g12:c9 D2:=by
    have hn:star (b0 2/(‖b0 2‖:ℂ))*(b0 2/(‖b0 2‖:ℂ))=1:=by
      rw [mul_comm,star_def,mul_conj,← sq_norm,norm_div,norm_real,
        Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hb0_2_ne),one_pow,ofReal_one]
    simp only [star_def,map_div₀,conj_ofReal] at hn
    ext i j;simp only [D2,mul_apply,conjTranspose_apply,diagonal_apply,one_apply,sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [hn]
  let A2:i8:=h75ᴴ*Ub 1*D2
  have g13:c9 A2:=d9 (d9 (g7 h76) (h58 1 ⟨zero_le_one,le_rfl⟩)) g12
  have h66:∀ r:Fin 3,A2 r 2=if r=2 then 1 else 0:=by
    have g25:A2.mulVec (single 2 1)=single 2 1:=by
      have g26:D2.mulVec (single 2 1)=e2':=by ext r;fin_cases r <;> simp [D2,e2',mulVec,dotProduct,sum_univ_three]
      have h87:(Ub 1).mulVec e2'=b0:=by rw [g1,l6,w8 hb0_u h19 h12]
      have h51:a7 c1 b0=0:=by rw [← d3,hb0_c1,star_zero]
      have h52:a7 c2 b0=0:=by rw [← d3,hb0_c2,star_zero]
      have h0':∑ j:Fin 3,(starRingEnd ℂ) (c1 j)*b0 j=0:=by simpa [a7,star_def] using h51
      have h1':∑ j:Fin 3,(starRingEnd ℂ) (c2 j)*b0 j=0:=by simpa [a7,star_def] using h52
      have h2':∑ j:Fin 3,(starRingEnd ℂ) (b0 j)*b0 j=1:=by simpa [a7,star_def] using hb0_u
      have h88:h75ᴴ.mulVec b0=single 2 1:=by
        ext r;fin_cases r <;> simp [h75,mulVec,dotProduct,conjTranspose_apply,h0',h1',h2']
      rw [show A2=h75ᴴ*(Ub 1*D2) from Matrix.mul_assoc _ _ _,← mulVec_mulVec,← mulVec_mulVec,g26,h87,h88]
    intro r;have hr:=congr_fun g25 r;simpa [mulVec,dotProduct,single_apply] using hr
  let Fq:C₂ → C₂ :=fun z=>h33 (l9 k z)
  let FAq:C₂ → C₂ :=fun z=>(A2 0 0*(Fq z).1+A2 0 1*(Fq z).2,A2 1 0*(Fq z).1+A2 1 1*(Fq z).2)
  have h55:h9 FAq=h9 F:=by
    refine l1 hb0_u hb0_c1 hb0_c2 hc1_u hc2_u hc12 h62 h63 h82 h83 ?_ ?_
    · intro z hz
      have g27:H4 0 z=m7 (l9 k z):=by simp [H4,h99]
      rw [hF_eq z hz];simp only [h28,h29,g27]
    · intro z hz
      have h1I:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
      let mc1:C₃:=fun r=>m7 (l9 k z) r 1
      have h43:h29 1 z=(Ub 1).mulVec mc1:=by ext r;simp [h29,H4,mc1,mulVec,dotProduct,mul_apply]
      have h44:a7 b0 (h29 1 z)=0:=by
        rw [h43,h30 1 h1I mc1,h40]
        simp [a7,sum_univ_three,e2',mc1,(t8 (l9 k z)).2.1]
      have h77:mc1=(Fq z).1•single 0 1+(Fq z).2•single 1 1:=by
        have ⟨_,h21,h01,h11'⟩:=t8 (l9 k z)
        ext j;fin_cases j <;> simp [mc1,Fq,h33,h01,h11',h21]
      have h67:∀ i:Fin 2,a7 (match i with | 0=>c1 | 1=>c2) ((Ub 1).mulVec mc1) =
          A2 i.castSucc 0*(Fq z).1+A2 i.castSucc 1*(Fq z).2:=fun i=>by
        have hmv:∀ m:Fin 2,a7 (match i with | 0=>c1 | 1=>c2) ((Ub 1).mulVec (single m.castSucc 1)) =
            A2 i.castSucc m.castSucc:=fun m=>by
          have g28:D2.mulVec (single m.castSucc 1)=single m.castSucc 1:=by
            ext r;fin_cases m <;> fin_cases r <;> simp [D2,mulVec,dotProduct,sum_univ_three]
          have h1:A2 i.castSucc m.castSucc=(h75ᴴ.mulVec ((Ub 1).mulVec (single m.castSucc 1))) i.castSucc:=by
            have hm1:A2.mulVec (single m.castSucc 1)=h75ᴴ.mulVec ((Ub 1).mulVec (single m.castSucc 1)):=by
              rw [show A2=h75ᴴ*(Ub 1*D2) from Matrix.mul_assoc _ _ _,← mulVec_mulVec,← mulVec_mulVec,g28]
            have:=congr_fun hm1 i.castSucc
            simpa [mulVec,dotProduct,single_apply] using this
          rw [h1];fin_cases i <;> simp [h75,mulVec,dotProduct,conjTranspose_apply,a7]
        have hc0:(0:Fin 2).castSucc=(0:Fin 3):=rfl
        have hc1:(1:Fin 2).castSucc=(1:Fin 3):=rfl
        rw [h77,mulVec_add,mulVec_smul,mulVec_smul,d5,
          b5,b5,← hc0,← hc1,hmv 0,hmv 1,hc0,hc1];ring
      simp only [m2,w4,h44,zero_mul,zero_smul,sub_zero,FAq]
      rw [h43]
      exact Prod.ext (h67 0).symm (h67 1).symm
  have h56:h9 FAq=h9 Fq :=
    be g13 h66 (h26.comp (m5 k)) (fun z hz=>h42 _ (r6 k hz))
  let h5:ℝ→ C₂ → C₂ :=fun t w =>
    (((1 - t:ℝ):ℂ)*(h33 w).1+(t:ℂ)*w.1^3,((1 - t:ℝ):ℂ)*(h33 w).2+(t:ℂ)*w.2)
  have h45:Smooth (uncurry h5) :=
    (((cOR.comp (smConst.sub smFst)).mul (smFst.comp (h26.comp smSnd))).add
      ((cOR.comp smFst).mul ((smFst.comp smSnd).pow 3))).prodMk
    (((cOR.comp (smConst.sub smFst)).mul (smSnd.comp (h26.comp smSnd))).add
      ((cOR.comp smFst).mul (smSnd.comp smSnd)))
  have h68:∀ t∈Icc (0:ℝ) 1,∀ w∈S3,0< f8 (h5 t w):=by
    intro t ht w hw
    by_contra hle;push Not at hle
    have h0:f8 (h5 t w)=0:=le_antisymm hle (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    simp only [f8] at h0
    have h89:(h5 t w).1=0:=normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (h5 t w).2]) (normSq_nonneg _))
    have g14:(h5 t w).2=0:=normSq_eq_zero.mp (le_antisymm (by linarith [normSq_nonneg (h5 t w).1]) (normSq_nonneg _))
    set s:ℝ:=sqrt (1+normSq w.1)
    have h34:0< s:=sqrt_pos.mpr (by linarith [normSq_nonneg w.1])
    have h1:w.1^3=(((1 - t)*normSq w.2*s:ℝ):ℂ):=by
      simp only [h5,h33] at h89;push_cast at h89 ⊢;linear_combination h89
    have h90:w.2≠0:=fun hw2=>by
      have h1':normSq w.1=1:=by have:=hw.out;simp only [hw2,normSq_zero,add_zero] at this;exact this
      have h69:w.1^3=0:=by rw [h1];simp [hw2]
      have g15:normSq (w.1^3)=0:=by rw [h69,normSq_zero]
      rw [map_pow normSq,h1',one_pow] at g15;exact one_ne_zero g15
    have h2':((1 - t:ℝ):ℂ)*(w.1^2+star w.1*(s:ℂ))+(t:ℂ)=0:=by
      have g29:w.2*(((1 - t:ℝ):ℂ)*(w.1^2+star w.1*(s:ℂ))+(t:ℂ))=0:=by
        simp only [h5,h33] at g14;linear_combination g14
      exact (mul_eq_zero.mp g29).resolve_left h90
    have h2w:((1 - t:ℝ):ℂ)*(w.1^3+(normSq w.1:ℂ)*(s:ℂ))+(t:ℂ)*w.1=0:=by
      have hm:star w.1*w.1=(normSq w.1:ℂ):=by rw [mul_comm,star_def,mul_conj]
      linear_combination w.1*h2' - ((1 - t:ℝ):ℂ)*(s:ℂ)*hm
    rw [h1] at h2w
    by_cases ht0:t=0
    · subst ht0
      have h91:normSq w.2+normSq w.1=1:=by linarith [hw.out]
      have g16:(normSq w.2:ℂ)+(normSq w.1:ℂ)=1:=by exact_mod_cast h91
      have hR:s=0:=by
        have hC:(s:ℂ)=0:=by push_cast at h2w;linear_combination h2w - (s:ℂ)*g16
        exact_mod_cast hC
      linarith
    · have h92:0< t:=lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have him:t*w.1.im=0:=by
        have:=congr_arg Complex.im h2w
        simp only [add_im,mul_im,ofReal_re,ofReal_im,zero_mul,mul_zero,
          add_zero,zero_add,zero_im] at this
        exact this
      have h93:w.1.im=0:=(mul_eq_zero.mp him).resolve_left h92.ne'
      have h31:w.1=(w.1.re:ℂ):=Complex.ext rfl (by simp [h93])
      have h94:w.1.re^3=(1 - t)*normSq w.2*s:=by
        rw [h31,← ofReal_pow] at h1;exact_mod_cast h1
      have g30:0≤ w.1.re:=by
        have hnn:0≤ w.1.re^3:=by rw [h94];exact mul_nonneg (mul_nonneg (by linarith [ht.2]) (normSq_nonneg _)) h34.le
        by_contra hlt;push Not at hlt
        have g36:w.1.re^3< 0:=by
          rw [show w.1.re^3=w.1.re*w.1.re^2 by ring]
          exact mul_neg_of_neg_of_pos hlt (sq_pos_of_neg hlt)
        linarith
      have g37:(1 - t)*((1 - t)*normSq w.2*s+normSq w.1*s)+t*w.1.re=0:=by
        have:=congr_arg Complex.re h2w
        simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,mul_zero,
          sub_zero,zero_re] at this
        exact this
      have h46:w.1.re=0:=by
        have g31:0≤ (1 - t)*((1 - t)*normSq w.2*s+normSq w.1*s) :=
          mul_nonneg (by linarith [ht.2]) (add_nonneg (mul_nonneg (mul_nonneg (by linarith [ht.2]) (normSq_nonneg _)) h34.le)
            (mul_nonneg (normSq_nonneg _) h34.le))
        nlinarith
      have h69:w.1=0:=by rw [h31,h46,ofReal_zero]
      by_cases ht1:t=1
      · subst ht1;simp at h2'
      · have g32:0< 1 - t:=lt_of_le_of_ne (by linarith [ht.2]) (fun h=>ht1 (by linarith))
        have g17:normSq w.2=1:=by have:=hw.out;simp only [h69,normSq_zero,zero_add] at this;exact this
        rw [h46,g17] at h94;simp only [zero_pow (by decide:(3:ℕ)≠0),mul_one] at h94
        linarith [mul_pos g32 h34]
  obtain ⟨pMinQ,hpMinQ_mem,hpMinQ⟩:=(isCompact_Icc.prod j4).exists_isMinOn
    ⟨(0,(1,0)),⟨le_rfl,zero_le_one⟩,by simp [S3]⟩ (j7.comp h45).continuous.continuousOn
  set cQ:ℝ:=f8 (h5 pMinQ.1 pMinQ.2)
  have h15:0< cQ:=h68 pMinQ.1 hpMinQ_mem.1 pMinQ.2 hpMinQ_mem.2
  let Ψ:ℝ→ C₂ → C₂ :=fun t z =>
    let v:=h5 t (l9 k z)
    let r:=(sqrt (d7 cQ (f8 v)))⁻¹
    ((r:ℂ)*v.1,(r:ℂ)*v.2)
  have hΨ_sm:Smooth (uncurry Ψ):=by
    have h70:Smooth (fun p:ℝ × C₂ =>h5 p.1 (l9 k p.2)) :=
      h45.comp (smFst.prodMk ((m5 k).comp smSnd))
    have g18:=cOR.comp (((d6 cQ).comp (j7.comp h70)).sqrt
      (fun q=>(c8 h15 _).ne') |>.inv (fun q=>(sqrt_pos.mpr (c8 h15 _)).ne'))
    exact (g18.mul (smFst.comp h70)).prodMk (g18.mul (smSnd.comp h70))
  have hΨ_S3:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,Ψ t z∈S3:=fun t ht z hz=>by
    have hge:cQ≤ f8 (h5 t (l9 k z)):=by simpa [comp_apply,uncurry] using isMinOn_iff.mp hpMinQ (t,l9 k z) ⟨ht,r6 k hz⟩
    have h18:=lt_of_lt_of_le h15 hge
    simp only [S3,mem_ofPred_eq,Ψ,b4 h15 hge,normSq_mul,normSq_ofReal]
    have hsq:=sq_sqrt h18.le
    change _*_*normSq (h5 t (l9 k z)).1+_*_*normSq (h5 t (l9 k z)).2=1
    have h91:normSq (h5 t (l9 k z)).1+normSq (h5 t (l9 k z)).2=f8 (h5 t (l9 k z)):=rfl
    rw [← mul_add,h91,← sq,inv_pow,hsq,inv_mul_cancel₀ h18.ne']
  have hΨ0_S3:∀ z∈S3,Ψ 0 z=Fq z:=fun z hz=>by
    have hge:cQ≤ f8 (h5 0 (l9 k z)):=by simpa [comp_apply,uncurry] using isMinOn_iff.mp hpMinQ (0,l9 k z) ⟨⟨le_rfl,zero_le_one⟩,r6 k hz⟩
    have h39:h5 0 (l9 k z)=Fq z:=by simp [h5,Fq]
    have h74:f8 (Fq z)=1:=(h42 _ (r6 k hz)).out
    rw [h39,h74] at hge
    simp only [Ψ,h39,h74,b4 h15 hge,sqrt_one,inv_one,ofReal_one,one_mul]
  let c1r:ℝ→ ℝ:=fun r=>cos r^k.natAbs /
    sqrt (d7 ((1/2:ℝ)^k.natAbs) (cos r^(2*k.natAbs)+sin r^(2*k.natAbs)))
  let s1r:ℝ→ ℝ:=fun r=>sin r^k.natAbs /
    sqrt (d7 ((1/2:ℝ)^k.natAbs) (cos r^(2*k.natAbs)+sin r^(2*k.natAbs)))
  have h10:(0:ℝ)< (1/2:ℝ)^k.natAbs:=by positivity
  have h47:∀ r:ℝ,(1/2:ℝ)^k.natAbs≤ cos r^(2*k.natAbs)+sin r^(2*k.natAbs):=fun r=>by
    have hcs:cos r^2+sin r^2=1:=cos_sq_add_sin_sq r
    have g19:∀ x:ℝ,x^(2*k.natAbs)=(x^2)^k.natAbs:=fun x=>by rw [pow_mul]
    rw [g19,g19]
    by_cases h1:1/2≤ cos r^2
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (by norm_num) h1 _) (pow_nonneg (sq_nonneg _) _)
    · exact le_add_of_nonneg_of_le (pow_nonneg (sq_nonneg _) _) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have h48:∀ r:ℝ,d7 ((1/2:ℝ)^k.natAbs) (cos r^(2*k.natAbs)+sin r^(2*k.natAbs)) =
      cos r^(2*k.natAbs)+sin r^(2*k.natAbs):=fun r=>b4 h10 (h47 r)
  have h71:∀ r:ℝ,c1r r^2+s1r r^2=1:=fun r=>by
    simp only [c1r,s1r,h48]
    have h18:0< cos r^(2*k.natAbs)+sin r^(2*k.natAbs):=lt_of_lt_of_le h10 (h47 r)
    have hsq:=sq_sqrt h18.le
    have hp:∀ x:ℝ,(x^k.natAbs)^2=x^(2*k.natAbs):=fun x=>by rw [← pow_mul,mul_comm]
    rw [div_pow,div_pow,hp,hp,hsq,← add_div,div_self h18.ne']
  have h35:Smooth c1r :=
    (contDiff_cos.pow _).div (((d6 _).comp ((contDiff_cos.pow _).add (contDiff_sin.pow _))).sqrt
      (fun r=>(c8 h10 _).ne')) (fun r=>(sqrt_pos.mpr (c8 h10 _)).ne')
  have h36:Smooth s1r :=
    (contDiff_sin.pow _).div (((d6 _).comp ((contDiff_cos.pow _).add (contDiff_sin.pow _))).sqrt
      (fun r=>(c8 h10 _).ne')) (fun r=>(sqrt_pos.mpr (c8 h10 _)).ne')
  let cF:ℝ→ ℝ:=fun r=>c1r r^3/sqrt (d7 (1/8) (c1r r^6+s1r r^2))
  let sF:ℝ→ ℝ:=fun r=>s1r r/sqrt (d7 (1/8) (c1r r^6+s1r r^2))
  have h49:∀ r:ℝ,(1/8:ℝ)≤ c1r r^6+s1r r^2:=fun r=>by
    have hcs:=h71 r
    have h6:c1r r^6=(c1r r^2)^3:=by ring
    rw [h6]
    by_cases h1:1/2≤ c1r r^2
    · have h3:(1/8:ℝ)≤ (c1r r^2)^3:=by
        have hp:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤ 1/2) h1 3
        norm_num at hp;exact hp
      linarith [sq_nonneg (s1r r)]
    · linarith [pow_nonneg (sq_nonneg (c1r r)) 3]
  have h27:∀ r:ℝ,d7 (1/8) (c1r r^6+s1r r^2)=c1r r^6+s1r r^2:=fun r =>
    b4 (by norm_num) (h49 r)
  have h95:Smooth cF :=
    (h35.pow 3).div (((d6 (1/8)).comp ((h35.pow 6).add (h36.pow 2))).sqrt
      (fun r=>(c8 (by norm_num) _).ne')) (fun r=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')
  have h96:Smooth sF :=
    h36.div (((d6 (1/8)).comp ((h35.pow 6).add (h36.pow 2))).sqrt
      (fun r=>(c8 (by norm_num) _).ne')) (fun r=>(sqrt_pos.mpr (c8 (by norm_num) _)).ne')
  have h72:∀ r:ℝ,cF r^2+sF r^2=1:=fun r=>by
    have h18:0< c1r r^6+s1r r^2:=lt_of_lt_of_le (by norm_num) (h49 r)
    simp only [cF,sF,h27]
    rw [div_pow (c1r r^3),div_pow (s1r r),sq_sqrt h18.le,← add_div,show (c1r r^3)^2=c1r r^6 by ring,div_self h18.ne']
  have h97:k.natAbs≠0:=Int.natAbs_ne_zero.mpr hk0
  have g33:sF 0=0:=by simp only [sF,s1r,sin_zero,zero_pow h97,zero_div]
  have g34:sF (pi/2)=1:=by
    have h2k:2*k.natAbs≠0:=Nat.mul_ne_zero (by decide) h97
    have hc0:c1r (pi/2)=0:=by simp [c1r,cos_pi_div_two,zero_pow h97]
    have hs1:s1r (pi/2)=1:=by
      simp only [s1r,h48,cos_pi_div_two,sin_pi_div_two,one_pow,zero_pow h2k,zero_add,sqrt_one,div_one]
    simp only [sF,h27,hc0,hs1,zero_pow (by decide:(6:ℕ)≠0),one_pow,zero_add,sqrt_one,div_one]
  have hΨ1_polar:∀ r α β:ℝ,Ψ 1 (c4 ![r,α,β]) =
      ((cF r:ℂ)*exp (((((3*k:ℤ):ℝ)*α:ℝ):ℂ)*I),
       (sF r:ℂ)*exp ((((k:ℝ)*β:ℝ):ℂ)*I)):=fun r α β=>by
    have hfp:l9 k (c4 ![r,α,β]) =
        ((c1r r:ℂ)*exp ((((k:ℝ)*α:ℝ):ℂ)*I),
         (s1r r:ℂ)*exp ((((k:ℝ)*β:ℝ):ℂ)*I)):=by
      have he1:normSq (exp ((α:ℂ)*I))=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      have he2:normSq (exp ((β:ℂ)*I))=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      have g20:normSq (l2 k ((cos r:ℂ)*exp ((α:ℂ)*I)))=cos r^(2*k.natAbs):=by
        rw [p0,normSq_mul,normSq_ofReal,he1,mul_one,← sq,← pow_mul]
      have g21:normSq (l2 k ((sin r:ℂ)*exp ((β:ℂ)*I)))=sin r^(2*k.natAbs):=by
        rw [p0,normSq_mul,normSq_ofReal,he2,mul_one,← sq,← pow_mul]
      simp only [l9,c4,cons_val_zero,cons_val_one,cons_val,g20,g21]
      rw [w6,w6,o8,o8,y8,y8]
      simp only [c1r,s1r,div_eq_mul_inv,ofReal_mul]
      apply Prod.ext <;> ring
    have h41:h5 1 (l9 k (c4 ![r,α,β])) =
        ((c1r r^3:ℂ)*exp (((((3*k:ℤ):ℝ)*α:ℝ):ℂ)*I),
         (s1r r:ℂ)*exp ((((k:ℝ)*β:ℝ):ℂ)*I)):=by
      simp only [h5,sub_self,ofReal_zero,zero_mul,zero_add,ofReal_one,one_mul,hfp,mul_pow]
      apply Prod.ext
      · rw [← exp_nat_mul];congr 1;push_cast;ring
      · rfl
    have hge:cQ≤ f8 (h5 1 (l9 k (c4 ![r,α,β]))):=by
      simpa [comp_apply,uncurry] using
        isMinOn_iff.mp hpMinQ (1,l9 k (c4 ![r,α,β])) ⟨⟨zero_le_one,le_rfl⟩,r6 k (i0 _)⟩
    have h78:f8 (h5 1 (l9 k (c4 ![r,α,β])))=c1r r^6+s1r r^2:=by
      have he3:normSq (exp (((((3*k:ℤ):ℝ)*α:ℝ):ℂ)*I))=1:=by
        rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      have hek:normSq (exp ((((k:ℝ)*β:ℝ):ℂ)*I))=1:=by
        rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
      simp only [f8,h41,normSq_mul,he3,hek,mul_one]
      rw [map_pow normSq,normSq_ofReal,normSq_ofReal];ring
    rw [h78] at hge
    simp only [Ψ,h78,b4 h15 hge]
    rw [h41]
    simp only [cF,sF]
    rw [h27 r]
    simp only [ofReal_inv,div_eq_mul_inv,ofReal_mul,ofReal_pow]
    apply Prod.ext <;> ring
  have hdeg_Ψ1:h9 (Ψ 1)=-(((3*k)*k:ℤ):ℝ)*(2*pi^2) :=
    au (hΨ_sm.comp (smConst.prodMk smId)) h95 h96 h72 g33 g34 (3*k) k hΨ1_polar
  have h1:h9 (Ψ 1)=h9 Fq:=by rw [l4 hΨ_sm hΨ_S3,o4 hΨ0_S3]
  rw [← h55,h56,← h1,hdeg_Ψ1]
lemma bq {f:p9→ OctonionFlag} (hf:Smooth f)
    (hf_flag:∀ C,e6 C→ IsOctonionFlag (f C))
    (hf_diag:∀ C,e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1)→ f (C*diagonal d)=f C)
    (hf_perm:∀ C,e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (m0 σ c))=permuteTarget (f C) σ) :
    ∃ f0:C₂ → C₂ ,Smooth f0∧(∀ z∈S3,f0 z∈S3) ∧
      (∀ z∈S3,f0 (ω3*z.1,ω3*z.2)=(ω3^2*(f0 z).1,ω3^2*(f0 z).2)) ∧
      ∃ m:ℤ,h9 f0=(3*m:ℝ)*(2*pi^2):=by
  obtain ⟨k,v0,v1,u0,u1,Q,hv0_sm,hv1_sm,hv_on,hv_0_rot3,
    hu0_sm,hu1_sm,hu_on,hu_at0,hu_at1,hQ_sm,hQ_u,hQ_S1⟩ :=
    p3 hf hf_flag hf_diag hf_perm
  have h12 := @smoothProduct
  have h11:∀ {V:ℝ→ C₂ → C₃ },Smooth (uncurry V) →
      Smooth (fun y:R₄=>fun j:Fin 6 =>
        let v:=V (y 0) (c4 ![y 1,y 2,y 3])
        match j with | 0=>(v 0).re | 1=>(v 0).im | 2=>(v 1).re | 3=>(v 1).im | 4=>(v 2).re | 5=>(v 2).im):=by
    intro V hV
    have hvp:Smooth (fun y:R₄=>V (y 0) (c4 ![y 1,y 2,y 3])) :=
      hV.comp ((contDiff_apply ℝ ℝ (0:Fin 4)).prodMk (g6.comp (contDiff_pi.mpr fun j=>by
        fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 4);exact contDiff_apply ℝ ℝ (2:Fin 4);exact contDiff_apply ℝ ℝ (3:Fin 4)])))
    rw [Smooth,contDiff_pi];intro j;fin_cases j
    · exact cRE.comp ((contDiff_pi.mp hvp) 0)
    · exact cIM.comp ((contDiff_pi.mp hvp) 0)
    · exact cRE.comp ((contDiff_pi.mp hvp) 1)
    · exact cIM.comp ((contDiff_pi.mp hvp) 1)
    · exact cRE.comp ((contDiff_pi.mp hvp) 2)
    · exact cIM.comp ((contDiff_pi.mp hvp) 2)
  have h14:∀ (a6:Fin 6→ ℝ),(∑ j:Fin 6,a6 j^2=1) →
      let b0:C₃:=fun j=>match j with | 0=>⟨-a6 0,-a6 1⟩ | 1=>⟨-a6 2,-a6 3⟩ | 2=>⟨-a6 4,-a6 5⟩
      a7 b0 b0=1 ∧
      ∀ {V:ℝ→ C₂ → C₃ },(∀ h∈Icc (0:ℝ) 1,∀ z∈S3,a7 (V h z) (V h z)=1) →
        (∀ y:R₄,(fun j:Fin 6=>let v:=V (y 0) (c4 ![y 1,y 2,y 3])
          match j with | 0=>(v 0).re | 1=>(v 0).im | 2=>(v 1).re | 3=>(v 1).im | 4=>(v 2).re | 5=>(v 2).im)≠a6) →
        ∀ h∈Icc (0:ℝ) 1,∀ z∈S3,1+a7 b0 (V h z)≠0:=by
    intro a6 ha6_n
    let b0:C₃:=fun j=>match j with | 0=>⟨-a6 0,-a6 1⟩ | 1=>⟨-a6 2,-a6 3⟩ | 2=>⟨-a6 4,-a6 5⟩
    have h10:a7 b0 b0=1:=by
      rw [c5]
      have h47:∑ j:Fin 3,normSq (b0 j)=1:=by
        simp only [sum_univ_three,b0,normSq_apply];have h6:=ha6_n;simp only [sum_univ_six,sq] at h6;linarith
      rw [h47,ofReal_one]
    refine ⟨h10,fun {V} hVu hav h hh z hz h0=>?_⟩
    have hre:(a7 b0 (V h z)).re=-1:=by
      have:=congr_arg Complex.re h0;simp only [add_re,Complex.one_re,zero_re] at this;linarith
    have h43:∑ j:Fin 3,normSq (b0 j+V h z j)=0:=by
      have h1:a7 (b0+V h z) (b0+V h z)=0:=by
        have h48:a7 (b0+V h z) (b0+V h z)=a7 b0 b0+a7 b0 (V h z)+star (a7 b0 (V h z))+a7 (V h z) (V h z):=by
          simp only [a7,Pi.add_apply,star_add,add_mul,mul_add,sum_add_distrib,star_sum,star_mul',star_star]
          have h44:∑ j:Fin 3,star (V h z j)*b0 j=∑ j:Fin 3,b0 j*star (V h z j):=sum_congr rfl fun j _=>mul_comm _ _
          rw [h44];ring
        rw [h48,h10,hVu h hh z hz]
        have h49:a7 b0 (V h z)+star (a7 b0 (V h z))=(2*(a7 b0 (V h z)).re:ℂ):=by exact Complex.ext (by simp;ring) (by simp)
        rw [add_assoc (1:ℂ),h49,hre];push_cast;ring
      rw [c5] at h1;exact_mod_cast h1
    have h50:∀ j:Fin 3,V h z j=-b0 j:=fun j=>eq_neg_of_add_eq_zero_right (normSq_eq_zero.mp (le_antisymm
      (by rw [← h43];exact single_le_sum (f:=fun m=>normSq (b0 m+V h z m)) (fun m _=>normSq_nonneg _) (mem_univ j))
      (normSq_nonneg _)))
    obtain ⟨x,hx⟩:=p2 hz
    apply hav ![h,x 0,x 1,x 2]
    have h51:![x 0,x 1,x 2]=x:=by ext j;fin_cases j <;> rfl
    ext j;fin_cases j <;> simp only [cons_val_zero,cons_val_one,cons_val,h51,hx,h50] <;> simp [b0]
  by_cases hk0:k=0
  · subst hk0
    let h40:Fin 2→ R₄ → (Fin 6→ ℝ):=fun idx y j =>
      let v:=match idx with | 0=>v0 (y 0) (c4 ![y 1,y 2,y 3]) | 1=>u0 (y 0) (c4 ![y 1,y 2,y 3])
      match j with | 0=>(v 0).re | 1=>(v 0).im | 2=>(v 1).re | 3=>(v 1).im | 4=>(v 2).re | 5=>(v 2).im
    obtain ⟨a6,ha6_n,_,ha6_av⟩:=k7 (m:=2) (k:=4) (n:=6) (by omega) (u:=h40)
      (fun idx=>by fin_cases idx;exact h11 hv0_sm;exact h11 hu0_sm)
    let b0:C₃:=fun j=>match j with | 0=>⟨-a6 0,-a6 1⟩ | 1=>⟨-a6 2,-a6 3⟩ | 2=>⟨-a6 4,-a6 5⟩
    have ⟨h10,hb0_av⟩:=h14 a6 ha6_n
    have h15:=hb0_av (fun h hh z hz=>(hv_on h hh z hz).1) (ha6_av 0)
    have h16:=hb0_av (fun h hh z hz=>(hu_on h hh z hz).1) (ha6_av 1)
    obtain ⟨c1,c2,hb0_c1,hb0_c2,hc1_u,hc2_u,hc12⟩:=n1 h10
    obtain ⟨Φv,hΦv_sm,hΦv_eq,hΦv_S3⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hv0_sm hv1_sm hv_on h15
    obtain ⟨Φu,hΦu_sm,hΦu_eq,hΦu_S3⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hu0_sm hu1_sm hu_on h16
    refine ⟨Φv 0,hΦv_sm.comp (smConst.prodMk smId),fun z hz=>hΦv_S3 0 ⟨le_rfl,zero_le_one⟩ z hz,?_,0,?_⟩
    · intro z hz
      have h0I:=zeroInUnit
      have h17:(ω3*z.1,ω3*z.2)∈S3:=by
        have hn:normSq ω3=1:=by rw [← sq_norm,ω3_norm,one_pow]
        simpa [S3,normSq_mul,hn] using hz.out
      rw [hΦv_eq 0 h0I _ h17,hΦv_eq 0 h0I z hz]
      simp only [m2,w4,(hv_0_rot3 z hz).1,(hv_0_rot3 z hz).2,b5]
      have hW:ω3^2•v1 0 z - (ω3^2*a7 b0 (v1 0 z)*(1+a7 b0 (v0 0 z))⁻¹)•(v0 0 z+b0) =
          ω3^2•(v1 0 z - (a7 b0 (v1 0 z)*(1+a7 b0 (v0 0 z))⁻¹)•(v0 0 z+b0)):=by ext j;simp;ring
      rw [hW,b5,b5]
    · have hΦu1_S1:∀ z∈S3,∀ α:ℝ,
          Φu 1 (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=Φu 1 z:=fun z hz α=>by
        have hz':(exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)∈S3:=by
          have hn:normSq (exp ((α:ℂ)*I))=1:=by rw [← sq_norm,norm_exp_ofReal_mul_I,one_pow]
          simpa [S3,normSq_mul,hn] using hz.out
        have hD1:diagonal ![(1:ℂ),1,1]=(1:i8):=by ext i j;fin_cases i <;> fin_cases j <;> simp
        have h41:Q (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=Q z:=by
          simpa [hD1] using hQ_S1 z hz α
        rw [hΦu_eq 1 ⟨zero_le_one,le_rfl⟩ _ hz',hΦu_eq 1 ⟨zero_le_one,le_rfl⟩ z hz,
          (hu_at1 _ hz').1,(hu_at1 _ hz').2,(hu_at1 z hz).1,(hu_at1 z hz).2,h41]
      have h36:h9 (Φu 1)=0:=y5 (hΦu_sm.comp (smConst.prodMk smId)) hΦu1_S1
      have h37:h9 (Φv 0)=h9 (Φu 1):=by
        rw [← l4 hΦv_sm hΦv_S3,o4 (fun z hz=>by
          rw [hΦv_eq 1 ⟨zero_le_one,le_rfl⟩ z hz,← (hu_at0 z hz).1,← (hu_at0 z hz).2,← hΦu_eq 0 ⟨le_rfl,zero_le_one⟩ z hz]),
          ← l4 hΦu_sm hΦu_S3]
      rw [h37,h36];ring
  · let Qk:C₂ → i8:=fun z=>cd (l9 k z)
    have h26:Smooth Qk:=bs.comp (m5 k)
    have h27:∀ z∈S3,c9 (Qk z):=fun z hz=>bc (r6 k hz)
    let R:C₂ → i8:=fun z=>Q z*(Qk z)ᴴ
    have h45:Smooth R:=by
      rw [a9];intro r c;simp only [R,mul_apply,conjTranspose_apply]
      exact ContDiff.sum fun m _=>(a9.mp hQ_sm r m).mul (cCJ.comp (a9.mp h26 c m))
    have h52:∀ z∈S3,c9 (R z):=fun z hz=>d9 (hQ_u z hz) (g7 (h27 z hz))
    have h46:∀ z∈S3,∀ α:ℝ,
        R (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2)=R z:=fun z hz α=>by
      have h38:Qk (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
          Qk z*diagonal ![exp (((-(2*k):ℤ):ℂ)*(α:ℂ)*I),
                                   exp (((k:ℤ):ℂ)*(α:ℂ)*I),
                                   exp (((k:ℤ):ℂ)*(α:ℂ)*I)]:=by
        have hfp:l9 k (exp ((α:ℂ)*I)*z.1,exp ((α:ℂ)*I)*z.2) =
            (exp ((((k:ℝ)*α:ℝ):ℂ)*I)*(l9 k z).1,
             exp ((((k:ℝ)*α:ℝ):ℂ)*I)*(l9 k z).2):=by
          rw [bt];congr 2 <;> push_cast <;> ring
        change cd (l9 k _)=_
        rw [hfp,br ((k:ℝ)*α) (l9 k z)]
        congr 1;ext i j;fin_cases i <;> fin_cases j <;> simp;congr 1;ring
      set D:i8:=diagonal ![exp (((-(2*k):ℤ):ℂ)*(α:ℂ)*I),
                                        exp (((k:ℤ):ℂ)*(α:ℂ)*I),
                                        exp (((k:ℤ):ℂ)*(α:ℂ)*I)]
      have h53:D*Dᴴ=1:=by
        have he:∀ m:ℤ,exp (((m:ℤ):ℂ)*(α:ℂ)*I)*star (exp (((m:ℤ):ℂ)*(α:ℂ)*I))=1:=fun m=>by
          have:((m:ℤ):ℂ)*(α:ℂ)*I=((((m:ℤ):ℝ)*α:ℝ):ℂ)*I:=by push_cast;ring
          rw [this,star_def,mul_conj,← sq_norm,norm_exp_ofReal_mul_I,one_pow,ofReal_one]
        have he1:exp (-(2*(k:ℂ)*(α:ℂ)*I)) *
            (starRingEnd ℂ) (exp (-(2*(k:ℂ)*(α:ℂ)*I)))=1:=by
          simpa [star_def,neg_mul] using he (-(2*k))
        have he2:exp ((k:ℂ)*(α:ℂ)*I) *
            (starRingEnd ℂ) (exp ((k:ℂ)*(α:ℂ)*I))=1:=by
          simpa [star_def] using he k
        ext i j;simp only [D,mul_apply,conjTranspose_apply,diagonal_apply,one_apply,sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp [he1,he2]
      simp only [R,hQ_S1 z hz α,h38,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D Dᴴ _,h53,Matrix.one_mul]
    obtain ⟨HR,hHR_sm,hHR_u,hHR_0,hHR_1⟩:=ag h45 h52 h46
    let H2:ℝ→ C₂ → i8:=fun t z=>HR t z*Qk z*o6
    have h28:Smooth (uncurry H2):=h12 (h12 hHR_sm (h26.comp smSnd)) smConst
    have h29:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H2 t z):=fun t ht z hz =>
      d9 (d9 (hHR_u t ht z hz) (h27 z hz)) k5
    obtain ⟨γL,hγL_sm,hγL_u,hγL_0,hγL_1⟩:=n2 k1
    have h54:c9 ((ah*o6)ᴴ*(ahᴴ*cw)) :=
      d9 (g7 (d9 k1 k5))
        (d9 (g7 k1) z3)
    obtain ⟨γR0,hγR0_sm,hγR0_u,hγR0_0,hγR0_1⟩:=n2 h54
    let γR:ℝ→ i8:=fun t=>(ah*o6)*γR0 t
    have hγR_sm:Smooth γR:=by
      rw [a9];intro r c;simp only [γR,mul_apply]
      exact ContDiff.sum fun m _=>smConst.mul (a9.mp hγR0_sm m c)
    have hγR_u:∀ t∈Icc (0:ℝ) 1,c9 (γR t):=fun t ht =>
      d9 (d9 k1 k5) (hγR0_u t ht)
    have hγR_0:γR 0=ah*o6:=by simp [γR,hγR0_0]
    have hγR_1:γR 1=ahᴴ*cw:=by
      simp only [γR,hγR0_1,← Matrix.mul_assoc,
        j5 (d9 k1 k5),Matrix.one_mul]
    let H3:ℝ→ C₂ → i8:=fun t z=>x9 (l9 k z)*γL t*y0 (l9 k z)*γR t
    have h30:Smooth (uncurry H3) :=
      h12 (h12 (h12 ((t5.comp (m5 k)).comp smSnd) (hγL_sm.comp smFst))
        ((t3.comp (m5 k)).comp smSnd)) (hγR_sm.comp smFst)
    have h31:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,c9 (H3 t z):=fun t ht z hz =>
      d9 (d9 (d9 (r4 (r6 k hz)) (hγL_u t ht))
        (r3 (r6 k hz))) (hγR_u t ht)
    let h18:ℝ→ C₂ → C₃ :=fun t z r=>H2 t z r 0
    let h20:ℝ→ C₂ → C₃ :=fun t z r=>H2 t z r 1
    let h19:ℝ→ C₂ → C₃ :=fun t z r=>H3 t z r 0
    let h21:ℝ→ C₂ → C₃ :=fun t z r=>H3 t z r 1
    have h13:Smooth (uncurry h18):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h28 r 0
    have h22:Smooth (uncurry h20):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h28 r 1
    have h23:Smooth (uncurry h19):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h30 r 0
    have h32:Smooth (uncurry h21):=by rw [Smooth,contDiff_pi];intro r;exact a9.mp h30 r 1
    let h40:Fin 4→ R₄ → (Fin 6→ ℝ):=fun idx y j =>
      let v:=match idx with
        | 0=>v0 (y 0) (c4 ![y 1,y 2,y 3]) | 1=>u0 (y 0) (c4 ![y 1,y 2,y 3])
        | 2=>h18 (y 0) (c4 ![y 1,y 2,y 3]) | 3=>h19 (y 0) (c4 ![y 1,y 2,y 3])
      match j with | 0=>(v 0).re | 1=>(v 0).im | 2=>(v 1).re | 3=>(v 1).im | 4=>(v 2).re | 5=>(v 2).im
    obtain ⟨a6,ha6_n,ha6_pos,ha6_av⟩:=k7 (m:=4) (k:=4) (n:=6) (by omega) (u:=h40)
      (fun idx=>by fin_cases idx;exact h11 hv0_sm;exact h11 hu0_sm;exact h11 h13;exact h11 h23)
    let b0:C₃:=fun j=>match j with | 0=>⟨-a6 0,-a6 1⟩ | 1=>⟨-a6 2,-a6 3⟩ | 2=>⟨-a6 4,-a6 5⟩
    have ⟨h10,hb0_av⟩:=h14 a6 ha6_n
    have h33:b0 2≠0:=fun h0=>by
      have h5:0< a6 5:=ha6_pos
      have:=congr_arg Complex.im h0;simp [b0] at this;linarith
    have h15:=hb0_av (fun h hh z hz=>(hv_on h hh z hz).1) (ha6_av 0)
    have h16:=hb0_av (fun h hh z hz=>(hu_on h hh z hz).1) (ha6_av 1)
    have h24:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (h18 t z) (h18 t z)=1∧a7 (h20 t z) (h20 t z)=1∧a7 (h18 t z) (h20 t z)=0:=fun t ht z hz =>
      ⟨by simpa [h18] using b8.mp (h29 t ht z hz) 0 0,
       by simpa [h20] using b8.mp (h29 t ht z hz) 1 1,
       by simpa [h18,h20] using b8.mp (h29 t ht z hz) 0 1⟩
    have h34:∀ t∈Icc (0:ℝ) 1,∀ z∈S3,
        a7 (h19 t z) (h19 t z)=1∧a7 (h21 t z) (h21 t z)=1∧a7 (h19 t z) (h21 t z)=0:=fun t ht z hz =>
      ⟨by simpa [h19] using b8.mp (h31 t ht z hz) 0 0,
       by simpa [h21] using b8.mp (h31 t ht z hz) 1 1,
       by simpa [h19,h21] using b8.mp (h31 t ht z hz) 0 1⟩
    have h35:=hb0_av (fun t ht z hz=>(h24 t ht z hz).1) (ha6_av 2)
    have h42:=hb0_av (fun t ht z hz=>(h34 t ht z hz).1) (ha6_av 3)
    obtain ⟨c1,c2,hb0_c1,hb0_c2,hc1_u,hc2_u,hc12⟩:=n1 h10
    obtain ⟨Φv,hΦv_sm,hΦv_eq,hΦv_S3⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hv0_sm hv1_sm hv_on h15
    obtain ⟨Φ3,hΦ3_sm,hΦ3_eq,hΦ3_S3⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 h23 h32 h34 h42
    have h25:h9 (Φv 0)=h9 (Φ3 1):=by
      obtain ⟨Φu,_,hΦu_eq,_⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hu0_sm hu1_sm hu_on h16
      obtain ⟨Φ2,_,hΦ2_eq,_⟩:=f7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 h13 h22 h24 h35
      have h0I:=zeroInUnit
      have h1:h9 (Φu 0)=h9 (Φv 0) :=
        l1 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hv0_sm hv1_sm hv_on h15
          (hΦv_eq 0 h0I) (fun z hz=>by rw [hΦu_eq 0 h0I z hz,(hu_at0 z hz).1,(hu_at0 z hz).2])
      have h2:h9 (Φ2 0)=h9 (Φu 0) :=
        l1 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 hu0_sm hu1_sm hu_on h16
          (hΦu_eq 0 h0I) (fun z hz=>by
            have h55:H2 0 z=Q z*o6:=by
              simp only [H2,hHR_0 z hz,R,Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Qk z)ᴴ (Qk z) _,h27 z hz,Matrix.one_mul]
            rw [hΦ2_eq 0 h0I z hz,(hu_at1 z hz).1,(hu_at1 z hz).2];simp [h18,h20,h55])
      have h3:h9 (Φ3 0)=h9 (Φ2 0) :=
        l1 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 h13 h22 h24 h35
          (hΦ2_eq 0 h0I) (fun z hz=>by
            have h56:H2 1 z=Qk z*o6:=by simp [H2,hHR_1 z hz]
            have h57:H3 0 z=Qk z*o6:=by simp [H3,Qk,cd,hγL_0,hγR_0,Matrix.mul_assoc]
            rw [hΦ3_eq 0 h0I z hz];simp [h18,h20,h19,h21,h56,h57])
      have h4:h9 (Φ3 1)=h9 (Φ3 0):=l4 hΦ3_sm hΦ3_S3
      linarith
    have h39:h9 (Φ3 1)=-(((3*k)*k:ℤ):ℝ)*(2*pi^2) :=
      z7 h10 hb0_c1 hb0_c2 hc1_u hc2_u hc12 h33 hk0 (fun z hz=>by
        rw [hΦ3_eq 1 ⟨zero_le_one,le_rfl⟩ z hz]
        have h58:H3 1 z=m7 (l9 k z):=by simp only [H3,m7,hγL_1,hγR_1,Matrix.mul_assoc]
        simp only [h19,h21,h58])
    refine ⟨Φv 0,hΦv_sm.comp (smConst.prodMk smId),fun z hz=>hΦv_S3 0 ⟨le_rfl,zero_le_one⟩ z hz,?_,-(k*k),?_⟩
    · intro z hz
      have h0I:=zeroInUnit
      have h17:(ω3*z.1,ω3*z.2)∈S3:=by
        have hn:normSq ω3=1:=by rw [← sq_norm,ω3_norm,one_pow]
        simpa [S3,normSq_mul,hn] using hz.out
      rw [hΦv_eq 0 h0I _ h17,hΦv_eq 0 h0I z hz]
      simp only [m2,w4,(hv_0_rot3 z hz).1,(hv_0_rot3 z hz).2,b5]
      have hW:ω3^2•v1 0 z - (ω3^2*a7 b0 (v1 0 z)*(1+a7 b0 (v0 0 z))⁻¹)•(v0 0 z+b0) =
          ω3^2•(v1 0 z - (a7 b0 (v1 0 z)*(1+a7 b0 (v0 0 z))⁻¹)•(v0 0 z+b0)):=by ext j;simp;ring
      rw [hW,b5,b5]
    · rw [h25,h39];push_cast;ring
lemma v4 {α:Type*} [DecidableEq α] (S:Finset α)
    (T:α→ α) (σ:α→ ℤ)
    (hT_mem:∀ x∈S,T x∈S) (hT_cube:∀ x∈S,T (T (T x))=x)
    (hT_ne:∀ x∈S,T x≠x) (hσ:∀ x∈S,σ (T x)=σ x) :
    (3:ℤ) ∣ ∑ x∈S,σ x:=by
  induction hn:S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hempty:S=∅
    · subst hempty;simp
    · obtain ⟨p,hp⟩:=Finset.nonempty_iff_ne_empty.mpr hempty
      have hTp:T p∈S:=hT_mem p hp
      have h12:T (T p)∈S:=hT_mem (T p) hTp
      have h11:T p≠p:=hT_ne p hp
      have h13:T (T p)≠T p:=hT_ne (T p) hTp
      have h14:T (T p)≠p:=fun heq=>h11 (by have h:=congr_arg T heq;rw [hT_cube p hp] at h;exact h.symm)
      let orb:Finset α:={p,T p,T (T p)}
      have h0:orb⊆S:=by
        intro x hx;simp only [orb,Finset.mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      let S':Finset α:=S \ orb
      have hT_S':∀ x∈S',T x∈S':=fun x hx=>by
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hT_mem x hx.1,fun hmem=>hx.2 ?_⟩
        simp only [orb,Finset.mem_insert,mem_singleton] at hmem ⊢
        have h10:∀ y∈S,∀ z∈S,T y=T z→ y=z:=fun y hy z hz hyz=>by
          have h1:=congr_arg (fun w=>T (T w)) hyz
          rwa [hT_cube y hy,hT_cube z hz] at h1
        rcases hmem with h1 | h2 | h3
        · right;right;exact h10 x hx.1 (T (T p)) h12 (by rw [h1,hT_cube p hp])
        · left;exact h10 x hx.1 p hp h2
        · right;left;exact h10 x hx.1 (T p) hTp h3
      have h4:S'.card< n:=by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset h0 ⟨p,by simp [orb]⟩)
      have hdvd':(3:ℤ) ∣ ∑ x∈S',σ x :=
        ih S'.card h4 S' hT_S' (fun x hx=>hT_cube x (Finset.sdiff_subset hx))
          (fun x hx=>hT_ne x (Finset.sdiff_subset hx)) (fun x hx=>hσ x (Finset.sdiff_subset hx)) rfl
      have h6:∑ x∈S,σ x=∑ x∈orb,σ x+∑ x∈S',σ x:=by
        rw [← Finset.sum_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset h0]
      have h5:∑ x∈orb,σ x=3*σ p:=by
        simp only [orb]
        rw [Finset.sum_insert (by simp [h11.symm,h14.symm]),
            Finset.sum_insert (by simp [h13.symm]),Finset.sum_singleton,
            hσ (T p) hTp,hσ p hp]
        ring
      rw [h6,h5]
      exact dvd_add ⟨σ p,rfl⟩ hdvd'
private lemma detContinuous : Continuous (fun A:R₄  →L[ℝ] R₄ =>A.det):=by
  have heq:(fun A:R₄  →L[ℝ] R₄ =>A.det) =
      fun A=>det (Matrix.of fun r c:Fin 4=>A (single c 1) r):=by
    ext A;change LinearMap.det (A:R₄  →ₗ[ℝ] R₄ )=_
    rw [← LinearMap.det_toMatrix' _];congr 1
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun r=>continuous_pi fun c=>?_)
  exact (continuous_apply r).comp ((ContinuousLinearMap.apply ℝ R₄  (single c 1)).continuous)

set_option maxHeartbeats 1600000 in
lemma bd {f0:C₂ → C₂ } (hf0_sm:Smooth f0)
    (hf0_S3:∀ z∈S3,f0 z∈S3)
    (hf0_rot3:∀ z∈S3,f0 (ω3*z.1,ω3*z.2)=(ω3^2*(f0 z).1,ω3^2*(f0 z).2))
    (hdeg0:∃ m:ℤ,h9 f0=(3*m:ℝ)*(2*pi^2)):False:=by
  obtain ⟨mDeg,hmDeg⟩:=hdeg0
  let h40:(Fin 8→ ℝ)→ C₂ → C₂ :=fun M z =>
    ((⟨M 0,M 1⟩:ℂ)*star z.1+(⟨M 2,M 3⟩:ℂ)*star z.2,
     (⟨M 4,M 5⟩:ℂ)*star z.1+(⟨M 6,M 7⟩:ℂ)*star z.2)
  let h5:(Fin 8→ ℝ)→ ℝ→ C₂ → C₂ :=fun M t z =>
    (1 - t)•f0 z+t•k4 z+(t*(1 - t))•h40 M z
  let K:(Fin 8→ ℝ)→ R₄ → R₄ :=fun M y =>
    e5 (h5 M (y 0) (c4 ![y 1,y 2,y 3]))
  have g22:∀ M:Fin 8→ ℝ,Smooth (h40 M):=fun M =>
    ((smConst.mul (cCJ.comp smFst)).add
      (smConst.mul (cCJ.comp smSnd))).prodMk
    ((smConst.mul (cCJ.comp smFst)).add
      (smConst.mul (cCJ.comp smSnd)))
  have h14:∀ M:Fin 8→ ℝ,Smooth (K M):=fun M=>by
    have h78:Smooth (fun y:R₄=>c4 ![y 1,y 2,y 3]) :=
      g6.comp (contDiff_pi.mpr fun j=>by
        fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 4);exact contDiff_apply ℝ ℝ (2:Fin 4);exact contDiff_apply ℝ ℝ (3:Fin 4)])
    exact e5.contDiff.comp ((((smConst.sub (contDiff_apply ℝ ℝ (0:Fin 4))).smul (hf0_sm.comp h78)).add
      ((contDiff_apply ℝ ℝ (0:Fin 4)).smul (p8.comp h78))).add
      (((contDiff_apply ℝ ℝ (0:Fin 4)).mul (smConst.sub (contDiff_apply ℝ ℝ (0:Fin 4)))).smul
        ((g22 M).comp h78)))
  have h79:∀ M z,h40 M (ω3*z.1,ω3*z.2)=(ω3^2*(h40 M z).1,ω3^2*(h40 M z).2):=fun M z=>by
    simp only [h40,star_mul',← ω3_sq_eq_star];apply Prod.ext <;> ring
  have g23:∀ M t z,z∈S3 →
      h5 M t (ω3*z.1,ω3*z.2)=(ω3^2*(h5 M t z).1,ω3^2*(h5 M t z).2):=fun M t z hz=>by
    simp only [h5,hf0_rot3 z hz,cp,h79]
    apply Prod.ext <;> simp [real_smul] <;> ring
  let UΨ:Set (Fin 8→ ℝ):={q | 0< q 0∧q 0< 1}
  have hUΨ_open:IsOpen UΨ:=(isOpen_lt ctsConst (continuous_apply 0)).inter (isOpen_lt (continuous_apply 0) ctsConst)
  let Ψ:(Fin 8→ ℝ)→ (Fin 8→ ℝ):=fun q =>
    let t:=q 0
    let z:=c4 ![q 1,q 2,q 3]
    let w:=(-(t*(1 - t))⁻¹)•((1 - t)•f0 z+t•k4 z)
    let u1:ℂ:=⟨q 4,q 5⟩
    let u2:ℂ:=⟨q 6,q 7⟩
    let m00:ℂ:=w.1*z.1 - u1*star z.2
    let m01:ℂ:=w.1*z.2+u1*star z.1
    let m10:ℂ:=w.2*z.1 - u2*star z.2
    let m11:ℂ:=w.2*z.2+u2*star z.1
    ![m00.re,m00.im,m01.re,m01.im,m10.re,m10.im,m11.re,m11.im]
  have hΨ_smOn:ContDiffOn ℝ ∞ Ψ UΨ:=by
    have h93:ContDiffOn ℝ ∞ (fun q:Fin 8→ ℝ=>c4 ![q 1,q 2,q 3]) UΨ :=
      (g6.comp (contDiff_pi.mpr fun j=>by
        fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 8);exact contDiff_apply ℝ ℝ (2:Fin 8);exact contDiff_apply ℝ ℝ (3:Fin 8)])).contDiffOn
    have g58:ContDiffOn ℝ ∞ (fun q:Fin 8→ ℝ=>-(q 0*(1 - q 0))⁻¹) UΨ :=
      (((contDiff_apply ℝ ℝ (0:Fin 8)).mul (smConst.sub (contDiff_apply ℝ ℝ (0:Fin 8)))).contDiffOn.inv
        (fun q hq=>mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne')).neg
    have g77:ContDiffOn ℝ ∞ (fun q:Fin 8→ ℝ =>
        (-(q 0*(1 - q 0))⁻¹)•((1 - q 0)•f0 (c4 ![q 1,q 2,q 3])+q 0•k4 (c4 ![q 1,q 2,q 3]))) UΨ :=
      g58.smul (((smConst.sub (contDiff_apply ℝ ℝ (0:Fin 8))).contDiffOn.smul (hf0_sm.comp_contDiffOn h93)).add
        ((contDiff_apply ℝ ℝ (0:Fin 8)).contDiffOn.smul (p8.comp_contDiffOn h93)))
    have g24:ContDiffOn ℝ ∞ (fun q:Fin 8→ ℝ=>(⟨q 4,q 5⟩:ℂ)) UΨ:=by
      have heq:(fun q:Fin 8→ ℝ=>(⟨q 4,q 5⟩:ℂ))=fun q=>ofRealCLM (q 4)+ofRealCLM (q 5)*I:=by
        ext q;apply Complex.ext <;> simp
      rw [heq]
      exact ((cOR.comp (contDiff_apply ℝ ℝ (4:Fin 8))).add
        ((cOR.comp (contDiff_apply ℝ ℝ (5:Fin 8))).mul smConst)).contDiffOn
    have g25:ContDiffOn ℝ ∞ (fun q:Fin 8→ ℝ=>(⟨q 6,q 7⟩:ℂ)) UΨ:=by
      have heq:(fun q:Fin 8→ ℝ=>(⟨q 6,q 7⟩:ℂ))=fun q=>ofRealCLM (q 6)+ofRealCLM (q 7)*I:=by
        ext q;apply Complex.ext <;> simp
      rw [heq]
      exact ((cOR.comp (contDiff_apply ℝ ℝ (6:Fin 8))).add
        ((cOR.comp (contDiff_apply ℝ ℝ (7:Fin 8))).mul smConst)).contDiffOn
    have h63:=smFst.comp_contDiffOn h93
    have h64:=smSnd.comp_contDiffOn h93
    have g26:=smFst.comp_contDiffOn g77
    have g27:=smSnd.comp_contDiffOn g77
    have q10:=(g26.mul h63).sub (g24.mul (cCJ.comp_contDiffOn h64))
    have q11:=(g26.mul h64).add (g24.mul (cCJ.comp_contDiffOn h63))
    have q12:=(g27.mul h63).sub (g25.mul (cCJ.comp_contDiffOn h64))
    have q13:=(g27.mul h64).add (g25.mul (cCJ.comp_contDiffOn h63))
    rw [contDiffOn_pi];intro j
    fin_cases j
    · exact cRE.comp_contDiffOn q10
    · exact cIM.comp_contDiffOn q10
    · exact cRE.comp_contDiffOn q11
    · exact cIM.comp_contDiffOn q11
    · exact cRE.comp_contDiffOn q12
    · exact cIM.comp_contDiffOn q12
    · exact cRE.comp_contDiffOn q13
    · exact cIM.comp_contDiffOn q13
  have hΨ_diff:∀ q∈UΨ,DifferentiableAt ℝ Ψ q:=fun q hq =>
    (hΨ_smOn.contDiffAt (hUΨ_open.mem_nhds hq)).differentiableAt (by simp)
  have h15:∀ (M:Fin 8→ ℝ) (y:R₄),0< y 0→ y 0< 1→ K M y=0 →
      ∃ q∈UΨ,q 0=y 0∧q 1=y 1∧q 2=y 2∧q 3=y 3∧Ψ q=M ∧
        ((fderiv ℝ (K M) y).det=0→ (fderiv ℝ Ψ q).det=0):=by
    intro M y hy0 hy1 hK0
    let z:=c4 ![y 1,y 2,y 3]
    have q40:z∈S3:=i0 _
    have h49:z.1*star z.1+z.2*star z.2=1:=by
      have h:=q40.out
      rw [star_def,mul_conj,mul_conj,← ofReal_add,h,ofReal_one]
    let m00:ℂ:=⟨M 0,M 1⟩;let m01:ℂ:=⟨M 2,M 3⟩;let m10:ℂ:=⟨M 4,M 5⟩;let m11:ℂ:=⟨M 6,M 7⟩
    let uFn:R₄ → C₂:=fun y' =>
      let z':=c4 ![y' 1,y' 2,y' 3]
      (-m00*z'.2+m01*z'.1,-m10*z'.2+m11*z'.1)
    let q:Fin 8→ ℝ:=![y 0,y 1,y 2,y 3,(uFn y).1.re,(uFn y).1.im,(uFn y).2.re,(uFn y).2.im]
    have h26:q∈UΨ:=⟨hy0,hy1⟩
    have h71:h5 M (y 0) z=0:=e5.injective (by simpa [K,z] using hK0)
    have hΨq_eq:Ψ q=M:=by
      have g28:y 0*(1 - y 0)≠0:=mul_ne_zero hy0.ne' (sub_pos.mpr hy1).ne'
      have h72:h40 M z=(-(y 0*(1 - y 0))⁻¹)•((1 - y 0)•f0 z+y 0•k4 z):=by
        have h1:(y 0*(1 - y 0))•h40 M z=-((1 - y 0)•f0 z+y 0•k4 z) :=
          eq_neg_of_add_eq_zero_right h71
        calc h40 M z=(y 0*(1 - y 0))⁻¹•((y 0*(1 - y 0))•h40 M z):=by rw [inv_smul_smul₀ g28]
          _=(-(y 0*(1 - y 0))⁻¹)•((1 - y 0)•f0 z+y 0•k4 z):=by rw [h1,smul_neg,neg_smul]
      have hw1:((-(y 0*(1 - y 0))⁻¹)•((1 - y 0)•f0 z+y 0•k4 z)).1=m00*star z.1+m01*star z.2:=by
        rw [← h72]
      have hw2:((-(y 0*(1 - y 0))⁻¹)•((1 - y 0)•f0 z+y 0•k4 z)).2=m10*star z.1+m11*star z.2:=by
        rw [← h72]
      have h80:(⟨(uFn y).1.re,(uFn y).1.im⟩:ℂ)=-m00*z.2+m01*z.1:=by apply Complex.ext <;> simp [uFn,z]
      have h81:(⟨(uFn y).2.re,(uFn y).2.im⟩:ℂ)=-m10*z.2+m11*z.1:=by apply Complex.ext <;> simp [uFn,z]
      have h00:(m00*star z.1+m01*star z.2)*z.1 - (-m00*z.2+m01*z.1)*star z.2=m00:=by
        linear_combination m00*h49
      have h01:(m00*star z.1+m01*star z.2)*z.2+(-m00*z.2+m01*z.1)*star z.1=m01:=by
        linear_combination m01*h49
      have h10:(m10*star z.1+m11*star z.2)*z.1 - (-m10*z.2+m11*z.1)*star z.2=m10:=by
        linear_combination m10*h49
      have h11:(m10*star z.1+m11*star z.2)*z.2+(-m10*z.2+m11*z.1)*star z.1=m11:=by
        linear_combination m11*h49
      have g82:Ψ q=![m00.re,m00.im,m01.re,m01.im,m10.re,m10.im,m11.re,m11.im]:=by
        simp only [Ψ,q,cons_val_zero,cons_val_one,cons_val]
        rw [show c4 ![y 1,y 2,y 3]=z from rfl,hw1,hw2,h80,h81,h00,h01,h10,h11]
      rw [g82];ext j;fin_cases j <;> rfl
    refine ⟨q,h26,rfl,rfl,rfl,rfl,hΨq_eq,fun hdet0=>?_⟩
    have g83:LinearMap.ker (fderiv ℝ (K M) y:R₄  →ₗ[ℝ] R₄ )≠⊥ :=
      LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet0
    obtain ⟨v,hv_ker,hv_ne⟩:∃ v:R₄,(fderiv ℝ (K M) y) v=0∧v≠0:=by
      by_contra hall;push Not at hall;apply g83;rw [Submodule.eq_bot_iff]
      intro v hv;by_contra hne;exact hne (hall v hv)
    let γ:ℝ→ (Fin 8→ ℝ):=fun s =>
      let y':=y+s•v
      ![y' 0,y' 1,y' 2,y' 3,(uFn y').1.re,(uFn y').1.im,(uFn y').2.re,(uFn y').2.im]
    have hγ0:γ 0=q:=by ext j;fin_cases j <;> simp [γ,q]
    have g59:Smooth uFn:=by
      have hh4:Smooth (fun y':R₄=>c4 ![y' 1,y' 2,y' 3]) :=
        g6.comp (contDiff_pi.mpr fun j=>by
          fin_cases j <;> [exact contDiff_apply ℝ ℝ (1:Fin 4);exact contDiff_apply ℝ ℝ (2:Fin 4);exact contDiff_apply ℝ ℝ (3:Fin 4)])
      exact ((smConst.mul (smSnd.comp hh4)).add (smConst.mul (smFst.comp hh4))).prodMk
        ((smConst.mul (smSnd.comp hh4)).add (smConst.mul (smFst.comp hh4)))
    have hγ_sm:Smooth γ:=by
      have h52:Smooth (fun s:ℝ=>y+s•v):=smConst.add (smId.smul smConst)
      have h50:=g59.comp h52
      rw [Smooth,contDiff_pi];intro j;fin_cases j
      · exact (contDiff_pi.mp h52) 0
      · exact (contDiff_pi.mp h52) 1
      · exact (contDiff_pi.mp h52) 2
      · exact (contDiff_pi.mp h52) 3
      · exact cRE.comp (smFst.comp h50)
      · exact cIM.comp (smFst.comp h50)
      · exact cRE.comp (smSnd.comp h50)
      · exact cIM.comp (smSnd.comp h50)
    have hγ'_ne:deriv γ 0≠0:=by
      intro h0
      apply hv_ne;ext j
      have hd_γ:=(hγ_sm.differentiable (by simp) 0).hasDerivAt
      have hjd:=(hasDerivAt_pi.mp hd_γ) ⟨j.1,by omega⟩
      have q41:(fun s=>γ s ⟨j.1,by omega⟩)=fun s=>y j+s*v j:=by
        ext s;fin_cases j <;> simp [γ]
      rw [q41] at hjd
      have q42:HasDerivAt (fun s:ℝ=>y j+s*v j) (v j) 0:=by
        simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_add (y j)
      have h73:=hjd.unique q42
      have h0j:deriv γ 0 ⟨j.1,by omega⟩=0:=congr_fun h0 ⟨j.1,by omega⟩
      rw [h0j] at h73;exact h73.symm
    have hΨγ_d0:HasDerivAt (fun s=>Ψ (γ s)) 0 0:=by
      have hnb:∀ᶠ s:ℝ in nhds 0,0< (y+s•v) 0∧(y+s•v) 0< 1:=by
        have hc:Continuous (fun s:ℝ=>(y+s•v) 0) :=
          ctsConst.add (continuous_id.mul ctsConst)
        exact ((isOpen_lt ctsConst hc).inter (isOpen_lt hc ctsConst)).mem_nhds ⟨by simpa using hy0,by simpa using hy1⟩
      let err:ℝ→ Fin 8→ ℝ:=fun s =>
        let y':=y+s•v
        let z':=c4 ![y' 1,y' 2,y' 3]
        let kc:=h5 M (y' 0) z'
        let sc:ℂ:=((-(y' 0*(1 - y' 0))⁻¹:ℝ):ℂ)
        let e00:=sc*kc.1*z'.1
        let e01:=sc*kc.1*z'.2
        let e10:=sc*kc.2*z'.1
        let e11:=sc*kc.2*z'.2
        ![e00.re,e00.im,e01.re,e01.im,e10.re,e10.im,e11.re,e11.im]
      have hev:(fun s=>Ψ (γ s)) =ᶠ[nhds 0] fun s=>M+err s:=by
        filter_upwards [hnb] with s ⟨hs0,hs1⟩
        set y':=y+s•v
        set z':=c4 ![y' 1,y' 2,y' 3]
        have g60:z'.1*star z'.1+z'.2*star z'.2=1:=by
          have h:=(i0 ![y' 1,y' 2,y' 3]).out
          rw [star_def,mul_conj,mul_conj,← ofReal_add,h,ofReal_one]
        have g28:y' 0*(1 - y' 0)≠0:=mul_ne_zero hs0.ne' (sub_pos.mpr hs1).ne'
        have g78:(-(y' 0*(1 - y' 0))⁻¹)•((1 - y' 0)•f0 z'+y' 0•k4 z') =
            h40 M z'+(-(y' 0*(1 - y' 0))⁻¹)•h5 M (y' 0) z':=by
          have q43:(1 - y' 0)•f0 z'+y' 0•k4 z'=h5 M (y' 0) z' - (y' 0*(1 - y' 0))•h40 M z':=by
            simp [h5]
          rw [q43,smul_sub,neg_smul,neg_smul,inv_smul_smul₀ g28];abel
        have hw1:((-(y' 0*(1 - y' 0))⁻¹)•((1 - y' 0)•f0 z'+y' 0•k4 z')).1 =
            (m00*star z'.1+m01*star z'.2)+((-(y' 0*(1 - y' 0))⁻¹:ℝ):ℂ)*(h5 M (y' 0) z').1:=by
          rw [g78];simp [h40,m00,m01,real_smul]
        have hw2:((-(y' 0*(1 - y' 0))⁻¹)•((1 - y' 0)•f0 z'+y' 0•k4 z')).2 =
            (m10*star z'.1+m11*star z'.2)+((-(y' 0*(1 - y' 0))⁻¹:ℝ):ℂ)*(h5 M (y' 0) z').2:=by
          rw [g78];simp [h40,m10,m11,real_smul]
        have h80:(⟨γ s 4,γ s 5⟩:ℂ)=-m00*z'.2+m01*z'.1:=by apply Complex.ext <;> simp [γ,uFn,y',z']
        have h81:(⟨γ s 6,γ s 7⟩:ℂ)=-m10*z'.2+m11*z'.1:=by apply Complex.ext <;> simp [γ,uFn,y',z']
        set sc:ℂ:=((-(y' 0*(1 - y' 0))⁻¹:ℝ):ℂ)
        have h00:((m00*star z'.1+m01*star z'.2)+sc*(h5 M (y' 0) z').1)*z'.1 -
            (-m00*z'.2+m01*z'.1)*star z'.2=m00+sc*(h5 M (y' 0) z').1*z'.1:=by
          linear_combination m00*g60
        have h01:((m00*star z'.1+m01*star z'.2)+sc*(h5 M (y' 0) z').1)*z'.2 +
            (-m00*z'.2+m01*z'.1)*star z'.1=m01+sc*(h5 M (y' 0) z').1*z'.2:=by
          linear_combination m01*g60
        have h10:((m10*star z'.1+m11*star z'.2)+sc*(h5 M (y' 0) z').2)*z'.1 -
            (-m10*z'.2+m11*z'.1)*star z'.2=m10+sc*(h5 M (y' 0) z').2*z'.1:=by
          linear_combination m10*g60
        have h11:((m10*star z'.1+m11*star z'.2)+sc*(h5 M (y' 0) z').2)*z'.2 +
            (-m10*z'.2+m11*z'.1)*star z'.1=m11+sc*(h5 M (y' 0) z').2*z'.2:=by
          linear_combination m11*g60
        have hγ0123:γ s 0=y' 0∧γ s 1=y' 1∧γ s 2=y' 2∧γ s 3=y' 3:=⟨rfl,rfl,rfl,rfl⟩
        have hΨγ_vec:Ψ (γ s)=![(m00+sc*(h5 M (y' 0) z').1*z'.1).re,
            (m00+sc*(h5 M (y' 0) z').1*z'.1).im,
            (m01+sc*(h5 M (y' 0) z').1*z'.2).re,
            (m01+sc*(h5 M (y' 0) z').1*z'.2).im,
            (m10+sc*(h5 M (y' 0) z').2*z'.1).re,
            (m10+sc*(h5 M (y' 0) z').2*z'.1).im,
            (m11+sc*(h5 M (y' 0) z').2*z'.2).re,
            (m11+sc*(h5 M (y' 0) z').2*z'.2).im]:=by
          simp only [Ψ,hγ0123.1,hγ0123.2.1,hγ0123.2.2.1,hγ0123.2.2.2]
          rw [show c4 ![y' 1,y' 2,y' 3]=z' from rfl,hw1,hw2,h80,h81,h00,h01,h10,h11]
        rw [hΨγ_vec];ext j;fin_cases j <;> simp [err,y',z',sc,m00,m01,m10,m11]
      have g29:HasDerivAt (fun s:ℝ=>h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])) 0 0:=by
        have h52:HasDerivAt (fun s:ℝ=>y+s•v) v 0:=by
          simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
        have g79:=(h14 M).differentiable (by simp) y |>.hasFDerivAt
        rw [show y=y+(0:ℝ)•v by simp] at g79
        have hKd:=g79.comp_hasDerivAt 0 h52
        rw [show y+(0:ℝ)•v=y by simp,hv_ker] at hKd
        have q14:=e5.symm.hasFDerivAt.comp_hasDerivAt 0 hKd
        have heq:(e5.symm∘K M∘fun s:ℝ=>y+s•v) =
            fun s:ℝ=>h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]):=by
          ext s <;> simp [K]
        rw [heq,map_zero] at q14;exact q14
      have h65:(h5 M (y 0) z).1=0:=congr_arg Prod.fst h71
      have h66:(h5 M (y 0) z).2=0:=congr_arg Prod.snd h71
      have g30:HasDerivAt (fun s:ℝ=>(h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).1) 0 0 :=
        (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 g29
      have g31:HasDerivAt (fun s:ℝ=>(h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).2) 0 0 :=
        (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 g29
      have h94:DifferentiableAt ℝ (fun s:ℝ=>((-( (y+s•v) 0*(1 - (y+s•v) 0))⁻¹:ℝ):ℂ)) 0:=by
        have q15:DifferentiableAt ℝ (fun s:ℝ=>(y+s•v) 0) 0 :=
          (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
        have hne:(y+(0:ℝ)•v) 0*(1 - (y+(0:ℝ)•v) 0)≠0:=by
          simpa using mul_ne_zero hy0.ne' (sub_pos.mpr hy1).ne'
        exact ofRealCLM.differentiableAt.comp 0 (((q15.mul ((differentiableAt_const _).sub q15)).inv hne).neg)
      have g61:DifferentiableAt ℝ (fun s:ℝ=>c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]) 0 :=
        ((g6.comp (contDiff_pi.mpr fun j=>by
          fin_cases j <;> [exact (smConst.add (smId.mul smConst));
            exact (smConst.add (smId.mul smConst));
            exact (smConst.add (smId.mul smConst))])).differentiable (by simp) 0)
      have h67:∀ {A B:ℝ→ ℂ},DifferentiableAt ℝ A 0→ HasDerivAt B 0 0→ B 0=0 →
          HasDerivAt (fun s:ℝ=>A s*B s) 0 0:=fun hA hB hB0=>by
        simpa [hB0] using hA.hasDerivAt.fun_mul hB
      have h41:∀ {A B:ℝ→ ℂ},HasDerivAt A 0 0→ A 0=0→ DifferentiableAt ℝ B 0 →
          HasDerivAt (fun s:ℝ=>A s*B s) 0 0:=fun hA hA0 hB=>by
        simpa [hA0] using hA.fun_mul hB.hasDerivAt
      have g32:HasDerivAt (fun s:ℝ=>((-( (y+s•v) 0*(1 - (y+s•v) 0))⁻¹:ℝ):ℂ) *
          (h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).1 *
          (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]).1) 0 0:=by
        have h1:=h67 h94 g30 (by simpa [z] using h65)
        exact h41 h1 (by simp [z,h65]) (differentiableAt_fst.comp 0 g61)
      have g33:HasDerivAt (fun s:ℝ=>((-( (y+s•v) 0*(1 - (y+s•v) 0))⁻¹:ℝ):ℂ) *
          (h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).1 *
          (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]).2) 0 0:=by
        have h1:=h67 h94 g30 (by simpa [z] using h65)
        exact h41 h1 (by simp [z,h65]) (differentiableAt_snd.comp 0 g61)
      have g34:HasDerivAt (fun s:ℝ=>((-( (y+s•v) 0*(1 - (y+s•v) 0))⁻¹:ℝ):ℂ) *
          (h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).2 *
          (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]).1) 0 0:=by
        have h1:=h67 h94 g31 (by simpa [z] using h66)
        exact h41 h1 (by simp [z,h66]) (differentiableAt_fst.comp 0 g61)
      have g35:HasDerivAt (fun s:ℝ=>((-( (y+s•v) 0*(1 - (y+s•v) 0))⁻¹:ℝ):ℂ) *
          (h5 M ((y+s•v) 0) (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3])).2 *
          (c4 ![(y+s•v) 1,(y+s•v) 2,(y+s•v) 3]).2) 0 0:=by
        have h1:=h67 h94 g31 (by simpa [z] using h66)
        exact h41 h1 (by simp [z,h66]) (differentiableAt_snd.comp 0 g61)
      have g62:HasDerivAt err 0 0:=by
        rw [hasDerivAt_pi];intro j;fin_cases j
        · exact reCLM.hasFDerivAt.comp_hasDerivAt 0 g32
        · exact imCLM.hasFDerivAt.comp_hasDerivAt 0 g32
        · exact reCLM.hasFDerivAt.comp_hasDerivAt 0 g33
        · exact imCLM.hasFDerivAt.comp_hasDerivAt 0 g33
        · exact reCLM.hasFDerivAt.comp_hasDerivAt 0 g34
        · exact imCLM.hasFDerivAt.comp_hasDerivAt 0 g34
        · exact reCLM.hasFDerivAt.comp_hasDerivAt 0 g35
        · exact imCLM.hasFDerivAt.comp_hasDerivAt 0 g35
      exact ((hasDerivAt_const (0:ℝ) M).fun_add g62 |>.congr_deriv (by simp)).congr_of_eventuallyEq hev
    have hΨ_fd:=(hΨ_diff q h26).hasFDerivAt
    rw [← hγ0] at hΨ_fd
    have g36:=hΨ_fd.comp_hasDerivAt 0 (hγ_sm.differentiable (by simp) 0).hasDerivAt
    have g83Ψ:(fderiv ℝ Ψ q) (deriv γ 0)=0:=by
      rw [hγ0] at g36;exact g36.unique hΨγ_d0
    change LinearMap.det (fderiv ℝ Ψ q:(Fin 8→ ℝ) →ₗ[ℝ] (Fin 8→ ℝ))=0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have h99:deriv γ 0∈LinearMap.ker (fderiv ℝ Ψ q:(Fin 8→ ℝ) →ₗ[ℝ] (Fin 8→ ℝ)):=g83Ψ
    rw [hbot] at h99;exact hγ'_ne h99
  let h45:Set (Fin 8→ ℝ):={q∈UΨ | (fderiv ℝ Ψ q).det=0}
  have h46:MeasurableSet h45:=by
    have g1:ContinuousOn (fun q=>(fderiv ℝ Ψ q).det) UΨ:=by
      have h27:ContinuousOn (fderiv ℝ Ψ) UΨ :=
        (hΨ_smOn.continuousOn_fderivWithin hUΨ_open.uniqueDiffOn (by simp)).congr
          (fun q hq=>(fderivWithin_of_isOpen hUΨ_open hq).symm)
      have h53:Continuous (fun L:(Fin 8→ ℝ) →L[ℝ] (Fin 8→ ℝ)=>L.det):=by
        have heq:(fun L:(Fin 8→ ℝ) →L[ℝ] (Fin 8→ ℝ)=>L.det) =
            fun L=>det (Matrix.of fun r c:Fin 8=>L (single c 1) r):=by
          ext L
          change LinearMap.det (L:(Fin 8→ ℝ) →ₗ[ℝ] (Fin 8→ ℝ))=_
          rw [← LinearMap.det_toMatrix' _]
          congr 1
        rw [heq]
        refine Continuous.matrix_det (continuous_pi fun r=>continuous_pi fun c=>?_)
        exact (continuous_apply r).comp ((ContinuousLinearMap.apply ℝ (Fin 8→ ℝ) (single c 1)).continuous)
      exact h53.comp_continuousOn h27
    have h74:IsOpen {q∈UΨ | (fderiv ℝ Ψ q).det≠0}:=by
      rw [isOpen_iff_mem_nhds]
      intro q ⟨hqU,hqne⟩
      have hca:ContinuousAt (fun x=>(fderiv ℝ Ψ x).det) q:=g1.continuousAt (hUΨ_open.mem_nhds hqU)
      exact Filter.inter_mem (hUΨ_open.mem_nhds hqU) (hca.eventually (isOpen_ne.mem_nhds hqne))
    have g2:h45=UΨ \ {q∈UΨ | (fderiv ℝ Ψ q).det≠0}:=by
      ext q;simp only [h45,mem_sdiff,mem_ofPred_eq,not_and,not_not]
      exact ⟨fun ⟨h1,h2⟩=>⟨h1,fun _=>h2⟩,fun ⟨h1,h2⟩=>⟨h1,h2 h1⟩⟩
    rw [g2];exact hUΨ_open.measurableSet.diff h74.measurableSet
  have g10:volume (Ψ '' h45)=0:=by
    have hle:=addHaar_image_le_lintegral_abs_det_fderiv volume h46
      (fun q hq=>(hΨ_diff q hq.1).hasFDerivAt.hasFDerivWithinAt)
    have q16:∫⁻ q in h45,ENNReal.ofReal |(fderiv ℝ Ψ q).det|=0:=by
      have q44:∀ q∈h45,ENNReal.ofReal |(fderiv ℝ Ψ q).det|=0:=fun q hq=>by simp [hq.2]
      rw [setLIntegral_congr_fun h46 q44];simp
    exact le_antisymm (q16▸hle) bot_le
  have h24:∀ (k:Fin 8) (c:ℝ),volume (Ψ '' {q∈UΨ | q k=c})=0:=fun k c=>by
    let P:Set (Fin 8→ ℝ):={q∈UΨ | q k=c}
    have g63:MeasurableSet P:=hUΨ_open.measurableSet.inter (isClosed_eq (continuous_apply k) ctsConst).measurableSet
    have g84:volume P=0:=by
      let S:Submodule ℝ (Fin 8→ ℝ):=LinearMap.ker (LinearMap.proj k)
      have hne:S≠⊤:=fun htop=>by
        have h99:(single k (1:ℝ):Fin 8→ ℝ)∈S:=by rw [htop];trivial
        simp [S] at h99
      have q45:P⊆(fun x:Fin 8→ ℝ=>x+single k c) '' (S:Set (Fin 8→ ℝ)):=fun q hq=>by
        refine ⟨q - single k c,?_,by simp⟩
        change (q - (single k c:Fin 8→ ℝ)) k=0;simp [hq.2]
      have htr:volume ((fun x:Fin 8→ ℝ=>x+single k c) '' (S:Set (Fin 8→ ℝ)))=0:=by
        rw [Set.image_add_right,measure_preimage_add_right,Measure.addHaar_submodule _ S hne]
      exact measure_mono_null q45 htr
    have hle:=addHaar_image_le_lintegral_abs_det_fderiv volume g63
      (fun q hq=>(hΨ_diff q hq.1).hasFDerivAt.hasFDerivWithinAt)
    rw [setLIntegral_measure_zero P _ g84] at hle
    exact le_antisymm hle bot_le
  let Bad:Set (Fin 8→ ℝ) :=
    (Ψ '' h45) ∪ (Ψ '' {q∈UΨ | q 1=0}) ∪ (Ψ '' {q∈UΨ | q 1=pi/2}) ∪
    (Ψ '' {q∈UΨ | q 2=0}) ∪ (Ψ '' {q∈UΨ | q 3=0})
  have g37:volume Bad=0 :=
    measure_union_null
      (measure_union_null
        (measure_union_null
          (measure_union_null g10 (h24 1 0))
          (h24 1 (pi/2)))
        (h24 2 0))
      (h24 3 0)
  have h68:Bad≠Set.univ:=fun heq=>by
    have h37:0< volume (Metric.ball (0:Fin 8→ ℝ) 1) :=
      isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)
    have hle:=measure_mono (μ:=volume) (Set.subset_univ (Metric.ball (0:Fin 8→ ℝ) 1))
    rw [← heq,g37] at hle;exact not_lt_of_ge hle h37
  obtain ⟨M,hM_nBad⟩:∃ M:Fin 8→ ℝ,M ∉ Bad:=by
    by_contra hall;push Not at hall;exact h68 (Set.eq_univ_iff_forall.mpr hall)
  have g38:M ∉ Ψ '' h45:=fun h=>hM_nBad (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have g85:M ∉ Ψ '' {q∈UΨ | q 1=0}:=fun h=>hM_nBad (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have g39:M ∉ Ψ '' {q∈UΨ | q 1=pi/2}:=fun h=>hM_nBad (Or.inl (Or.inl (Or.inr h)))
  have hM_nα0:M ∉ Ψ '' {q∈UΨ | q 2=0}:=fun h=>hM_nBad (Or.inl (Or.inr h))
  have hM_nβ0:M ∉ Ψ '' {q∈UΨ | q 3=0}:=fun h=>hM_nBad (Or.inr h)
  let h12:Set R₄ :=Set.univ.pi ![Ioo 0 1,Ioo 0 (pi/2),Ioo 0 (2*pi),Ioo 0 (2*pi)]
  let h30:Set R₄ :=Set.univ.pi ![Icc 0 1,Icc 0 (pi/2),Icc 0 (2*pi),Icc 0 (2*pi)]
  have h47:IsOpen h12:=isOpen_set_pi Set.finite_univ fun i _=>by fin_cases i <;> exact isOpen_Ioo
  have h6:IsCompact h30:=isCompact_univ_pi fun i=>by fin_cases i <;> exact isCompact_Icc
  have h21:h12⊆h30:=fun y hy i _=>by
    fin_cases i
    · exact Ioo_subset_Icc_self (hy 0 trivial)
    · exact Ioo_subset_Icc_self (hy 1 trivial)
    · exact Ioo_subset_Icc_self (hy 2 trivial)
    · exact Ioo_subset_Icc_self (hy 3 trivial)
  have h31:∀ y:R₄,K M (y+single 2 (2*pi))=K M y:=fun y=>by
    have he:exp ((2*pi:ℂ)*I)=1:=by simpa [mul_assoc] using exp_two_pi_mul_I
    simp [K,c4,ofReal_add,add_mul,exp_add,he]
  have h32:∀ y:R₄,K M (y+single 3 (2*pi))=K M y:=fun y=>by
    have he:exp ((2*pi:ℂ)*I)=1:=by simpa [mul_assoc] using exp_two_pi_mul_I
    simp [K,c4,ofReal_add,add_mul,exp_add,he]
  have h35:∀ y:R₄,
      K M (y+single 2 (2*pi/3)+single 3 (2*pi/3)) =
      e5 (ω3^2*(h5 M (y 0) (c4 ![y 1,y 2,y 3])).1,
              ω3^2*(h5 M (y 0) (c4 ![y 1,y 2,y 3])).2):=fun y=>by
    let y':R₄:=y+single 2 (2*pi/3)+single 3 (2*pi/3)
    have hω_exp:exp (((2*pi/3:ℝ):ℂ)*I)=ω3:=by
      rw [exp_mul_I,← ofReal_cos,← ofReal_sin,
        show (2*pi/3:ℝ)=pi - pi/3 by ring,
        Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
      exact Complex.ext (by simp [ω3];ring) (by simp [ω3])
    have hh:c4 ![y' 1,y' 2,y' 3] =
        (ω3*(c4 ![y 1,y 2,y 3]).1,ω3*(c4 ![y 1,y 2,y 3]).2):=by
      simp only [y',c4,Pi.add_apply,single_apply,cons_val_zero,cons_val_one,cons_val,
        reduceEq,↓reduceIte,add_zero,ofReal_add,add_mul,exp_add,hω_exp]
      apply Prod.ext <;> ring
    have h0:y' 0=y 0:=by simp [y']
    change K M y'=_
    simp only [K,h0,hh,g23 M (y 0) _ (i0 _)]
  let Z:Set R₄ :={y∈h30 | K M y=0}
  have h23:∀ y∈Z,y∈h12∧(fderiv ℝ (K M) y).det≠0 ∧
      y 2≠2*pi/3∧y 2≠4*pi/3∧y 3≠2*pi/3∧y 3≠4*pi/3:=by
    intro y ⟨hyB,hKy0⟩
    have g64:y 0≠0:=fun h0=>by
      have h1:∑ j:Fin 4,K M y j^2=1:=by
        simp only [K,h0,h5,sub_zero,one_smul,zero_smul,add_zero,zero_mul,o2]
        exact hf0_S3 _ (i0 _)
      simp [hKy0] at h1
    have g65:y 0≠1:=fun h1=>by
      have h2:∑ j:Fin 4,K M y j^2=1:=by
        simp only [K,h1,h5,sub_self,zero_smul,one_smul,zero_add,mul_zero,add_zero,o2]
        exact an (i0 _)
      simp [hKy0] at h2
    have h16:0< y 0∧y 0< 1 :=
      ⟨lt_of_le_of_ne (hyB 0 trivial).1 g64.symm,lt_of_le_of_ne (hyB 0 trivial).2 g65⟩
    obtain ⟨q,h26,hq0,hq1,hq2,hq3,hΨq,hdet_imp⟩:=h15 M y h16.1 h16.2 hKy0
    have g66:(fderiv ℝ (K M) y).det≠0:=fun h0=>g38 ⟨q,⟨h26,hdet_imp h0⟩,hΨq⟩
    have g86:y 1≠0:=fun h0=>g85 ⟨q,⟨h26,by rw [hq1,h0]⟩,hΨq⟩
    have g40:y 1≠pi/2:=fun h0=>g39 ⟨q,⟨h26,by rw [hq1,h0]⟩,hΨq⟩
    have hα_ne0:y 2≠0:=fun h0=>hM_nα0 ⟨q,⟨h26,by rw [hq2,h0]⟩,hΨq⟩
    have hβ_ne0:y 3≠0:=fun h0=>hM_nβ0 ⟨q,⟨h26,by rw [hq3,h0]⟩,hΨq⟩
    have hα_ne2pi:y 2≠2*pi:=fun h2pi=>by
      let ys:R₄:=y - single 2 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h31 ys;rw [show ys+single 2 (2*pi)=y by simp [ys]] at h1;rw [← h1,hKy0]
      have h28:ys 0=y 0:=by simp [ys]
      obtain ⟨q',hq'_m,_,_,hq'2,_,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nα0 ⟨q',⟨hq'_m,by simp [hq'2,ys,h2pi]⟩,hΨq'⟩
    have hβ_ne2pi:y 3≠2*pi:=fun h2pi=>by
      let ys:R₄:=y - single 3 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h32 ys;rw [show ys+single 3 (2*pi)=y by simp [ys]] at h1;rw [← h1,hKy0]
      have h28:ys 0=y 0:=by simp [ys]
      obtain ⟨q',hq'_m,_,_,_,hq'3,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nβ0 ⟨q',⟨hq'_m,by simp [hq'3,ys,h2pi]⟩,hΨq'⟩
    have h17:∀ y':R₄,K M y'=0 →
        K M (y'+single 2 (2*pi/3)+single 3 (2*pi/3))=0:=fun y' hy'=>by
      have h71:h5 M (y' 0) (c4 ![y' 1,y' 2,y' 3])=0:=e5.injective (by simpa [K] using hy')
      rw [h35 y',h71];simp
    have hα_ne_t1:y 2≠2*pi/3:=fun heq=>by
      let y1:R₄:=y+single 2 (2*pi/3)+single 3 (2*pi/3)
      let y2:R₄:=y1+single 2 (2*pi/3)+single 3 (2*pi/3)
      have g41:K M y2=0:=h17 y1 (h17 y hKy0)
      have q17:y2 2=2*pi:=by simp only [y2,y1,Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,heq];ring
      let ys:R₄:=y2 - single 2 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h31 ys;rw [show ys+single 2 (2*pi)=y2 by simp [ys]] at h1;rw [← h1,g41]
      have h28:ys 0=y 0:=by simp [ys,y2,y1]
      obtain ⟨q',hq'_m,_,_,hq'2,_,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nα0 ⟨q',⟨hq'_m,by simp [hq'2,ys,q17]⟩,hΨq'⟩
    have hα_ne_t2:y 2≠4*pi/3:=fun heq=>by
      let y1:R₄:=y+single 2 (2*pi/3)+single 3 (2*pi/3)
      have g42:K M y1=0:=h17 y hKy0
      have q18:y1 2=2*pi:=by simp only [y1,Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,heq];ring
      let ys:R₄:=y1 - single 2 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h31 ys;rw [show ys+single 2 (2*pi)=y1 by simp [ys]] at h1;rw [← h1,g42]
      have h28:ys 0=y 0:=by simp [ys,y1]
      obtain ⟨q',hq'_m,_,_,hq'2,_,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nα0 ⟨q',⟨hq'_m,by simp [hq'2,ys,q18]⟩,hΨq'⟩
    have hβ_ne_t1:y 3≠2*pi/3:=fun heq=>by
      let y1:R₄:=y+single 2 (2*pi/3)+single 3 (2*pi/3)
      let y2:R₄:=y1+single 2 (2*pi/3)+single 3 (2*pi/3)
      have g41:K M y2=0:=h17 y1 (h17 y hKy0)
      have q19:y2 3=2*pi:=by simp only [y2,y1,Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,heq];ring
      let ys:R₄:=y2 - single 3 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h32 ys;rw [show ys+single 3 (2*pi)=y2 by simp [ys]] at h1;rw [← h1,g41]
      have h28:ys 0=y 0:=by simp [ys,y2,y1]
      obtain ⟨q',hq'_m,_,_,_,hq'3,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nβ0 ⟨q',⟨hq'_m,by simp [hq'3,ys,q19]⟩,hΨq'⟩
    have hβ_ne_t2:y 3≠4*pi/3:=fun heq=>by
      let y1:R₄:=y+single 2 (2*pi/3)+single 3 (2*pi/3)
      have g42:K M y1=0:=h17 y hKy0
      have q20:y1 3=2*pi:=by simp only [y1,Pi.add_apply,single_apply,reduceEq,↓reduceIte,add_zero,heq];ring
      let ys:R₄:=y1 - single 3 (2*pi)
      have h54:K M ys=0:=by
        have h1:=h32 ys;rw [show ys+single 3 (2*pi)=y1 by simp [ys]] at h1;rw [← h1,g42]
      have h28:ys 0=y 0:=by simp [ys,y1]
      obtain ⟨q',hq'_m,_,_,_,hq'3,hΨq',_⟩:=h15 M ys (h28▸h16.1) (h28▸h16.2) h54
      exact hM_nβ0 ⟨q',⟨hq'_m,by simp [hq'3,ys,q20]⟩,hΨq'⟩
    refine ⟨fun i _=>?_,g66,hα_ne_t1,hα_ne_t2,hβ_ne_t1,hβ_ne_t2⟩
    fin_cases i
    · exact h16
    · exact ⟨lt_of_le_of_ne (hyB 1 trivial).1 g86.symm,lt_of_le_of_ne (hyB 1 trivial).2 g40⟩
    · exact ⟨lt_of_le_of_ne (hyB 2 trivial).1 hα_ne0.symm,lt_of_le_of_ne (hyB 2 trivial).2 hα_ne2pi⟩
    · exact ⟨lt_of_le_of_ne (hyB 3 trivial).1 hβ_ne0.symm,lt_of_le_of_ne (hyB 3 trivial).2 hβ_ne2pi⟩
  have h48:∀ p∈Z,∃ (φ:OpenPartialHomeomorph R₄  R₄ ),
      (φ:R₄ → R₄ )=K M∧p∈φ.source∧φ.source⊆h12 ∧
      (∀ y∈φ.source,y∈Z→ y=p) ∧
      (∀ y∈φ.source,(0< (fderiv ℝ (K M) p).det→ 0< (fderiv ℝ (K M) y).det) ∧
                       ((fderiv ℝ (K M) p).det< 0→ (fderiv ℝ (K M) y).det< 0)):=by
    intro p hp
    have ⟨hp_open,hp_det,_,_,_,_⟩:=h23 p hp
    have g43:∃ L:R₄  ≃L[ℝ] R₄ ,(L:R₄  →L[ℝ] R₄ )=fderiv ℝ (K M) p:=by
      have g83:LinearMap.ker (fderiv ℝ (K M) p:R₄  →ₗ[ℝ] R₄ )=⊥:=by
        by_contra hne
        exact hp_det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
      have q21:Function.Injective (fderiv ℝ (K M) p:R₄  →ₗ[ℝ] R₄ ) :=
        LinearMap.ker_eq_bot.mp g83
      have hbi:Function.Bijective (fderiv ℝ (K M) p:R₄  →ₗ[ℝ] R₄ ) :=
        ⟨q21,LinearMap.injective_iff_surjective.mp q21⟩
      exact ⟨(LinearEquiv.ofBijective (fderiv ℝ (K M) p:R₄  →ₗ[ℝ] R₄ ) hbi).toContinuousLinearEquiv,
        by ext v j;rfl⟩
    obtain ⟨L,hL⟩:=g43
    have h95:HasStrictFDerivAt (K M) (L:R₄  →L[ℝ] R₄ ) p:=by
      rw [hL];exact (h14 M).contDiffAt.hasStrictFDerivAt (by simp)
    let φ0:=h95.toOpenPartialHomeomorph (K M)
    have h38:p∈φ0.source:=h95.mem_toOpenPartialHomeomorph_source
    have h59:Continuous (fun y:R₄=>(fderiv ℝ (K M) y).det):=by
      have h27:Continuous (fderiv ℝ (K M)):=((h14 M).fderiv_right (m:=∞) (by simp)).continuous
      have h53:=detContinuous
      exact h53.comp h27
    let h36:Set R₄  :=
      if 0< (fderiv ℝ (K M) p).det then {y | 0< (fderiv ℝ (K M) y).det} else {y | (fderiv ℝ (K M) y).det< 0}
    have h75:IsOpen h36:=by
      by_cases h37:0< (fderiv ℝ (K M) p).det
      · simp only [h36,h37,↓reduceIte];exact isOpen_lt ctsConst h59
      · simp only [h36,h37,↓reduceIte];exact isOpen_lt h59 ctsConst
    have g67:p∈h36:=by
      by_cases h37:0< (fderiv ℝ (K M) p).det
      · simp [h36,h37]
      · simp only [h36,h37,↓reduceIte];exact lt_of_le_of_ne (not_lt.mp h37) hp_det
    let U:Set R₄ :=φ0.source ∩ h12 ∩ h36
    have h33:IsOpen U:=(φ0.open_source.inter h47).inter h75
    have g68:p∈U:=⟨⟨h38,hp_open⟩,g67⟩
    let φ:=φ0.restrOpen U h33
    refine ⟨φ,rfl,⟨h38,g68⟩,fun y hy=>hy.2.1.2,fun y hy hyZ=>?_,fun y hy=>?_⟩
    · exact φ0.injOn hy.1 h38 (by change K M y=K M p;rw [hyZ.2,hp.2])
    · have hys:y∈h36:=hy.2.2
      constructor
      · intro h37;simpa [h36,h37] using hys
      · intro hneg;have hn:¬ 0< (fderiv ℝ (K M) p).det:=by linarith
        simpa [h36,hn] using hys
  have g11:IsClosed Z:=h6.isClosed.inter (isClosed_eq (h14 M).continuous ctsConst)
  have g69:IsCompact Z:=h6.of_isClosed_subset g11 (fun _ h=>h.1)
  have g44:Z.Finite:=by
    have:DiscreteTopology Z:=by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨p,hp⟩
      obtain ⟨φ,_,h38,_,huniq,_⟩:=h48 p hp
      rw [isOpen_induced_iff]
      refine ⟨φ.source,φ.open_source,?_⟩
      ext ⟨y,hy⟩;simp only [Set.mem_preimage,Set.mem_singleton_iff,Subtype.mk.injEq]
      exact ⟨fun hy_src=>huniq y hy_src hy,fun heq=>heq▸h38⟩
    exact Set.finite_coe_iff.mpr (Set.finite_univ_iff.mp (isCompact_iff_isCompact_univ.mp g69).finite_of_discrete)
  classical
  let h18:Finset R₄ :=g44.toFinset
  have h13:∀ p,p∈h18↔p∈Z:=fun p=>g44.mem_toFinset
  have g70:∀ p∈h18,∃ (U:Set R₄ ),
      IsOpen U∧p∈U∧U⊆h12∧InjOn (K M) U∧IsOpen (K M '' U)∧(0:R₄)∈K M '' U ∧
      (∀ y∈U,(0< (fderiv ℝ (K M) p).det→ 0< (fderiv ℝ (K M) y).det) ∧
                ((fderiv ℝ (K M) p).det< 0→ (fderiv ℝ (K M) y).det< 0)) ∧
      (∀ q∈h18,q≠p→ ∀ y∈U,dist y p< dist p q/2):=by
    intro p hp
    obtain ⟨φ,hφ_coe,h38,hφ_sub,_,hφ_sign⟩:=h48 p ((h13 p).mp hp)
    let h34:=h18.erase p
    let r:ℝ:=if h:h34.Nonempty then
        (h34.inf' h (fun q=>dist p q))/3 else 1
    have g87:0< r:=by
      by_cases h:h34.Nonempty
      · simp only [r,h,↓reduceDIte]
        have q51:0< h34.inf' h (fun q=>dist p q) :=
          (Finset.lt_inf'_iff h).mpr fun q hq=>dist_pos.mpr (Ne.symm (Finset.ne_of_mem_erase hq))
        linarith
      · simp [r,h]
    let U:Set R₄ :=φ.source ∩ Metric.ball p r
    have h33:IsOpen U:=φ.open_source.inter isOpen_ball
    have g68:p∈U:=⟨h38,Metric.mem_ball_self g87⟩
    have hφ_im:K M '' U=φ '' U:=by rw [hφ_coe]
    have h82:IsOpen (K M '' U):=by
      rw [hφ_im]
      exact φ.isOpen_image_of_subset_source h33 Set.inter_subset_left
    refine ⟨U,h33,g68,Set.inter_subset_left.trans hφ_sub,
      (hφ_coe▸φ.injOn).mono Set.inter_subset_left,h82,
      ⟨p,g68,((h13 p).mp hp).2⟩,fun y hy=>hφ_sign y hy.1,fun q hq hqp y hy=>?_⟩
    have g80:q∈h34:=Finset.mem_erase.mpr ⟨hqp,hq⟩
    have hne:h34.Nonempty:=⟨q,g80⟩
    have q50:r≤ dist p q/3:=by
      simp only [r,hne,↓reduceDIte]
      have:=Finset.inf'_le (f:=fun q=>dist p q) g80
      linarith
    have q52:0< dist p q:=dist_pos.mpr (Ne.symm hqp)
    have hd1:dist y p< r:=hy.2
    linarith
  choose Uf hUf_open hUf_mem hUf_sub hUf_inj hUf_im_open hUf_zero hUf_sign hUf_rad using g70
  let Uof:R₄ → Set R₄ :=fun p=>if hp:p∈h18 then Uf p hp else ∅
  have h43:∀ p∈h18,IsOpen (Uof p):=fun p hp=>by simp only [Uof,hp,↓reduceDIte];exact hUf_open p hp
  have h55:∀ p∈h18,Uof p⊆h12:=fun p hp=>by simp only [Uof,hp,↓reduceDIte];exact hUf_sub p hp
  have g12:Set.PairwiseDisjoint (h18:Set R₄ ) Uof:=by
    intro p hp q hq hpq
    rw [Function.onFun,Set.disjoint_left]
    intro y hyp hyq
    have hp':p∈h18:=hp
    have hq':q∈h18:=hq
    simp only [Uof,hp',hq',↓reduceDIte] at hyp hyq
    have h1:dist y p< dist p q/2:=hUf_rad p hp' q hq' hpq.symm y hyp
    have h2:dist y q< dist q p/2:=hUf_rad q hq' p hp' hpq y hyq
    rw [dist_comm q p] at h2
    have q46:=dist_triangle p y q
    rw [dist_comm p y] at q46
    linarith
  have h69:Continuous (fun y:R₄=>(fderiv ℝ (K M) y).det):=by
    have h27:Continuous (fderiv ℝ (K M)):=((h14 M).fderiv_right (m:=∞) (by simp)).continuous
    have h53:=detContinuous
    exact h53.comp h27
  have h58:∀ δ:ℝ,0< δ →
      -(((1+3*(mDeg:ℝ))*(1+δ^2)⁻¹^2)*(2*pi^2)) =
      ∫ y in h12,(4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)*(fderiv ℝ (K M) y).det:=by
    intro δ hδ
    let ρδ:ℝ→ ℝ:=fun s=>(d7 (δ^2/2) (s+δ^2))⁻¹^2
    have hρδ_sm:Smooth ρδ :=
      (((d6 (δ^2/2)).comp (smId.add smConst)).inv
        (fun s=>(c8 (by positivity:0< δ^2/2) _).ne')).pow 2
    have hρδ_val:∀ s:ℝ,0≤ s→ ρδ s=(s+δ^2)⁻¹^2∧deriv ρδ s=-2*(s+δ^2)⁻¹^3:=fun s hs=>by
      have hnb:ρδ =ᶠ[nhds s] fun u=>(u+δ^2)⁻¹^2:=by
        have h76:IsOpen {u:ℝ | δ^2/2< u+δ^2}:=isOpen_lt ctsConst (continuous_id.add ctsConst)
        filter_upwards [h76.mem_nhds (show δ^2/2< s+δ^2 by nlinarith [sq_pos_of_pos hδ])] with u hu
        simp only [ρδ,b4 (by positivity:0< δ^2/2) hu.le]
      have h73:ρδ s=(s+δ^2)⁻¹^2:=hnb.eq_of_nhds
      have hne:s+δ^2≠0:=by positivity
      have hd:HasDerivAt (fun u:ℝ=>(u+δ^2)⁻¹^2) (-2*(s+δ^2)⁻¹^3) s:=by
        have h1:HasDerivAt (fun u:ℝ=>(u+δ^2)⁻¹) (-((s+δ^2)^2)⁻¹) s:=by
          refine (((hasDerivAt_id s).add_const (δ^2)).inv hne).congr_deriv ?_
          simp only [id_eq];ring
        refine (h1.pow 2).congr_deriv ?_
        rw [← inv_pow];ring
      exact ⟨h73,(hd.congr_of_eventuallyEq hnb).deriv⟩
    let A0:R₄ → ℝ:=fun z=>det (Matrix.of ![K M z,a8 (K M) z 1,a8 (K M) z 2,a8 (K M) z 3])
    let A1:R₄ → ℝ:=fun z=>det (Matrix.of ![K M z,a8 (K M) z 0,a8 (K M) z 2,a8 (K M) z 3])
    let A2:R₄ → ℝ:=fun z=>det (Matrix.of ![K M z,a8 (K M) z 0,a8 (K M) z 1,a8 (K M) z 3])
    let A3:R₄ → ℝ:=fun z=>det (Matrix.of ![K M z,a8 (K M) z 0,a8 (K M) z 1,a8 (K M) z 2])
    let R:R₄ → ℝ:=fun z=>ρδ (∑ j:Fin 4,K M z j^2)
    have h25:∀ k:Fin 4,Smooth (fun z=>a8 (K M) z k):=fun k =>
      ((h14 M).fderiv_right (m:=∞) (by simp)).clm_apply smConst
    have h51 := @smoothDet
    have h96:Smooth R:=hρδ_sm.comp (ContDiff.sum fun j _=>((contDiff_pi.mp (h14 M)) j).pow 2)
    have h83:Smooth (fun z=>R z*A0 z):=h96.mul (h51 _ _ _ _ (h14 M) (h25 1) (h25 2) (h25 3))
    have g45:Smooth (fun z=>R z*A1 z):=h96.mul (h51 _ _ _ _ (h14 M) (h25 0) (h25 2) (h25 3))
    have g46:Smooth (fun z=>R z*A2 z):=h96.mul (h51 _ _ _ _ (h14 M) (h25 0) (h25 1) (h25 3))
    have g47:Smooth (fun z=>R z*A3 z):=h96.mul (h51 _ _ _ _ (h14 M) (h25 0) (h25 1) (h25 2))
    have g71:∀ y:R₄,
        a8 (fun z=>R z*A0 z) y 0 - a8 (fun z=>R z*A1 z) y 1 +
        a8 (fun z=>R z*A2 z) y 2 - a8 (fun z=>R z*A3 z) y 3 =
        (4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)*(fderiv ℝ (K M) y).det:=fun y=>by
      have hd:=x8 (h14 M) hρδ_sm y
      have hnn:0≤ ∑ j:Fin 4,K M y j^2:=sum_nonneg fun j _=>sq_nonneg _
      have ⟨hv,hdv⟩:=hρδ_val (∑ j:Fin 4,K M y j^2) hnn
      have hne:(∑ j:Fin 4,K M y j^2)+δ^2≠0:=by positivity
      rw [hd,hv,hdv];congr 1;field_simp [hne];ring
    have g13:Continuous (fun y:R₄ =>
        (4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)*(fderiv ℝ (K M) y).det):=by
      have h56:Continuous (fun y:R₄=>∑ j:Fin 4,K M y j^2) :=
        continuous_finsetSum _ fun j _=>((continuous_apply j).comp (h14 M).continuous).pow 2
      have h70:∀ y:R₄,((∑ j:Fin 4,K M y j^2)+δ^2)^3≠0:=fun y =>
        pow_ne_zero 3 (by have hnn:0≤ ∑ j:Fin 4,K M y j^2:=sum_nonneg fun j _=>sq_nonneg _;positivity)
      fun_prop (disch:=assumption)
    have hab:∀ i:Fin 4,(![0,0,0,0]:R₄) i≤ ![1,pi/2,2*pi,2*pi] i:=fun i=>by
      fin_cases i <;> simp <;> linarith [pi_pos]
    have g14:h12=Set.univ.pi (fun i:Fin 4 =>
        Ioo ((![0,0,0,0]:R₄) i) (![1,pi/2,2*pi,2*pi] i)):=by
      ext y;simp only [h12,Set.mem_univ_pi];refine forall_congr' fun i=>?_;fin_cases i <;> rfl
    rw [g14,n8 hab g13]
    simp only [cons_val_zero,cons_val_one,cons_val]
    simp_rw [← g71]
    have q22 := @integralFourAdd
    have g81 := @integralFourSub
    have h0c:=e2 h83 0;have h1c:=e2 g45 1
    have h2c:=e2 g46 2;have h3c:=e2 g47 3
    rw [g81 (f:=fun y=>a8 (fun z=>R z*A0 z) y 0 - a8 (fun z=>R z*A1 z) y 1+a8 (fun z=>R z*A2 z) y 2)
          (g:=fun y=>a8 (fun z=>R z*A3 z) y 3) ((h0c.sub h1c).add h2c) h3c,
        q22 (f:=fun y=>a8 (fun z=>R z*A0 z) y 0 - a8 (fun z=>R z*A1 z) y 1)
          (g:=fun y=>a8 (fun z=>R z*A2 z) y 2) (h0c.sub h1c) h2c,
        g81 h0c h1c,
      ae h83,z8 g45,ac g46,af g47]
    have q23:∀ t r β,R ![t,r,2*pi,β]*A2 ![t,r,2*pi,β]=R ![t,r,0,β]*A2 ![t,r,0,β]:=fun t r β=>by
      have hpt:![t,r,2*pi,β]=![t,r,0,β]+single 2 (2*pi):=by ext j;fin_cases j <;> simp
      have h84:∀ k,a8 (K M) (![t,r,0,β]+single 2 (2*pi)) k=a8 (K M) ![t,r,0,β] k:=fun k=>by
        simp only [a8];conv_rhs=>rw [(funext h31).symm];rw [fderiv_comp_add_right]
      simp only [R,A2,hpt,h31,h84]
    have q24:∀ t r α,R ![t,r,α,2*pi]*A3 ![t,r,α,2*pi]=R ![t,r,α,0]*A3 ![t,r,α,0]:=fun t r α=>by
      have hpt:![t,r,α,2*pi]=![t,r,α,0]+single 3 (2*pi):=by ext j;fin_cases j <;> simp
      have h84:∀ k,a8 (K M) (![t,r,α,0]+single 3 (2*pi)) k=a8 (K M) ![t,r,α,0] k:=fun k=>by
        simp only [a8];conv_rhs=>rw [(funext h32).symm];rw [fderiv_comp_add_right]
      simp only [R,A3,hpt,h32,h84]
    have hr0:∀ t α β,A1 ![t,0,α,β]=0:=fun t α β=>by
      have g48:a8 (K M) ![t,0,α,β] 3=0:=by
        have h85:(fun s=>K M (update ![t,0,α,β] 3 s))=fun _=>K M ![t,0,α,β]:=by
          ext s j;simp [K,c4]
        have h1:=hasDerivAt_update_pderiv' ((h14 M).differentiable (by simp) ![t,0,α,β]) 3
        have h2:HasDerivAt (fun s=>K M (update ![t,0,α,β] 3 s)) 0 β:=by
          rw [h85];exact hasDerivAt_const β _
        exact h1.unique h2
      simp [A1,g48,g3]
    have q25:∀ t α β,A1 ![t,pi/2,α,β]=0:=fun t α β=>by
      have g49:a8 (K M) ![t,pi/2,α,β] 2=0:=by
        have h85:(fun s=>K M (update ![t,pi/2,α,β] 2 s))=fun _=>K M ![t,pi/2,α,β]:=by
          ext s j;simp [K,c4]
        have h1:=hasDerivAt_update_pderiv' ((h14 M).differentiable (by simp) ![t,pi/2,α,β]) 2
        have h2:HasDerivAt (fun s=>K M (update ![t,pi/2,α,β] 2 s)) 0 α:=by
          rw [h85];exact hasDerivAt_const α _
        exact h1.unique h2
      simp [A1,g49,g3]
    simp only [q25,hr0,mul_zero,q23,q24,sub_self,integral_zero,sub_zero,add_zero]
    have g88:∀ r α β,R ![1,r,α,β]*A0 ![1,r,α,β] =
        (1+δ^2)⁻¹^2*det (Matrix.of ![e5 (k4 (c4 ![r,α,β])),
          a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 0,
          a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 1,
          a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 2]):=fun r α β=>by
      have hns:∑ j:Fin 4,K M ![1,r,α,β] j^2=1:=by
        simp only [K,cons_val_zero,cons_val_one,cons_val,h5,sub_self,zero_smul,
          one_smul,zero_add,mul_zero,add_zero,o2]
        exact an (i0 _)
      have hR1:R ![1,r,α,β]=(1+δ^2)⁻¹^2:=by rw [show R ![1,r,α,β]=ρδ 1 by simp [R,hns]];exact (hρδ_val 1 zero_le_one).1
      have h39:∀ k:Fin 3,a8 (K M) ![1,r,α,β] k.succ =
          a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] k:=fun k=>by
        have g50:Smooth (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) :=
          e5.contDiff.comp (p8.comp g6)
        have h1:=hasDerivAt_update_pderiv' ((h14 M).differentiable (by simp) ![1,r,α,β]) k.succ
        have h2:=hasDerivAt_update_pderiv' (g50.differentiable (by simp) ![r,α,β]) k
        have ht:(![1,r,α,β] k.succ)=(![r,α,β] k):=by fin_cases k <;> rfl
        have g51:(fun s=>K M (update ![1,r,α,β] k.succ s)) =
            fun s=>e5 (k4 (c4 (update ![r,α,β] k s))):=by
          funext s
          have h0:update ![1,r,α,β] k.succ s 0=1:=by fin_cases k <;> simp
          have g89:![update ![1,r,α,β] k.succ s 1,update ![1,r,α,β] k.succ s 2,
              update ![1,r,α,β] k.succ s 3]=update ![r,α,β] k s:=by
            ext j;fin_cases k <;> fin_cases j <;> simp
          simp only [K,h0,g89,h5,sub_self,zero_smul,one_smul,zero_add,mul_zero,add_zero]
        rw [g51,ht] at h1;exact h1.unique h2
      have hK1:K M ![1,r,α,β]=e5 (k4 (c4 ![r,α,β])):=by
        simp [K,h5]
      have g90:a8 (K M) ![1,r,α,β] 1=a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 0:=h39 0
      have g49:a8 (K M) ![1,r,α,β] 2=a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 1:=h39 1
      have g48:a8 (K M) ![1,r,α,β] 3=a8 (fun x:Fin 3→ ℝ=>e5 (k4 (c4 x))) ![r,α,β] 2:=h39 2
      simp only [hR1,A0,hK1,g90,g49,g48]
    have g91:∀ r α β,R ![0,r,α,β]*A0 ![0,r,α,β] =
        (1+δ^2)⁻¹^2*det (Matrix.of ![e5 (f0 (c4 ![r,α,β])),
          a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 0,
          a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 1,
          a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 2]):=fun r α β=>by
      have hns:∑ j:Fin 4,K M ![0,r,α,β] j^2=1:=by
        simp only [K,cons_val_zero,cons_val_one,cons_val,h5,sub_zero,one_smul,
          zero_smul,add_zero,zero_mul,o2]
        exact hf0_S3 _ (i0 _)
      have hR0:R ![0,r,α,β]=(1+δ^2)⁻¹^2:=by rw [show R ![0,r,α,β]=ρδ 1 by simp [R,hns]];exact (hρδ_val 1 zero_le_one).1
      have h39:∀ k:Fin 3,a8 (K M) ![0,r,α,β] k.succ =
          a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] k:=fun k=>by
        have g50:Smooth (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) :=
          e5.contDiff.comp (hf0_sm.comp g6)
        have h1:=hasDerivAt_update_pderiv' ((h14 M).differentiable (by simp) ![0,r,α,β]) k.succ
        have h2:=hasDerivAt_update_pderiv' (g50.differentiable (by simp) ![r,α,β]) k
        have ht:(![0,r,α,β] k.succ)=(![r,α,β] k):=by fin_cases k <;> rfl
        have g51:(fun s=>K M (update ![0,r,α,β] k.succ s)) =
            fun s=>e5 (f0 (c4 (update ![r,α,β] k s))):=by
          funext s
          have h0:update ![0,r,α,β] k.succ s 0=0:=by fin_cases k <;> simp
          have g89:![update ![0,r,α,β] k.succ s 1,update ![0,r,α,β] k.succ s 2,
              update ![0,r,α,β] k.succ s 3]=update ![r,α,β] k s:=by
            ext j;fin_cases k <;> fin_cases j <;> simp
          simp only [K,h0,g89,h5,sub_zero,one_smul,zero_smul,add_zero,zero_mul]
        rw [g51,ht] at h1;exact h1.unique h2
      have hK0:K M ![0,r,α,β]=e5 (f0 (c4 ![r,α,β])):=by
        simp [K,h5]
      have g90:a8 (K M) ![0,r,α,β] 1=a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 0:=h39 0
      have g49:a8 (K M) ![0,r,α,β] 2=a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 1:=h39 1
      have g48:a8 (K M) ![0,r,α,β] 3=a8 (fun x:Fin 3→ ℝ=>e5 (f0 (c4 x))) ![r,α,β] 2:=h39 2
      simp only [hR0,A0,hK0,g90,g49,g48]
    have hc3 := @continuousThree
    have hcB:=hc3 h83.continuous
    simp_rw [integral_sub (((hcB 1).2.2 _ _).intervalIntegrable _ _) (((hcB 0).2.2 _ _).intervalIntegrable _ _)]
    simp_rw [integral_sub (((hcB 1).2.1 _).intervalIntegrable _ _) (((hcB 0).2.1 _).intervalIntegrable _ _)]
    rw [integral_sub ((hcB 1).1.intervalIntegrable _ _) ((hcB 0).1.intervalIntegrable _ _)]
    simp_rw [g88,g91,integral_const_mul]
    change _=(1+δ^2)⁻¹^2*h9 k4 - (1+δ^2)⁻¹^2*h9 f0
    rw [bv,hmDeg];ring
  let σ:R₄ → ℤ:=fun p=>if 0< (fderiv ℝ (K M) p).det then 1 else -1
  let h29:Set R₄ :=⋃ p∈h18,Uof p
  have h57:IsOpen h29:=isOpen_iUnion fun p=>isOpen_iUnion fun hp=>h43 p hp
  have h60:h29⊆h12:=Set.iUnion₂_subset fun p hp=>h55 p hp
  have h86:MeasurableSet h29:=h57.measurableSet
  let Fδ:ℝ→ R₄ → ℝ:=fun δ y =>
    (4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)*(fderiv ℝ (K M) y).det
  have hFδ_cont:∀ δ:ℝ,0< δ→ Continuous (Fδ δ):=fun δ hδ=>by
    have h56:Continuous (fun y:R₄=>∑ j:Fin 4,K M y j^2) :=
      continuous_finsetSum _ fun j _=>((continuous_apply j).comp (h14 M).continuous).pow 2
    have h70:∀ y:R₄,((∑ j:Fin 4,K M y j^2)+δ^2)^3≠0:=fun y =>
      pow_ne_zero 3 (by have hnn:0≤ ∑ j:Fin 4,K M y j^2:=sum_nonneg fun j _=>sq_nonneg _;positivity)
    show Continuous fun y:R₄=>(4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)*(fderiv ℝ (K M) y).det
    fun_prop (disch:=assumption)
  have hFδ_int:∀ δ:ℝ,0< δ→ IntegrableOn (Fδ δ) h12 volume:=fun δ hδ=>by
    have g15:IntegrableOn (Fδ δ) h30 volume :=
      (hFδ_cont δ hδ).continuousOn.integrableOn_compact h6
    exact g15.mono_set h21
  obtain ⟨R0,hR0⟩:=h6.exists_bound_of_continuousOn
    ((continuous_finsetSum Finset.univ fun j:Fin 4=>fun _=>((continuous_apply j).comp (h14 M).continuous).pow 2).continuousOn)
  let h19:ℝ:=sqrt (max R0 1+1)
  have h20:0< h19:=sqrt_pos.mpr (by positivity)
  have h77:∀ y∈h30,∑ j:Fin 4,K M y j^2< h19^2:=fun y hy=>by
    have hb:=hR0 y hy
    have hnn:0≤ ∑ j:Fin 4,K M y j^2:=sum_nonneg fun j _=>sq_nonneg _
    change ‖∑ j:Fin 4,K M y j^2‖≤ R0 at hb
    rw [norm_eq_abs,abs_of_nonneg hnn] at hb
    simp only [h19];rw [sq_sqrt (by positivity)];linarith [le_max_left R0 1]
  have g72:∀ p∈h18,Tendsto (fun δ:ℝ=>∫ y in Uof p,Fδ δ y)
      (nhdsWithin 0 (Ioi 0)) (nhds ((σ p:ℝ)*(2*pi^2))):=by
    intro p hp
    have h33:=h43 p hp
    have h97:MeasurableSet (Uof p):=h33.measurableSet
    have g92:InjOn (K M) (Uof p):=by simp only [Uof,hp,↓reduceDIte];exact hUf_inj p hp
    have g52:IsOpen (K M '' Uof p):=by simp only [Uof,hp,↓reduceDIte];exact hUf_im_open p hp
    have g93:(0:R₄)∈K M '' Uof p:=by simp only [Uof,hp,↓reduceDIte];exact hUf_zero p hp
    obtain ⟨ε,hε_pos,hε_ball⟩:=Metric.isOpen_iff.mp g52 0 g93
    have g16:{x:R₄ | ∑ j:Fin 4,x j^2< ε^2}⊆K M '' Uof p:=fun x hx=>by
      apply hε_ball;rw [mem_ball,dist_zero_right,pi_norm_lt_iff hε_pos]
      intro j
      have hle:x j^2≤ ∑ k:Fin 4,x k^2:=single_le_sum (fun k _=>sq_nonneg _) (mem_univ j)
      have hlt:∑ k:Fin 4,x k^2< ε^2:=hx
      have hsq:|x j|^2< ε^2:=by rw [sq_abs];linarith
      rw [norm_eq_abs];by_contra h;push Not at h
      have q53:ε^2≤ |x j|^2:=by nlinarith [abs_nonneg (x j)]
      linarith
    have h98:K M '' Uof p⊆{x:R₄ | ∑ j:Fin 4,x j^2< h19^2}:=by
      rintro _ ⟨y,hy,rfl⟩;exact h77 y (h21 (h55 p hp hy))
    have g17:∀ y∈Uof p,(fderiv ℝ (K M) y).det=(σ p:ℝ)*|(fderiv ℝ (K M) y).det|:=fun y hy=>by
      have hs:(0< (fderiv ℝ (K M) p).det→ 0< (fderiv ℝ (K M) y).det) ∧
          ((fderiv ℝ (K M) p).det< 0→ (fderiv ℝ (K M) y).det< 0):=by
        simp only [Uof,hp,↓reduceDIte] at hy;exact hUf_sign p hp y hy
      by_cases h37:0< (fderiv ℝ (K M) p).det
      · have q26:=hs.1 h37
        simp [σ,h37,abs_of_pos q26]
      · have q27:(fderiv ℝ (K M) p).det< 0:=lt_of_le_of_ne (not_lt.mp h37) (h23 p ((h13 p).mp hp)).2.1
        have q28:=hs.2 q27
        simp [σ,h37,abs_of_neg q28]
    have g73:∀ δ:ℝ,0< δ→ (∫ y in Uof p,Fδ δ y) =
        (σ p:ℝ)*∫ x in K M '' Uof p,4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3:=fun δ hδ=>by
      have g94:∀ y∈Uof p,Fδ δ y=(σ p:ℝ)*(|(fderiv ℝ (K M) y).det| •
          (4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3)):=fun y hy=>by
        set fac:=4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3
        change fac*(fderiv ℝ (K M) y).det=(σ p:ℝ)*(|(fderiv ℝ (K M) y).det|•fac)
        (conv_lhs=>rw [g17 y hy]);rw [smul_eq_mul];ring
      rw [setIntegral_congr_fun h97 g94,MeasureTheory.integral_const_mul,
        ← integral_image_eq_integral_abs_det_fderiv_smul (g:=fun x:R₄=>4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3)
          volume h97
          (fun y _=>((h14 M).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt) g92]
    have g53:Tendsto (fun δ:ℝ=>∫ x in K M '' Uof p,4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3)
        (nhdsWithin 0 (Ioi 0)) (nhds (2*pi^2)):=by
      have g95:Tendsto (fun δ:ℝ=>(ε^4/(ε^2+δ^2)^2)*(2*pi^2))
          (nhdsWithin 0 (Ioi 0)) (nhds (2*pi^2)):=by
        have hc:ContinuousAt (fun δ:ℝ=>(ε^4/(ε^2+δ^2)^2)*(2*pi^2)) 0:=by
          fun_prop (disch:=positivity)
        have h73:(ε^4/(ε^2+(0:ℝ)^2)^2)*(2*pi^2)=2*pi^2:=by
          have hne:ε≠0:=hε_pos.ne';field_simp [hne];ring
        have ht:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        rwa [h73] at ht
      have q29:Tendsto (fun δ:ℝ=>(h19^4/(h19^2+δ^2)^2)*(2*pi^2))
          (nhdsWithin 0 (Ioi 0)) (nhds (2*pi^2)):=by
        have hc:ContinuousAt (fun δ:ℝ=>(h19^4/(h19^2+δ^2)^2)*(2*pi^2)) 0:=by
          fun_prop (disch:=positivity)
        have h73:(h19^4/(h19^2+(0:ℝ)^2)^2)*(2*pi^2)=2*pi^2:=by
          have hne:h19≠0:=h20.ne';field_simp [hne];ring
        have ht:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        rwa [h73] at ht
      have kernelInt (δ : ℝ) (hδ : 0 < δ) : IntegrableOn (fun x:R₄=>4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3)
          {x:R₄ | ∑ j:Fin 4,x j^2< h19^2} volume:=by
        have g54:Continuous (fun x:R₄=>4*δ^2/((∑ j:Fin 4,x j^2)+δ^2)^3):=by
          have h56:Continuous (fun x:R₄=>∑ j:Fin 4,x j^2) :=
            continuous_finsetSum _ fun j _=>(continuous_apply j).pow 2
          have h70:∀ x:R₄,((∑ j:Fin 4,x j^2)+δ^2)^3≠0:=fun x =>
            pow_ne_zero 3 (by have hnn:0≤ ∑ j:Fin 4,x j^2:=sum_nonneg fun j _=>sq_nonneg _;positivity)
          fun_prop (disch:=assumption)
        have h44:{x:R₄ | ∑ j:Fin 4,x j^2< h19^2}⊆closedBall 0 h19:=fun x hx=>by
          rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg h20.le]
          intro j
          have hle:x j^2≤ ∑ k:Fin 4,x k^2:=single_le_sum (fun k _=>sq_nonneg _) (mem_univ j)
          have hlt:∑ k:Fin 4,x k^2< h19^2:=hx
          have hsq:|x j|^2< h19^2:=by rw [sq_abs];linarith
          rw [norm_eq_abs];by_contra h;push Not at h
          have hgt:h19^2< |x j|^2:=by nlinarith [h20]
          linarith
        exact (g54.continuousOn.integrableOn_compact (isCompact_closedBall 0 h19)).mono_set h44
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g95 q29 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ)
        rw [← q5 hε_pos hδ]
        have h87:=kernelInt δ hδ
        exact setIntegral_mono_set (h87.mono_set h98)
          (Eventually.of_forall fun x=>by
            have hnn:0≤ ∑ j:Fin 4,x j^2:=sum_nonneg fun j _=>sq_nonneg _
            positivity)
          g16.eventuallyLE
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ)
        rw [← q5 h20 hδ]
        have h87:=kernelInt δ hδ
        exact setIntegral_mono_set h87
          (Eventually.of_forall fun x=>by
            have hnn:0≤ ∑ j:Fin 4,x j^2:=sum_nonneg fun j _=>sq_nonneg _
            positivity)
          h98.eventuallyLE
    exact (g53.const_mul (σ p:ℝ)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ);exact (g73 δ hδ).symm)
  have g18:Tendsto (fun δ:ℝ=>∫ y in h12 \ h29,Fδ δ y)
      (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
    let g96:Set R₄ :=h30 \ h29
    have h88:IsCompact g96:=h6.diff h57
    by_cases hne:g96.Nonempty
    · have h56:Continuous (fun y:R₄=>∑ j:Fin 4,K M y j^2) :=
        continuous_finsetSum _ fun j _=>((continuous_apply j).comp (h14 M).continuous).pow 2
      obtain ⟨yMin,hyMin_m,hyMin⟩:=h88.exists_isMinOn hne h56.continuousOn
      set h89:ℝ:=∑ j:Fin 4,K M yMin j^2
      have g19:0< h89:=by
        have q30:K M yMin≠0:=fun h0=>by
          have hz:yMin∈h18:=(h13 yMin).mpr ⟨hyMin_m.1,h0⟩
          have h99:yMin∈h29:=Set.mem_iUnion₂.mpr ⟨yMin,hz,by simp only [Uof,hz,↓reduceDIte];exact hUf_mem yMin hz⟩
          exact hyMin_m.2 h99
        obtain ⟨j,hj⟩:∃ j:Fin 4,K M yMin j≠0:=by
          by_contra hall;push Not at hall;exact q30 (funext hall)
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
          (single_le_sum (fun k _=>sq_nonneg _) (mem_univ j))
      obtain ⟨Dmax,hDmax⟩:=h6.exists_bound_of_continuousOn h69.continuousOn
      have q31:0≤ Dmax:=by
        have h0:=hDmax yMin hyMin_m.1;exact le_trans (norm_nonneg _) h0
      have g55:volume (h12 \ h29)< ⊤ :=
        lt_of_le_of_lt (measure_mono (sdiff_subset.trans h21)) h6.measure_lt_top
      let C:ℝ:=(4*Dmax/h89^3)*(volume (h12 \ h29)).toReal
      have g56:∀ δ:ℝ,0< δ→ |∫ y in h12 \ h29,Fδ δ y|≤ C*δ^2:=fun δ hδ=>by
        have hpt:∀ y∈h12 \ h29,‖Fδ δ y‖≤ (4*Dmax/h89^3)*δ^2:=fun y ⟨hyB,hyU⟩=>by
          have hyK:y∈g96:=⟨h21 hyB,hyU⟩
          have hge:h89≤ ∑ j:Fin 4,K M y j^2:=isMinOn_iff.mp hyMin y hyK
          have q47:h89^3≤ ((∑ j:Fin 4,K M y j^2)+δ^2)^3 :=
            pow_le_pow_left₀ g19.le (by nlinarith) 3
          have g74:|(fderiv ℝ (K M) y).det|≤ Dmax:=by simpa [norm_eq_abs] using hDmax y hyK.1
          rw [norm_eq_abs,abs_mul,abs_div,abs_of_pos (by positivity:0< 4*δ^2),
            abs_of_pos (by positivity:0< ((∑ j:Fin 4,K M y j^2)+δ^2)^3)]
          calc 4*δ^2/((∑ j:Fin 4,K M y j^2)+δ^2)^3*|(fderiv ℝ (K M) y).det|
             ≤ (4*δ^2/h89^3)*Dmax :=
                mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) q47) g74 (abs_nonneg _) (by positivity)
            _=(4*Dmax/h89^3)*δ^2:=by ring
        have hle:=norm_setIntegral_le_of_norm_le_const g55 hpt
        rw [norm_eq_abs,Measure.real_def] at hle
        exact le_trans hle (le_of_eq (by simp only [C];ring))
      have q32:Tendsto (fun δ:ℝ=>C*δ^2) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
        have hc:ContinuousAt (fun δ:ℝ=>C*δ^2) 0:=by fun_prop
        have ht:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
        simpa using ht
      have g97:Tendsto (fun δ:ℝ=>-(C*δ^2)) (nhdsWithin 0 (Ioi 0)) (nhds 0):=by
        simpa using q32.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g97 q32 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ);exact (abs_le.mp (g56 δ hδ)).1
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ);exact (abs_le.mp (g56 δ hδ)).2
    · have g98:h12 \ h29=∅:=Set.subset_empty_iff.mp fun y ⟨hyB,hyU⟩=>hne ⟨y,h21 hyB,hyU⟩
      simp [g98]
  have h90:∀ δ:ℝ,0< δ →
      (∫ y in h12,Fδ δ y)=(∑ p∈h18,∫ y in Uof p,Fδ δ y)+∫ y in h12 \ h29,Fδ δ y:=fun δ hδ=>by
    have q33:Disjoint h29 (h12 \ h29):=disjoint_sdiff_self_right
    have g99:h29 ∪ (h12 \ h29)=h12:=Set.union_sdiff_cancel h60
    conv_lhs=>rw [← g99]
    rw [setIntegral_union q33 (h47.measurableSet.diff h86)
      ((hFδ_int δ hδ).mono_set h60) ((hFδ_int δ hδ).mono_set sdiff_subset)]
    congr 1
    exact integral_biUnion_finset h18 (fun p hp=>(h43 p hp).measurableSet)
      g12 (fun p hp=>(hFδ_int δ hδ).mono_set (h55 p hp))
  have g20:Tendsto (fun δ:ℝ=>∫ y in h12,Fδ δ y)
      (nhdsWithin 0 (Ioi 0)) (nhds ((∑ p∈h18,(σ p:ℝ))*(2*pi^2))):=by
    have g57:Tendsto (fun δ:ℝ=>(∑ p∈h18,∫ y in Uof p,Fδ δ y)+∫ y in h12 \ h29,Fδ δ y)
        (nhdsWithin 0 (Ioi 0)) (nhds ((∑ p∈h18,(σ p:ℝ)*(2*pi^2))+0)) :=
      (tendsto_finsetSum h18 fun p hp=>g72 p hp).add g18
    rw [← sum_mul,add_zero] at g57
    exact g57.congr' (by filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ);exact (h90 δ hδ).symm)
  have g21:Tendsto (fun δ:ℝ=>-(((1+3*(mDeg:ℝ))*(1+δ^2)⁻¹^2)*(2*pi^2)))
      (nhdsWithin 0 (Ioi 0)) (nhds (-((1+3*(mDeg:ℝ))*(2*pi^2)))):=by
    have hc:ContinuousAt (fun δ:ℝ=>-(((1+3*(mDeg:ℝ))*(1+δ^2)⁻¹^2)*(2*pi^2))) 0:=by
      fun_prop (disch:=norm_num)
    have ht:=hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa using ht
  have q39:-((1+3*(mDeg:ℝ))*(2*pi^2))=(∑ p∈h18,(σ p:ℝ))*(2*pi^2) :=
    tendsto_nhds_unique g21 (g20.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ:0< δ);exact (h58 δ hδ).symm))
  have h91:(∑ p∈h18,(σ p:ℝ))=-(1+3*(mDeg:ℝ)):=by
    have q54:(0:ℝ)< 2*pi^2:=by positivity
    nlinarith
  have h92:(∑ p∈h18,σ p)=-(1+3*mDeg):=by
    have q34:((∑ p∈h18,σ p:ℤ):ℝ)=((-(1+3*mDeg):ℤ):ℝ):=by
      push_cast;simpa using h91
    exact_mod_cast q34
  let h4:ℝ→ ℝ:=fun a=>if a+2*pi/3< 2*pi then a+2*pi/3 else a - 4*pi/3
  let T:R₄ → R₄ :=fun y=>![y 0,y 1,h4 (y 2),h4 (y 3)]
  have h22:∀ a:ℝ,0< a→ a< 2*pi→ a≠2*pi/3→ a≠4*pi/3 →
      0< h4 a∧h4 a< 2*pi∧h4 a≠a ∧
      h4 (h4 (h4 a))=a:=fun a ha0 ha2 h1 h2=>by
    have hpi:0< pi:=pi_pos
    by_cases hlt1:a< 2*pi/3
    · have hs1:h4 a=a+2*pi/3:=by simp [h4,show a+2*pi/3< 2*pi by linarith]
      have hs2:h4 (a+2*pi/3)=a+4*pi/3:=by
        simp only [h4,show a+2*pi/3+2*pi/3< 2*pi by linarith,↓reduceIte];ring
      have hs3:h4 (a+4*pi/3)=a:=by
        simp only [h4,show ¬ (a+4*pi/3+2*pi/3< 2*pi) by linarith,↓reduceIte];ring
      rw [hs1,hs2,hs3];exact ⟨by linarith,by linarith,by linarith,rfl⟩
    · by_cases hlt2:a< 4*pi/3
      · have q55:2*pi/3< a:=lt_of_le_of_ne (not_lt.mp hlt1) h1.symm
        have hs1:h4 a=a+2*pi/3:=by simp [h4,show a+2*pi/3< 2*pi by linarith]
        have hs2:h4 (a+2*pi/3)=a - 2*pi/3:=by
          simp only [h4,show ¬ (a+2*pi/3+2*pi/3< 2*pi) by linarith,↓reduceIte];ring
        have hs3:h4 (a - 2*pi/3)=a:=by
          simp only [h4,show a - 2*pi/3+2*pi/3< 2*pi by linarith,↓reduceIte];ring
        rw [hs1,hs2,hs3];exact ⟨by linarith,by linarith,by linarith,rfl⟩
      · have q56:4*pi/3< a:=lt_of_le_of_ne (not_lt.mp hlt2) h2.symm
        have hs1:h4 a=a - 4*pi/3:=by
          simp [h4,show ¬ (a+2*pi/3< 2*pi) by linarith]
        have hs2:h4 (a - 4*pi/3)=a - 2*pi/3:=by
          simp only [h4,show a - 4*pi/3+2*pi/3< 2*pi by linarith,↓reduceIte];ring
        have hs3:h4 (a - 2*pi/3)=a:=by
          simp only [h4,show a - 2*pi/3+2*pi/3< 2*pi by linarith,↓reduceIte];ring
        rw [hs1,hs2,hs3];exact ⟨by linarith,by linarith,by linarith,rfl⟩
  let Lω:R₄  →L[ℝ] R₄  :=
    e5.toContinuousLinearMap.comp
      (((ContinuousLinearMap.mul ℝ ℂ (ω3^2)).prodMap (ContinuousLinearMap.mul ℝ ℂ (ω3^2))).comp
        e5.symm.toContinuousLinearMap)
  have hLω_det:Lω.det=1:=by
    have q48:LinearMap.toMatrix' (Lω:R₄  →ₗ[ℝ] R₄ ) =
        Matrix.of fun r c:Fin 4=>Lω (single c 1) r:=by
      ext r c;simp [LinearMap.toMatrix'_apply]
    change LinearMap.det (Lω:R₄  →ₗ[ℝ] R₄ )=1
    rw [← LinearMap.det_toMatrix' _,q48]
    have hLω_ap:∀ v:R₄,Lω v=e5 (ω3^2*(e5.symm v).1,ω3^2*(e5.symm v).2):=fun v=>rfl
    have h3:sqrt 3^2=3:=sq_sqrt (by norm_num)
    have hω2_re:(ω3^2).re=-1/2:=by rw [ω3_sq_eq_star];simp [ω3]
    have hω2_im:(ω3^2).im=-(sqrt 3/2):=by rw [ω3_sq_eq_star];simp [ω3]
    simp only [g3,of_apply,hLω_ap,c2ToR4_apply,c2ToR4_symm_apply,
      cons_val_zero,cons_val_one,cons_val,
      single_apply,reduceEq,↓reduceIte,mul_re,mul_im,hω2_re,hω2_im]
    linear_combination ((sqrt 3^2+5)/16)*h3
  have q35:∀ y:R₄,K M (T y)=Lω (K M y):=fun y=>by
    have h61:∀ a:ℝ,h4 a=a+2*pi/3∨h4 a=a+2*pi/3 - 2*pi:=fun a=>by
      by_cases h:a+2*pi/3< 2*pi
      · left;simp [h4,h]
      · right;simp only [h4,h,↓reduceIte];ring
    have h42:∀ (v:R₄) (k:Fin 4),(k=2∨k=3)→ K M (v - single k (2*pi))=K M v:=fun v k hk=>by
      rcases hk with rfl | rfl
      · have h:=h31 (v - single 2 (2*pi));rw [sub_add_cancel] at h;exact h.symm
      · have h:=h32 (v - single 3 (2*pi));rw [sub_add_cancel] at h;exact h.symm
    have q36:K M (T y)=K M (y+single 2 (2*pi/3)+single 3 (2*pi/3)):=by
      rcases h61 (y 2) with h2 | h2 <;> rcases h61 (y 3) with h3 | h3
      · congr 1;ext j;fin_cases j <;> simp [T,h2,h3]
      · have heq:T y=(y+single 2 (2*pi/3)+single 3 (2*pi/3)) - single 3 (2*pi):=by
          ext j;fin_cases j <;> simp [T,h2,h3]
        rw [heq];exact h42 _ 3 (Or.inr rfl)
      · have heq:T y=(y+single 2 (2*pi/3)+single 3 (2*pi/3)) - single 2 (2*pi):=by
          ext j;fin_cases j <;> simp [T,h2,h3]
        rw [heq];exact h42 _ 2 (Or.inl rfl)
      · have heq:T y=((y+single 2 (2*pi/3)+single 3 (2*pi/3)) - single 2 (2*pi)) - single 3 (2*pi):=by
          ext j;fin_cases j <;> simp [T,h2,h3]
        rw [heq,h42 _ 3 (Or.inr rfl),h42 _ 2 (Or.inl rfl)]
    rw [q36,h35 y]
    simp [Lω,K]
  have q0:∀ p∈h18,T p∈h18:=fun p hp=>by
    have hpZ:=(h13 p).mp hp
    have ⟨hp_o,_,hα1,hα2,hβ1,hβ2⟩:=h23 p hpZ
    have h2:=h22 (p 2) (hp_o 2 trivial).1 (hp_o 2 trivial).2 hα1 hα2
    have h3:=h22 (p 3) (hp_o 3 trivial).1 (hp_o 3 trivial).2 hβ1 hβ2
    rw [h13]
    refine ⟨fun i _=>?_,?_⟩
    · fin_cases i
      · exact hpZ.1 0 trivial
      · exact hpZ.1 1 trivial
      · exact ⟨h2.1.le,h2.2.1.le⟩
      · exact ⟨h3.1.le,h3.2.1.le⟩
    · rw [q35 p,hpZ.2,map_zero]
  have g75:∀ p∈h18,T (T (T p))=p:=fun p hp=>by
    have ⟨hp_o,_,hα1,hα2,hβ1,hβ2⟩:=h23 p ((h13 p).mp hp)
    have h2:=(h22 (p 2) (hp_o 2 trivial).1 (hp_o 2 trivial).2 hα1 hα2).2.2.2
    have h3:=(h22 (p 3) (hp_o 3 trivial).1 (hp_o 3 trivial).2 hβ1 hβ2).2.2.2
    ext j;fin_cases j <;> simp [T,h2,h3]
  have q37:∀ p∈h18,T p≠p:=fun p hp heq=>by
    have ⟨hp_o,_,hα1,hα2,_,_⟩:=h23 p ((h13 p).mp hp)
    have h2:=(h22 (p 2) (hp_o 2 trivial).1 (hp_o 2 trivial).2 hα1 hα2).2.2.1
    exact h2 (congr_fun heq 2)
  have q38:∀ p∈h18,σ (T p)=σ p:=by
    intro p hp
    have ⟨hp_o,_,hα1,hα2,hβ1,hβ2⟩:=h23 p ((h13 p).mp hp)
    let c:R₄:=T p - p
    have q1:T =ᶠ[nhds p] fun y=>y+c:=by
      have h62:∀ (k:Fin 4),p k≠4*pi/3 →
          ∀ᶠ y:R₄ in nhds p,h4 (y k)=y k+(h4 (p k) - p k):=fun k hkne=>by
        by_cases hlt:p k+2*pi/3< 2*pi
        · have h76:IsOpen {y:R₄ | y k+2*pi/3< 2*pi} :=
            isOpen_lt ((continuous_apply k).add ctsConst) ctsConst
          filter_upwards [h76.mem_nhds hlt] with y hy
          simp only [h4,hy,hlt,↓reduceIte];ring
        · have hgt:2*pi< p k+2*pi/3 :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun heq=>hkne (by linarith))
          have h76:IsOpen {y:R₄ | 2*pi< y k+2*pi/3} :=
            isOpen_lt ctsConst ((continuous_apply k).add ctsConst)
          filter_upwards [h76.mem_nhds hgt] with y hy
          simp only [h4,hlt,show ¬ (y k+2*pi/3< 2*pi) by linarith,↓reduceIte];ring
      filter_upwards [h62 2 hα2,h62 3 hβ2] with y h2 h3
      ext j;fin_cases j
      · change y 0=y 0+(p 0 - p 0);ring
      · change y 1=y 1+(p 1 - p 1);ring
      · change h4 (y 2)=y 2+(h4 (p 2) - p 2);exact h2
      · change h4 (y 3)=y 3+(h4 (p 3) - p 3);exact h3
    have q2:fderiv ℝ (K M) (T p)=Lω.comp (fderiv ℝ (K M) p):=by
      have h1:(fun y=>K M (y+c)) =ᶠ[nhds p] fun y=>Lω (K M y):=by
        filter_upwards [q1] with y hy
        rw [← hy,q35 y]
      have hL:=h1.fderiv_eq (𝕜:=ℝ)
      rw [fderiv_comp_add_right] at hL
      have hTp:p+c=T p:=by simp [c]
      rw [hTp] at hL
      have hR:=(Lω.hasFDerivAt.comp p ((h14 M).differentiable (by simp) p).hasFDerivAt).fderiv
      exact hL.trans hR
    have g76:(fderiv ℝ (K M) (T p)).det=(fderiv ℝ (K M) p).det:=by
      rw [q2]
      change LinearMap.det ((Lω:R₄  →ₗ[ℝ] R₄ ).comp (fderiv ℝ (K M) p:R₄  →ₗ[ℝ] R₄ ))=_
      rw [LinearMap.det_comp,show LinearMap.det (Lω:R₄  →ₗ[ℝ] R₄ )=Lω.det from rfl,hLω_det,one_mul]
    simp only [σ,g76]
  have q49:(3:ℤ) ∣ ∑ p∈h18,σ p:=by
    exact v4 h18 T σ q0 g75 q37 q38
  rw [h92] at q49
  omega
end MO392504
open scoped ContDiff Matrix.Norms.Elementwise in
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_392504.main):=by
  rintro ⟨F,hF_sm,hF_src,_⟩
  let f:MO392504.p9→ OMA.S_mo_392504.OctonionFlag:=F∘MO392504.m8
  have hf:ContDiff ℝ ∞ f:=hF_sm.comp MO392504.cs
  have hf_flag:∀ C,MO392504.e6 C→ OMA.S_mo_392504.IsOctonionFlag (f C):=fun C hC =>
    (hF_src _ (MO392504.cu hC)).1
  have hf_diag:∀ C,MO392504.e6 C→ ∀ d:Fin 4→ ℂ,(∀ j,‖d j‖=1) →
      f (C*Matrix.diagonal d)=f C:=by
    intro C hC d hd
    have hmul:C*Matrix.diagonal d=fun r c=>C r c*d c:=by
      ext r c;simp [Matrix.mul_apply,Matrix.diagonal_apply]
    change F (MO392504.m8 (C*Matrix.diagonal d))=F (MO392504.m8 C)
    rw [hmul,MO392504.cr]
    exact (hF_src _ (MO392504.cu hC)).2.1 (fun k=>d k.castSucc*d 3)
      (fun k=>by rw [norm_mul,hd k.castSucc,hd 3,mul_one])
  have hf_perm:∀ C,MO392504.e6 C→ ∀ σ:Equiv.Perm (Fin 3),
      f (fun r c=>C r (MO392504.m0 σ c))=OMA.S_mo_392504.permuteTarget (f C) σ:=fun C hC σ=>by
    change F (MO392504.m8 (fun r c=>C r (MO392504.m0 σ c)))=OMA.S_mo_392504.permuteTarget (F (MO392504.m8 C)) σ
    rw [MO392504.cv]
    exact (hF_src _ (MO392504.cu hC)).2.2.1 σ
  obtain ⟨f0,hf0_sm,hf0_S3,hf0_rot3,hdeg0⟩:=MO392504.bq hf hf_flag hf_diag hf_perm
  exact MO392504.bd hf0_sm hf0_S3 hf0_rot3 hdeg0
