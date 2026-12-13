import OMAStatements.S_mo_138016

namespace OMA.P_mo_138016
open OMA.S_mo_138016 Set Filter Topology Polynomial
open scoped ContDiff
private abbrev E := Space 3
private noncomputable def rho (x : E) := (1-x 0^2-x 1^2-x 2^2)/2
private def axis (i : Fin 3) : E := Pi.single i 1
private def tangent (x : E) : E := ![-x 1,x 0,0]
private def term (m : ℕ) (v : E → E) (c : ℝ) : Term 3 1 := ⟨m,0,v,fun _ => c⟩
private def idTerm := term 0 (fun _ => 0) 1
private def second (i : Fin 3) := term 2 (fun _ => axis i) (-1)
private def A (_ : Fin 1) : Row 3 1 := [idTerm,second 0,second 1,second 2]
private def B (_ : Fin 1) : Row 3 1 := [idTerm,term 1 tangent 1]

private lemma rho_smooth : ContDiff ℝ ∞ rho := by unfold rho; fun_prop

private lemma compactDomain : IsCompact {x : E | 0 ≤ rho x} := by
  refine (isCompact_Icc (a := (-1 : E)) (b := 1)).of_isClosed_subset
    (isClosed_le continuous_const rho_smooth.continuous) ?_
  intro x hx
  change 0 ≤ (1-x 0^2-x 1^2-x 2^2)/2 at hx
  have h0 := sq_nonneg (x 0)
  have h1 := sq_nonneg (x 1)
  have h2 := sq_nonneg (x 2)
  have b (i : Fin 3) : x i ^ 2 ≤ 1 := by
    fin_cases i <;> first | change x 0^2 ≤ 1 | change x 1^2 ≤ 1 | change x 2^2 ≤ 1
    all_goals linarith
  exact ⟨fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (b i))).1,
    fun i => (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (b i))).2⟩

private lemma normal {x : E} (hx : rho x = 0) : inward rho x (-x) := by
  constructor
  · intro e
    have : x = 0 := neg_eq_zero.mp e
    subst x
    norm_num [rho] at hx
  · intro v
    have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
    have H := (((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hc 0).pow 2)).sub
      ((hc 1).pow 2)).sub ((hc 2).pow 2)).div_const 2).deriv
    convert H using 1 <;> simp [rho,pairing,Fin.sum_univ_three] <;> ring

private lemma tangentSmooth : ContDiff ℝ ∞ tangent := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [tangent] <;> fun_prop

private lemma regA (i : Fin 1) : regularRow (A i) 2 := by
  intro t ht
  simp [A] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,contDiff_const,contDiff_const⟩

private lemma regB (i : Fin 1) : regularRow (B i) 1 := by
  intro t ht
  simp [B] at ht
  rcases ht with rfl | rfl
  · exact ⟨by decide,contDiff_const,contDiff_const⟩
  · exact ⟨by decide,tangentSmooth,contDiff_const⟩

private lemma pair_axis (v : E) (i : Fin 3) : pairing v (axis i) = v i := by
  simp [pairing,axis,Pi.single_apply]

private lemma elliptic (x : E) (ξ : E) (hn : ξ ≠ 0) (c : Fin 1 → ℂ)
    (h : ∀ i, symbol (A i) 2 x ξ c = 0) : c = 0 := by
  have hs : 0 < ξ 0^2+ξ 1^2+ξ 2^2 := by
    by_contra! he
    apply hn
    funext i
    apply sq_eq_zero_iff.mp
    fin_cases i <;> first | change ξ 0^2 = 0 | change ξ 1^2 = 0 | change ξ 2^2 = 0
    all_goals linarith [sq_nonneg (ξ 0),sq_nonneg (ξ 1),sq_nonneg (ξ 2)]
  have hz : ((ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2+(ξ 2 : ℂ)^2)*c 0 = 0 := by
    have H := h 0
    simp [symbol,A,second,term,idTerm,pair_axis] at H
    linear_combination -H
  have hne : (ξ 0 : ℂ)^2+(ξ 1 : ℂ)^2+(ξ 2 : ℂ)^2 ≠ 0 := by exact_mod_cast hs.ne'
  have hc := (mul_eq_zero.mp hz).resolve_left hne
  funext i
  fin_cases i
  exact hc

private lemma failure : badBoundary rho A 2 B (fun _ => 1) := by
  let x : E := ![1,0,0]
  let ξ : E := ![0,0,1]
  have hx : rho x = 0 := by norm_num [rho,x,Matrix.cons_val_two]
  refine ⟨x,-x,ξ,hx,normal hx,?_,?_,1,fun _ => -1,fun _ _ => 1,
    Function.injective_of_subsingleton _,fun _ => by norm_num,⟨0,0,one_ne_zero⟩,?_,?_⟩
  · intro e
    have := congrFun e 2
    norm_num [ξ,Matrix.cons_val_two] at this
  · norm_num [pairing,Fin.sum_univ_three,x,ξ,Matrix.cons_val_two]
  · intro j i
    have hh : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul,Complex.I_mul_I]
      simp
    norm_num [normalRow,A,idTerm,second,term,pair_axis,x,ξ,Function.iterate_succ_apply',
      Complex.I_mul_I,Complex.I_sq,Matrix.cons_val_two,hh]
  · intro i
    norm_num [normalRow,B,idTerm,term,tangent,pairing,Fin.sum_univ_three,x,ξ,Matrix.cons_val_two]

private lemma second_at_max {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  rw [show 2 = 1 + 1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have e : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm,hmin] with y hy hz using le_antisymm hy hz
  have hh := e.deriv.deriv_eq
  simp at hh
  linarith

private noncomputable def turn (x : E) (t : ℝ) : E :=
  ![Real.cos t * x 0 - Real.sin t * x 1,Real.sin t * x 0 + Real.cos t * x 1,x 2]

private lemma turn_zero (x : E) : turn x 0 = x := by
  funext i
  fin_cases i <;> simp [turn]

private lemma turn_rho (x : E) (t : ℝ) : rho (turn x t) = rho x := by
  simp only [rho,turn,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  change (1 - _^2 - _^2 - (x 2)^2)/2 = _
  linear_combination -(x 0^2+x 1^2)/2 * (Real.sin_sq_add_cos_sq t)

private lemma turn_deriv (x : E) : HasDerivAt (turn x) (tangent x) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [turn,tangent,Pi.sub_def,Pi.add_def] using
      (((Real.hasDerivAt_cos 0).mul_const (x 0)).sub ((Real.hasDerivAt_sin 0).mul_const (x 1)))
  · simpa [turn,tangent,Pi.sub_def,Pi.add_def] using
      (((Real.hasDerivAt_sin 0).mul_const (x 0)).add ((Real.hasDerivAt_cos 0).mul_const (x 1)))
  · exact hasDerivAt_const _ _

private lemma line_deriv (x v : E) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

private lemma nonpos (u : Fin 1 → E → ℝ) (hs : solves rho A B u) :
    ∀ z, 0 ≤ rho z → u 0 z ≤ 0 := by
  intro z hz
  obtain ⟨x,hx,hm⟩ := compactDomain.exists_isMaxOn ⟨z,hz⟩ (hs.1 0).continuous.continuousOn
  apply (isMaxOn_iff.mp hm z hz).trans
  change 0 ≤ rho x at hx
  rcases lt_or_eq_of_le hx with hi | hb
  · have H := hs.2.1 x hi 0
    have negSecond (i : Fin 3) : iteratedDeriv 2 (fun t : ℝ => u 0 (x+t • axis i)) 0 ≤ 0 := by
      apply second_at_max
      · have he : IsLocalMax (u 0) x := hm.isLocalMax
          (Filter.mem_of_superset ((isOpen_lt continuous_const rho_smooth.continuous).mem_nhds hi)
            (fun y (hy : 0 < rho y) => show 0 ≤ rho y from hy.le))
        have he' : IsLocalMax (u 0) (x + (0 : ℝ) • axis i) := by simpa using he
        exact he'.comp_continuous (g := fun t : ℝ => x+t • axis i) (line_deriv x (axis i)).continuousAt
      · exact (hs.1 0).continuous.continuousAt.comp (line_deriv x (axis i)).continuousAt
    simp [rowValue,A,second,term,idTerm] at H
    linarith [negSecond 0,negSecond 1,negSecond 2]
  · have H := hs.2.2 x hb.symm 0
    have hmax : IsLocalMax (fun t => u 0 (turn x t)) 0 := by
      apply Filter.Eventually.of_forall
      intro t
      change u 0 (turn x t) ≤ u 0 (turn x 0)
      rw [turn_zero]
      exact isMaxOn_iff.mp hm _ (by change 0 ≤ rho (turn x t); rwa [turn_rho])
    have hf := ((hs.1 0).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
    have hf1 : HasFDerivAt (u 0) (fderiv ℝ (u 0) x) (turn x 0) := by rwa [turn_zero]
    have hf2 : HasFDerivAt (u 0) (fderiv ℝ (u 0) x) (x + (0 : ℝ) • tangent x) := by simpa using hf
    have ed : deriv (fun t : ℝ => u 0 (x+t • tangent x)) 0 = 0 :=
      (hf2.comp_hasDerivAt 0 (line_deriv x _)).deriv.trans
        ((hf1.comp_hasDerivAt 0 (turn_deriv x)).deriv.symm.trans hmax.deriv_eq_zero)
    simpa [rowValue,B,idTerm,term,iteratedDeriv_one,ed] using H.le

private lemma negative {u : Fin 1 → E → ℝ} (hu : solves rho A B u) :
    solves rho A B (fun i x => -u i x) := by
  refine ⟨fun i => (hu.1 i).neg,fun x hx i => ?_,fun x hx i => ?_⟩
  · have H := hu.2.1 x hx i
    simp [rowValue,A,idTerm,second,term,iteratedDeriv_fun_neg] at H ⊢
    linarith
  · have H := hu.2.2 x hx i
    simp [rowValue,B,idTerm,term,iteratedDeriv_fun_neg] at H ⊢
    linarith

end OMA.P_mo_138016

open OMA.P_mo_138016 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138016.main) := by
  intro h
  obtain ⟨u,hs,hl⟩ := h 3 1 1 2 rho A B (fun _ => 1) (by decide) (by decide)
    (by decide) (by decide) rho_smooth compactDomain ⟨0,by norm_num [rho]⟩
    (fun x hx => ⟨-x,normal hx⟩) regA regB (fun x _ => elliptic x) failure 1
  apply hl.ne_zero (0 : Fin 1)
  funext x i
  fin_cases i
  exact le_antisymm (nonpos _ (hs 0) x x.property)
    (by have hn := nonpos _ (negative (hs 0)) x x.property; exact neg_nonpos.mp hn)
