import OMAStatements.S_mo_265852
import Mathlib

open OMA.S_mo_265852
open scoped ContDiff

namespace OMA_Helpers

open MeasureTheory Filter

theorem smoothInt (n : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : Plane × ℝ → E) (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ n (fun p : Plane => ∫ t in (0:ℝ)..1, F (p,t)) := by
  induction n generalizing E
  all_goals
    let G := fun z : Plane × ℝ => fderiv ℝ (fun p => F (p,z.2)) z.1
    have hg : ContDiff ℝ ∞ G :=
      ContDiff.fderiv (f := fun z : Plane × ℝ => fun p => F (p,z.2))
        (by unfold Function.uncurry; fun_prop) contDiff_fst (by simp)
    have hd (p : Plane) : HasFDerivAt (fun q : Plane => ∫ t in (0:ℝ)..1, F (q,t))
        (∫ t in (0:ℝ)..1, G (p,t)) p := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod
        (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
          hg.continuous.continuousOn
      have hc (q : Plane) : Continuous (fun t => F (q,t)) := by fun_prop
      have gc : Continuous (fun t => G (p,t)) := by fun_prop
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun q t => F (q,t)) (F' := fun q t => G (q,t)) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds p zero_lt_one)
        (Eventually.of_forall fun q => (hc q).aestronglyMeasurable)
        ((hc p).intervalIntegrable _ _) gc.aestronglyMeasurable
        (Eventually.of_forall fun t ht q hq => hC (q,t) ⟨hq,Set.uIoc_subset_uIcc ht⟩)
        intervalIntegrable_const (Eventually.of_forall fun t _ q _ => ?_)
      have hf := h.differentiable (by simp)
      exact (show Differentiable ℝ (fun x : Plane => F (x,t)) by
        fun_prop).differentiableAt.hasFDerivAt
  · exact contDiff_zero.mpr (Differentiable.continuous (𝕜 := ℝ)
      fun p => (hd p).differentiableAt)
  case succ =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hd p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun p : Plane => ∫ t in (0:ℝ)..1, F (p,t)) =
      (fun p => ∫ t in (0:ℝ)..1, G (p,t)) from funext fun p => (hd p).fderiv]
    apply_assumption
    exact hg

abbrev S (f : Coeff) := ContDiff ℝ ∞ f

variable {f g : Coeff}

lemma diff (h : S f) : Differentiable ℝ f := h.differentiable (by simp)

lemma sx (h : S f) : S (dx f) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

lemma sy (h : S f) : S (dy f) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const

lemma xs (h : S f) (k : S g) : dx (f - g) = dx f - dx g := by
  ext1 p
  simp [dx, fderiv_sub (diff h p) (diff k p)]

lemma ys (h : S f) (k : S g) : dy (f - g) = dy f - dy g := by
  ext1 p
  simp [dy, fderiv_sub (diff h p) (diff k p)]

lemma commute (h : S f) : dx (dy f) = dy (dx f) := by
  funext p
  have hd := (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp h).2).1 p
  unfold dx dy
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using h.contDiffAt.isSymmSndFDerivAt (x := p)
    (by simp; exact WithTop.coe_le_coe.mpr le_top) (1,0) (0,1)

lemma sliceX (h : S f) (x y : ℝ) :
    HasDerivAt (fun t => f (t,y)) (dx f (x,y)) x :=
  (diff h (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))

lemma sliceY (h : S f) (x y : ℝ) :
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y :=
  (diff h (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

lemma ix (h : S f) : ∃ g, S g ∧ dx g = f := by
  let g : Coeff := fun p => ∫ t in (0:ℝ)..p.1, f (t,p.2)
  have hg : S g := by
    have e : g = fun p : Plane => p.1 • ∫ t in (0:ℝ)..1, f (p.1*t,p.2) := by
      funext p
      by_cases hp : p.1 = 0
      · simp [g,hp]
      rw [intervalIntegral.integral_comp_mul_left (fun t => f (t,p.2)) hp]
      rw [mul_zero,mul_one,smul_inv_smul₀ hp]
    rw [e]
    apply contDiff_fst.smul
    exact contDiff_infty.mpr fun n => smoothInt n (fun z => f (z.1.1*z.2,z.1.2))
      (h.comp (f := fun z : Plane × ℝ => (z.1.1*z.2,z.1.2)) (by fun_prop))
  refine ⟨g,hg,?_⟩
  funext ⟨x,y⟩
  have hc : Continuous (fun t => f (t,y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  exact (sliceX hg x y).unique (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)

lemma iy (h : S f) : ∃ g, S g ∧ dy g = f := by
  obtain ⟨g,hg,e⟩ := ix (show S (f ∘ Prod.swap) from
    h.comp (contDiff_snd.prodMk contDiff_fst))
  have hk : S (g ∘ Prod.swap) := hg.comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨_,hk,?_⟩
  funext ⟨x,y⟩
  exact (sliceY hk x y).unique (show HasDerivAt (fun t => g (t,x)) (f (x,y)) y by
    simpa [e] using sliceX hg y x)

lemma flatX (h : S f) (e : dx f = 0) (x y : ℝ) : f (x,y) = f (0,y) := by
  exact is_const_of_deriv_eq_zero (f := fun t => f (t,y))
    (fun t => (sliceX h t y).differentiableAt)
    (fun t => by rw [(sliceX h t y).deriv,e]; rfl) x 0

lemma pot (h : S f) (k : S g) (e : dy f = dx g) :
    ∃ a, S a ∧ dx a = f ∧ dy a = g := by
  obtain ⟨a,ha,ea⟩ := ix h
  have hr : S (dy a - g) := (sy ha).sub k
  have er : dx (dy a - g) = 0 := by
    rw [xs (sy ha) k, commute ha,ea,e,sub_self]
  obtain ⟨b,hb,eb⟩ := iy hr
  let c : Coeff := fun p => b (0,p.2)
  have hc : S c := hb.comp (contDiff_const.prodMk contDiff_snd)
  have ex : dx c = 0 := by
    funext ⟨x,y⟩
    exact (sliceX hc x y).unique (hasDerivAt_const x (b (0,y)))
  have ey : dy c = dy a - g := by
    funext ⟨x,y⟩
    rw [flatX hr er x y, ← eb]
    exact (sliceY hc x y).unique (sliceY hb 0 y)
  exact ⟨a-c,ha.sub hc,by rw [xs ha hc,ex,sub_zero,ea],
    by rw [ys ha hc,ey,sub_sub_cancel]⟩

lemma flat (h : S f) (ex : dx f = 0) (ey : dy f = 0) :
    f = fun _ => f (0,0) := by
  funext ⟨x,y⟩
  rw [flatX h ex]
  exact is_const_of_deriv_eq_zero (f := fun t => f (0,t))
    (fun t => (sliceY h 0 t).differentiableAt)
    (fun t => by rw [(sliceY h 0 t).deriv,ey]; rfl) y 0

noncomputable def P (a b c d : ℂ) : Coeff :=
  fun p => a + b * p.1 + c * p.2 + d * ((p.1 : ℂ)^2 + (p.2 : ℂ)^2)

lemma sp (a b c d : ℂ) : S (P a b c d) := by
  have hx : ContDiff ℝ ∞ (fun p : Plane => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : Plane => (p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  unfold S P
  fun_prop

lemma px (a b c d : ℂ) : dx (P a b c d) = P b (2*d) 0 0 := by
  funext ⟨x,y⟩
  apply (sliceX (sp a b c d) x y).unique
  have t := (hasDerivAt_id' x).ofReal_comp
  convert (((t.const_mul b).const_add a).add_const (c*y)).add
    (((t.pow 2).add_const ((y:ℂ)^2)).const_mul d) using 1
  · rfl
  simp [P]
  ring

lemma py (a b c d : ℂ) : dy (P a b c d) = P c 0 (2*d) 0 := by
  funext ⟨x,y⟩
  apply (sliceY (sp a b c d) x y).unique
  have t := (hasDerivAt_id' y).ofReal_comp
  convert ((t.const_mul c).const_add (a+b*x)).add
    (((t.pow 2).const_add ((x:ℂ)^2)).const_mul d) using 1
  · rfl
  simp [P]
  ring

lemma uniq (h : S f) (k : S g) (ex : dx f = dx g) (ey : dy f = dy g)
    (e : f (0,0) = g (0,0)) : f = g := by
  have he := flat (f := f - g) (h.sub k)
    (by rw [xs h k,ex,sub_self]) (by rw [ys h k,ey,sub_self])
  apply sub_eq_zero.mp
  rw [he]
  funext p
  simp [e]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_265852.main := by
  have x0 : dx 0 = 0 := by funext p; simp [dx]
  have y0 : dy 0 = 0 := by funext p; simp [dy]
  refine ⟨?_,?_,?_⟩
  · intro u v hu hv
    constructor
    · intro he
      have eq := sub_eq_zero.mp he
      change dx (dx v) - dy (dy v) = dx (dy u) at eq
      obtain ⟨t,ht,tx,ty⟩ := pot (sy hv) (show S (dx v - dy u) from (sx hv).sub (sy hu))
        (by rw [xs (sx hv) (sy hu), ← eq, sub_sub_cancel])
      have add : dy (t + u) = dy t + dy u := by
        funext p
        simp [dy,fderiv_add (diff ht p) (diff hu p)]
      obtain ⟨a,ha,ax,ay⟩ := pot (show S (t+u) from ht.add hu) hv
        (by rw [add,ty,sub_add_cancel])
      obtain ⟨b,hb,bx,by'⟩ := pot hv ht tx.symm
      obtain ⟨f,hf,fx,fy⟩ := pot ha hb (ay.trans bx.symm)
      exact ⟨f,hf,by rw [A,fx,fy,ax,by',add_sub_cancel_left],by rw [B,fy,bx]⟩
    · rintro ⟨f,hf,rfl,rfl⟩
      unfold degreeTwo A B
      rw [ys (sx (sx hf)) (sy (sy hf)), xs (sy (sx (sx hf))) (sy (sy (sy hf))),
        ← commute (sx hf), ← commute hf, commute (sy (sy hf)), commute (sy hf),
        commute hf, sub_self]
  · intro w hw
    obtain ⟨a,ha,ea⟩ := ix (show S (0 - w) from contDiff_const.sub hw)
    obtain ⟨u,hu,eu⟩ := iy ha
    refine ⟨u,0,hu,contDiff_const,?_⟩
    rw [degreeTwo,B,eu,ea]
    simp [A,x0,y0]
  · intro f hf
    constructor
    · rintro ⟨ha,hb⟩
      have eq : dx (dx f) = dy (dy f) := sub_eq_zero.mp ha
      change dx (dy f) = 0 at hb
      have hc := flat (sx (sx hf))
        (by rw [eq,commute (sy hf),hb,y0])
        (by rw [← commute (sx hf), ← commute hf,hb,x0])
      let d := dx (dx f) (0,0) / 2
      refine ⟨f (0,0),dx f (0,0),dy f (0,0),d,?_⟩
      suffices f = P (f (0,0)) (dx f (0,0)) (dy f (0,0)) d from
        fun x y => congrFun this (x,y)
      apply uniq hf (sp _ _ _ _)
      · rw [px]
        apply uniq (sx hf) (sp _ _ _ _)
        · rw [px,hc]
          funext p
          simp [P,d]
          ring
        · rw [py,← commute hf,hb]
          funext p
          simp [P]
        · simp [P]
      · rw [py]
        apply uniq (sy hf) (sp _ _ _ _)
        · rw [px,hb]
          funext p
          simp [P]
        · rw [py,← eq,hc]
          funext p
          simp [P,d]
          ring
        · simp [P]
      · simp [P]
    · rintro ⟨a,b,c,d,e⟩
      have ep : f = P a b c d := funext fun p => e p.1 p.2
      rw [ep,A,B,px,py,px,py,px]
      simp
      funext p
      simp [P]
