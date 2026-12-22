import OMAStatements.S_mo_157431
import Mathlib
open OMA.S_mo_157431 Complex Set Filter MeasureTheory Topology
noncomputable section
namespace OMA_Helpers
open Metric
abbrev P := ℂ × ℂ
lemma op : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
lemma dif {f : F} (h : hol f) {z : P} (hz : z ∈ U) : DifferentiableAt ℂ f z :=
  h.differentiableAt (op.mem_nhds hz)

-- Apply the Schwarz estimate to the difference between f and a small translate.
set_option maxHeartbeats 800000 in
lemma dc {f : F} (h : hol f) : ContinuousOn (fderiv ℂ f) U := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hx)
  have hc := (isCompact_closedBall x r).uniformContinuousOn_of_continuous
    (h.continuousOn.mono hs)
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp hc (ε * (r/2)/4) (by positivity)
  refine ⟨min δ (r/2), by positivity, ?_⟩
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  let g := fun w : P => f (w + (y-x)) - f w
  have hm (w) (hw : w ∈ ball x (r/2)) :
      w + (y-x) ∈ closedBall x r ∧ w ∈ closedBall x r := by
    rw [mem_ball] at hw
    have e : dist (w + (y-x)) w = dist y x := by simp [dist_eq_norm]
    have := dist_triangle (w+(y-x)) w x
    rw [mem_closedBall, mem_closedBall]
    constructor <;> linarith
  have dg (w) (hw : w ∈ ball x (r/2)) :
      HasFDerivAt g (fderiv ℂ f (w+(y-x)) - fderiv ℂ f w) w := by
    have d := (dif h (hs (hm w hw).1)).hasFDerivAt.comp w
      ((hasFDerivAt_id (𝕜 := ℂ) w).add_const (y-x))
    exact d.sub (dif h (hs (hm w hw).2)).hasFDerivAt
  have hr' : 0 < r/2 := by positivity
  have bd : MapsTo g (ball x (r/2)) (closedBall (g x) (ε * (r/2)/4 * 2)) := by
    have small (w) (hw : w ∈ ball x (r/2)) : ‖g w‖ < ε * (r/2)/4 := by
      unfold g
      rw [← dist_eq_norm]
      apply hu _ (hm w hw).1 _ (hm w hw).2
      simpa [dist_eq_norm] using hy₁
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [small w hw, small x (mem_ball_self hr')])
  have e := norm_fderiv_le_div_of_mapsTo_ball
    (fun w hw => (dg w hw).differentiableAt.differentiableWithinAt) bd hr'
  rw [(dg x (mem_ball_self hr')).fderiv, show x + (y-x) = y by abel] at e
  rw [dist_eq_norm]
  exact e.trans_lt ((div_lt_iff₀ hr').mpr (by nlinarith))

def K : ℂ := 2 * Real.pi * I
def E (t : ℝ) : ℂ := exp (K * t)
lemma Ec : Continuous E := by unfold E; fun_prop
def R (t : ℝ) : P →L[ℂ] P :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0 +
    E t • (0 : P →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
lemma Rc : Continuous R := continuous_const.add (Ec.smul continuous_const)
lemma r (z : P) (t : ℝ) : R t z = (z.1, E t * z.2) := by
  simp [R, Prod.mk_add_mk]
lemma ru {z : P} (hz : z ∈ U) (t : ℝ) : R t z ∈ U := by
  rw [r]
  exact mul_ne_zero (exp_ne_zero _) hz
-- Integrate over rotations of the second coordinate with a continuous weight.
def H (W : ℝ → ℂ) (f : F) : F := fun z => ∫ t in (0:ℝ)..1, W t * f (R t z)
def D (W : ℝ → ℂ) (f : F) (z : P) (t : ℝ) : P →L[ℂ] ℂ :=
  W t • (fderiv ℂ f (R t z)).comp (R t)
variable {W : ℝ → ℂ} {f : F} {z : P}
lemma ic (hw : Continuous W) (hf : hol f) (hz : z ∈ U) :
    Continuous (fun t => W t * f (R t z)) :=
  hw.mul (hf.continuousOn.comp_continuous (Rc.clm_apply continuous_const) (ru hz))
lemma dc' (hw : Continuous W) (hf : hol f) (hz : z ∈ U) :
    Continuous (D W f z) :=
  hw.smul (((dc hf).comp_continuous (Rc.clm_apply continuous_const) (ru hz)).clm_comp Rc)

set_option maxHeartbeats 800000 in
lemma HD (hw : Continuous W) (hf : hol f) (hz : z ∈ U) :
    HasFDerivAt (H W f) (∫ t in (0:ℝ)..1, D W f z t) z := by
  obtain ⟨ρ, hp, hs⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
  have hc : ContinuousOn (fun p : P × ℝ => D W f p.1 p.2)
      (closedBall z ρ ×ˢ uIcc (0:ℝ) 1) := by
    intro p h
    apply ContinuousAt.continuousWithinAt
    have d := (dc hf).continuousAt (op.mem_nhds (ru (hs h.1) p.2))
    have dr := (Rc.comp continuous_snd : Continuous (fun q : P × ℝ => R q.2))
    exact (hw.comp continuous_snd).continuousAt.smul
      ((d.comp (f := fun q : P × ℝ => R q.2 q.1)
        (dr.clm_apply continuous_fst).continuousAt).clm_comp dr.continuousAt)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z ρ).prod isCompact_uIcc).exists_bound_of_continuousOn hc
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => W t * f (R t x)) (F' := D W f) (bound := fun _ => C)
    (closedBall_mem_nhds z hp) ?_ ((ic hw hf hz).intervalIntegrable _ _)
    (dc' hw hf hz).aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · filter_upwards [op.mem_nhds hz] with x hx using (ic hw hf hx).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht x hx => hC (x,t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ x hx =>
      (((dif hf (ru (hs hx) t)).hasFDerivAt.comp x (R t).hasFDerivAt).const_smul (W t))

def X : P := (1,0)
def Y : P := (0,1)
lemma dx' (a : ℂ) (hf : hol f) (hz : z ∈ U) :
    dx a f z = fderiv ℂ f z X + a * f z := by
  have d : HasDerivAt (fun x : ℂ => (x,z.2)) X z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact congrArg (· + a * f z) (((dif hf hz).hasFDerivAt.comp_hasDerivAt z.1 d).deriv)
lemma dy' (b : ℂ) (hf : hol f) (hz : z ∈ U) :
    dy b f z = fderiv ℂ f z Y + b / z.2 * f z := by
  have d : HasDerivAt (fun y : ℂ => (z.1,y)) Y z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact congrArg (· + b / z.2 * f z) (((dif hf hz).hasFDerivAt.comp_hasDerivAt z.2 d).deriv)

-- Normalize the integrating factor so that the endpoint difference is f z.
def Wt (b : ℂ) (t : ℝ) := K / (exp (b*K)-1) * exp (b*K*t)
lemma wc (b : ℂ) : Continuous (Wt b) := by unfold Wt; fun_prop
def G (b : ℂ) (f : F) (z : P) (t : ℂ) :=
  (exp (b*K)-1)⁻¹ * exp (b*K*t) * f (z.1, exp (K*t)*z.2)

set_option maxHeartbeats 800000 in
lemma gd (b : ℂ) (hf : hol f) (hz : z ∈ U) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G b f z s)
      (Wt b t * ((R t z).2 * dy b f (R t z))) t := by
  apply HasDerivAt.comp_ofReal
  have ht := hasDerivAt_id' (t : ℂ)
  have e : HasDerivAt (fun u : ℂ => (z.1, exp (K*u)*z.2))
      ((K * (R t z).2) • Y) (t : ℂ) := by
    convert (hasDerivAt_const (t : ℂ) z.1).prodMk
      (((ht.const_mul K).cexp).mul_const z.2) using 1
    simp [r, Y, E]
    ring
  have hd := (dif hf (ru hz t)).hasFDerivAt
  rw [r] at hd
  have l := hd.comp_hasDerivAt (t : ℂ) e
  have m := (((ht.const_mul (b*K)).cexp).const_mul (exp (b*K)-1)⁻¹).mul l
  rw [dy' b hf (ru hz t)]
  have hn : (R t z).2 ≠ 0 := ru hz t
  convert m using 1 <;> try rfl
  rw [map_smul, smul_eq_mul]
  simp only [Function.comp_apply, Wt, ← show R t z = (z.1, exp (K*t)*z.2) from r z t, ← r z t]
  field_simp
  ring

variable {b : ℂ}
lemma ft (hb : ∀ n : ℤ, b ≠ (n : ℂ)) (hf : hol f) (hz : z ∈ U) :
    H (Wt b) (fun u => u.2 * dy b f u) z = f z := by
  have hn : exp (b*K) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    obtain ⟨n,hn⟩ := exp_eq_one_iff.mp he
    have hk : K ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    exact hb n (mul_right_cancel₀ hk hn)
  have hD (t : ℝ) := gd b hf hz t
  have hc : Continuous (fun t => Wt b t * ((R t z).2 * dy b f (R t z))) := by
    have d := (dc hf).comp_continuous (Rc.clm_apply continuous_const) (ru hz)
    have c := hf.continuousOn.comp_continuous (Rc.clm_apply continuous_const) (ru hz)
    have s := (Rc.clm_apply (continuous_const (y := z))).snd
    simp_rw [dy' b hf (ru hz _)]
    exact (wc b).mul (s.mul ((d.clm_apply continuous_const).add
      ((continuous_const.div s (fun t => ru hz t)).mul c)))
  unfold H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (hc.intervalIntegrable _ _)]
  have ek : exp K = 1 := Complex.exp_two_pi_mul_I
  simp [G,ek]
  field_simp

lemma hh (hw : Continuous W) (hf : hol f) : hol (H W f) :=
  fun _ hz => (HD hw hf hz).differentiableAt.differentiableWithinAt

lemma action (hw : Continuous W) (hf : hol f) (hz : z ∈ U) (v : P) (c : ℂ) :
    fderiv ℂ (H W f) z v + c * H W f z =
    ∫ t in (0:ℝ)..1, W t * (fderiv ℂ f (R t z) (R t v) + c * f (R t z)) := by
  rw [(HD hw hf hz).fderiv,
    ContinuousLinearMap.intervalIntegral_apply ((dc' hw hf hz).intervalIntegrable _ _)]
  unfold H
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  case hf => exact ((dc' hw hf hz).clm_apply continuous_const).intervalIntegrable _ _
  case hg => exact (continuous_const.mul (ic hw hf hz)).intervalIntegrable _ _
  apply intervalIntegral.integral_congr
  intro t _
  simp [D]
  ring

def yq (q : F) : F := fun u => u.2 * q u
lemma yh {q : F} (hq : hol q) : hol (yq q) := differentiableOn_snd.mul hq
def T (b : ℂ) (q : F) := H (Wt b) (yq q)

lemma ty (hb : ∀ n : ℤ, b ≠ (n : ℂ)) (hf : hol f) (hz : z ∈ U) :
    dy b (T b f) z = f z := by
  unfold T
  have h := yh hf
  apply mul_left_cancel₀ (show z.2 ≠ 0 from hz)
  rw [dy' b (hh (wc b) h) hz, action (wc b) h hz, ← intervalIntegral.integral_const_mul]
  change _ = yq f z
  refine Eq.trans ?_ (ft hb h hz)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [dy' b h (ru hz t), show R t Y = E t • Y by simp [r,Y], map_smul, smul_eq_mul]
  have h1 : (R t z).2 ≠ 0 := ru hz t
  have h2 : z.2 ≠ 0 := hz
  field_simp
  rw [r]
  ring

lemma tx (a : ℂ) (hb : ∀ n : ℤ, b ≠ (n : ℂ)) {p q : F}
    (hp : hol p) (hq : hol q) (hc : eqU (curl a b p q) 0) (hz : z ∈ U) :
    dx a (T b q) z = p z := by
  unfold T
  rw [dx' a (hh (wc b) (yh hq)) hz, action (wc b) (yh hq) hz]
  refine Eq.trans ?_ (ft hb hp hz)
  apply intervalIntegral.integral_congr
  intro t _
  have hu := ru hz t
  have he : dx a q (R t z) = dy b p (R t z) := sub_eq_zero.mp (hc hu)
  dsimp only
  rw [← he, dx' a hq hu, show R t X = X by simp [r,X]]
  have dd : HasFDerivAt (yq q) _ (R t z) :=
    (hasFDerivAt_snd (𝕜 := ℂ)).mul (dif hq hu).hasFDerivAt
  rw [dd.fderiv]
  simp [X,yq, mul_add, mul_left_comm, mul_comm]

-- Allow all weights so that a generator can contribute its own rotation factor.
def Good (g : F) : Prop := hol g ∧ ∀ W, Continuous W → alg (H W g)

lemma am {u v : F} (hu : alg u) (hv : alg v) : alg (u * v) :=
  Subalgebra.mul_mem _ hu hv

lemma ac (c : ℂ) : alg (fun _ => c) :=
  Subalgebra.algebraMap_mem _ c

lemma gen {u : F} (hu : alg u) (hd : hol u) {w : ℝ → ℂ} (hw : Continuous w)
    (he : ∀ t z, u (R t z) = u z * w t) {g : F} (hg : Good g) : Good (u*g) := by
  refine ⟨hd.mul hg.1, fun W hW => ?_⟩
  have e : H W (u*g) = u * H (fun t => W t * w t) g := by
    funext z
    simp only [H, Pi.mul_apply, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [he]
    ring
  rw [e]
  exact am hu (hg.2 _ (hW.mul hw))

lemma icAll (hw : Continuous W) (hf : hol f) (z : P) :
    Continuous (fun t => W t * f (R t z)) := by
  by_cases hz : z.2 = 0
  · simp only [r, hz, mul_zero]
    exact hw.mul continuous_const
  exact ic hw hf hz

lemma ag {u : F} (hu : alg u) : ∀ g, Good g → Good (u*g) := by
  unfold alg at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    intro g hg
    have ha : alg u := Algebra.subset_adjoin hu
    rcases hu with (rfl | rfl | h)
    · exact gen ha differentiableOn_fst (continuous_const (y := 1)) (by simp [r]) hg
    · exact gen ha differentiableOn_snd Ec (by simp [r, mul_comm]) hg
    · rw [Set.mem_singleton_iff] at h
      subst u
      exact gen ha (differentiableOn_snd.inv (fun z hz => hz))
        (Ec.inv₀ (fun _ => exp_ne_zero _)) (by simp [r,mul_comm]) hg
  | algebraMap c =>
    intro g hg
    exact gen (ac c) (differentiableOn_const c) (continuous_const (y := 1)) (by simp) hg
  | mul u v _ _ iu iv =>
    intro g hg
    rw [mul_assoc]
    exact iu _ (iv _ hg)
  | add u v _ _ iu iv =>
    intro g hg
    rw [add_mul]
    obtain ⟨du,au⟩ := iu _ hg
    obtain ⟨dv,av⟩ := iv _ hg
    refine ⟨du.add dv, fun W hW => ?_⟩
    have e : H W (u*g + v*g) = H W (u*g) + H W (v*g) := by
      funext z
      simp only [H, Pi.add_apply, mul_add]
      apply intervalIntegral.integral_add
      · exact (icAll hW du z).intervalIntegrable _ _
      · exact (icAll hW dv z).intervalIntegrable _ _
    rw [e]
    exact Subalgebra.add_mem _ (au W hW) (av W hW)

lemma algGood (hf : alg f) : Good f := by
  have ho : Good 1 := ⟨differentiableOn_const 1, fun W _ => ac (∫ t in (0:ℝ)..1, W t * 1)⟩
  simpa only [mul_one] using ag hf 1 ho

lemma ta (b : ℂ) (hf : alg f) : alg (T b f) := by
  have hs : alg Prod.snd := Algebra.subset_adjoin (by simp)
  exact (algGood (am hs hf)).2 _ (wc b)

lemma recover (hb : ∀ n : ℤ, b ≠ (n : ℂ)) {q : F} (hf : hol f)
    (he : eqU q (dy b f)) : eqU (T b q) f := by
  intro z hz
  refine Eq.trans ?_ (ft hb hf hz)
  apply intervalIntegral.integral_congr
  intro t _
  simp only [yq, he (ru hz t)]

lemma irr {a : ℂ} (ha : a ≠ 0) : ¬ regular a := by
  rintro ⟨m,g,hg,he⟩
  have ht : Tendsto (fun t : ℂ => (m - g t) * t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! ((continuousAt_const (y := (m : ℂ))).sub hg.continuousAt).mul
      (continuousAt_id (x := (0 : ℂ))) |>.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  have ee : (fun t : ℂ => (m - g t) * t) =ᶠ[𝓝[≠] 0] fun _ => a := by
    filter_upwards [he, self_mem_nhdsWithin] with t ht hn
    have h : t ≠ 0 := hn
    field_simp at ht
    linear_combination ht
  exact ha (tendsto_nhds_unique (ht.congr' ee) tendsto_const_nhds).symm

lemma dx_eq {g : F} (a : ℂ) (he : eqU f g) : eqU (dx a f) (dx a g) := by
  intro z hz
  have e : (fun x => f (x,z.2)) = (fun x => g (x,z.2)) :=
    funext fun x => he (show (x,z.2) ∈ U from hz)
  simp only [dx, e, he hz]

lemma zeroCurl (a b : ℂ) : curl a b 0 0 = 0 := by
  funext z
  simp [curl,dx,dy]

lemma top (a : ℂ) (hb : ∀ n : ℤ, b ≠ (n : ℂ)) (hf : hol f) :
    eqU f (curl a b (T b (-f)) 0) := by
  intro z hz
  have h : hol (-f) := hf.neg
  simp [curl, dx, ty hb h hz]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_157431.main := by
  intro a b ha hb
  have az : alg 0 := ac 0
  have hz : hol 0 := differentiableOn_const 0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, irr ha⟩
  · intro f hf _ he
    exact ⟨T b 0, ta b az, (recover hb hf he.symm).symm⟩
  · rintro p q _ hq ⟨f, hf, he, hd⟩
    exact ⟨T b q, ta b hq, he.trans (dx_eq a (recover hb hf hd).symm),
      fun z hu => (ty hb (algGood hq).1 hu).symm⟩
  · intro p q hp hq hc
    refine ⟨0, 0, T b q, az, az, hh (wc b) (yh hq), ?_, ?_, ?_⟩
    · rw [zeroCurl]
      exact Set.eqOn_refl _ _
    · rw [sub_zero]
      exact fun z hu => (tx a hb hp hq hc hu).symm
    · rw [sub_zero]
      exact fun z hu => (ty hb hq hu).symm
  · intro h hh _
    have hn : alg (-h) := Subalgebra.neg_mem _ hh
    exact ⟨T b (-h), 0, ta b hn, az, top a hb (algGood hh).1⟩
  · intro h hd
    refine ⟨0, T b (-h), 0, az, hh (wc b) (yh hd.neg), hz, ?_⟩
    rw [sub_zero]
    exact top a hb hd
