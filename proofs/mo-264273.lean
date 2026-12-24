import OMAStatements.S_mo_264273
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open OMA.S_mo_264273
open Set WeierstrassCurve
open WeierstrassCurve.Affine hiding polynomial

noncomputable section


private theorem constants : 0 < lo ∧ lo < hi ∧ hi < outer ∧
    lo * outer = 2 ∧ lo + outer = 7/2 ∧ leftRoot * lo = -12 ∧
    leftRoot < -8 ∧ -7 < -21-leftRoot := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hp := Real.sqrt_nonneg (17:ℝ)
  have h₁ : 4 < Real.sqrt 17 := by nlinarith
  have h₂ : Real.sqrt 17 < 5 := by nlinarith
  unfold lo hi outer leftRoot
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

private theorem bars : barA^2 = outer/4 ∧
    2*(barC^2+barD^2) = hi+lo ∧
    (barC^2-barD^2)^2 = hi*lo := by
  obtain ⟨hl, hli, hio, _⟩ := constants
  have ho : 0 < outer := by linarith
  have hh : 0 < hi := by linarith
  have ha := Real.sq_sqrt ho.le
  have hc := Real.sq_sqrt hh.le
  have hd := Real.sq_sqrt hl.le
  unfold barA barC barD
  constructor
  · nlinarith
  constructor
  · nlinarith
  · calc
      _ = (Real.sqrt hi)^2 * (Real.sqrt lo)^2 := by ring
      _ = _ := by rw [hc, hd]

private theorem factor (x : ℝ) :
    polynomial x = (x-leftRoot)*(x+8)*(x+21+leftRoot) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  unfold polynomial leftRoot
  linear_combination (9/4:ℝ)*(x+8)*h

private theorem component :
    connectedComponentIn realCurve (leftRoot,0) =
      {w : ℝ × ℝ | w ∈ realCurve ∧ w.1 ∈ Icc leftRoot (-8)} := by
  obtain ⟨_, _, _, _, _, _, hL, hM⟩ := constants
  have hz : polynomial leftRoot = 0 := by rw [factor]; ring
  have hb : (leftRoot, (0:ℝ)) ∈ realCurve := by simp [realCurve, hz]
  let f : ℝ → ℝ × ℝ := fun x => (x, Real.sqrt (polynomial x))
  let g : ℝ → ℝ × ℝ := fun x => (x, -Real.sqrt (polynomial x))
  have hf : Continuous f := by unfold f polynomial; fun_prop
  have hg : Continuous g := by unfold g polynomial; fun_prop
  have hpos (x : ℝ) (hx : x ∈ Icc leftRoot (-8)) : 0 ≤ polynomial x := by
    rw [factor]
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (by linarith [hx.2])) (by linarith [hx.2])
  have hset : {w : ℝ × ℝ | w ∈ realCurve ∧ w.1 ∈ Icc leftRoot (-8)} =
      f '' Icc leftRoot (-8) ∪ g '' Icc leftRoot (-8) := by
    ext ⟨x,y⟩
    change (y^2 = polynomial x ∧ x ∈ Icc leftRoot (-8)) ↔ _
    constructor
    · rintro ⟨hy,hx⟩
      have hs := Real.sq_sqrt (hpos x hx)
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp (hy.trans hs.symm) with h|h
      · exact Or.inl ⟨x,hx,by simp [f,h]⟩
      · exact Or.inr ⟨x,hx,by simp [g,h]⟩
    · rintro (⟨u,hu,h⟩|⟨u,hu,h⟩)
      · have he := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        change u = x at he
        change Real.sqrt (polynomial u) = y at hv
        rw [← he,← hv]
        exact ⟨Real.sq_sqrt (hpos _ hu),hu⟩
      · have he := congrArg Prod.fst h
        have hv := congrArg Prod.snd h
        change u = x at he
        change -Real.sqrt (polynomial u) = y at hv
        rw [← he,← hv]
        exact ⟨by rw [neg_sq,Real.sq_sqrt (hpos _ hu)],hu⟩
  have hbasef : (leftRoot, (0:ℝ)) ∈ f '' Icc leftRoot (-8) := ⟨leftRoot,⟨le_rfl,hL.le⟩,by simp [f,hz]⟩
  have hbaseg : (leftRoot, (0:ℝ)) ∈ g '' Icc leftRoot (-8) := ⟨leftRoot,⟨le_rfl,hL.le⟩,by simp [g,hz]⟩
  apply Subset.antisymm
  · intro w hw
    have hc := connectedComponentIn_subset realCurve (leftRoot,0) hw
    have hb' := mem_connectedComponentIn hb
    have hp : OrdConnected (Prod.fst '' connectedComponentIn realCurve (leftRoot,0)) :=
      (isPreconnected_connectedComponentIn.image Prod.fst continuous_fst.continuousOn).ordConnected
    have hlt : w.1 < -7 := by
      by_contra! h
      obtain ⟨v,hv,hvx⟩ := hp.out ⟨_,hb',rfl⟩ ⟨_,hw,rfl⟩ (show (-7:ℝ) ∈ Icc leftRoot w.1 from ⟨by linarith,h⟩)
      have hv' := connectedComponentIn_subset realCurve _ hv
      change v.2^2 = polynomial v.1 at hv'
      rw [hvx] at hv'
      norm_num [polynomial] at hv'
      nlinarith
    change w.2^2 = polynomial w.1 at hc
    rw [factor] at hc
    have hneg : w.1+21+leftRoot < 0 := by linarith
    have hmul : (w.1-leftRoot)*(w.1+8) ≤ 0 := by
      by_contra! h
      have := mul_neg_of_pos_of_neg h hneg
      nlinarith [sq_nonneg w.2]
    exact ⟨connectedComponentIn_subset _ _ hw,⟨by
      by_contra! h
      have := mul_pos_of_neg_of_neg (show w.1-leftRoot < 0 by linarith) (show w.1+8 < 0 by linarith)
      linarith,by
      by_contra! h
      have := mul_pos (show 0 < w.1-leftRoot by linarith) (show 0 < w.1+8 by linarith)
      linarith⟩⟩
  · have hc := IsPreconnected.union _ hbasef hbaseg
      (isPreconnected_Icc.image f hf.continuousOn) (isPreconnected_Icc.image g hg.continuousOn)
    rw [← hset] at hc
    exact hc.subset_connectedComponentIn ⟨hb,le_rfl,hL.le⟩ (fun _ h => h.1)

private theorem productFormula (t : ℝ) (ht : t ≠ 0) :
    polynomial (-12/t) = 576*(outer-t)*(hi-t)*(t-lo)/t^3 := by
  obtain ⟨_,_,_,hp,hs,_⟩ := constants
  unfold polynomial hi
  field_simp
  linear_combination (1152*t^2-1728*t)*hs + (1728-1152*t)*hp

private theorem placementFormula (s : Placement) :
    s.ex = s.d/2 ∧ 4*s.ey^2 = outer-s.d^2 ∧
    2*s.d*s.fx = s.d^2+barC^2-barD^2 ∧
    4*s.d^2*s.fy^2 = (hi-s.d^2)*(s.d^2-lo) := by
  obtain ⟨ha,hc,hd⟩ := bars
  have a := s.ae; have b := s.be; have c := s.af; have e := s.bf
  unfold distSq at a b c e
  have hx : s.ex = s.d/2 := by
    have hh : s.d*(2*s.ex-s.d)=0 := by linear_combination a-b
    rcases mul_eq_zero.mp hh with h|h
    · exact (s.diagPos.ne' h).elim
    · linarith
  have hfx : 2*s.d*s.fx = s.d^2+barC^2-barD^2 := by linear_combination c-e
  refine ⟨hx,by rw [hx] at a; nlinarith, hfx,?_⟩
  have hh := congrArg (fun x : ℝ => x^2) hfx
  linear_combination 4*s.d^2*c - hh + s.d^2*hc - hd

private def chart (s : Placement) : ℝ × ℝ :=
  (-12/s.d^2,24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2)

private theorem chart_mem (s : Placement) : chart s ∈ connectedComponentIn realCurve (leftRoot,0) := by
  obtain ⟨hl,hlh,hho,_,_,hL,_,_⟩ := constants
  obtain ⟨_,he,_,hf⟩ := placementFormula s
  have ht : 0 < s.d^2 := pow_pos s.diagPos _
  have h₁ : lo ≤ s.d^2 := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (show 0 < hi-s.d^2 by linarith) (show s.d^2-lo < 0 by linarith)
    have := mul_nonneg ht.le (sq_nonneg s.fy)
    nlinarith
  have h₂ : s.d^2 ≤ hi := by
    by_contra! h
    have := mul_neg_of_neg_of_pos (show hi-s.d^2 < 0 by linarith) (show 0 < s.d^2-lo by linarith)
    have := mul_nonneg ht.le (sq_nonneg s.fy)
    nlinarith
  rw [component]
  refine ⟨?_, (le_div_iff₀ ht).2 ?_, (div_le_iff₀ ht).2 ?_⟩
  · change (24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2)^2 = polynomial (-12/s.d^2)
    rw [productFormula _ ht.ne']
    calc
      _ = 576*(4*s.ey^2)*(4*s.d^2*s.fy^2)/(s.d^2)^3 := by field_simp [s.diagPos.ne']; ring
      _ = _ := by rw [he,hf]; ring
  · have := mul_le_mul_of_nonpos_left h₁ (show leftRoot ≤ 0 by nlinarith)
    linarith
  · unfold hi at h₂
    linarith

set_option maxHeartbeats 1000000 in
private theorem chart_bij : Function.Bijective (fun s : Placement => (⟨chart s,chart_mem s⟩ : connectedComponentIn realCurve (leftRoot,0))) := by
  constructor
  · intro s t h
    have hh := congrArg Subtype.val h
    have hx := congrArg Prod.fst hh
    have hy := congrArg Prod.snd hh
    change -12/s.d^2 = -12/t.d^2 at hx
    change (chart s).2 = (chart t).2 at hy
    have hsq := (div_eq_div_iff (pow_ne_zero 2 s.diagPos.ne') (pow_ne_zero 2 t.diagPos.ne')).mp hx
    have hsq' : s.d^2 = t.d^2 := by linarith
    have hd : s.d = t.d := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h|h
      · exact h
      · linarith [s.diagPos,t.diagPos]
    obtain ⟨hse,hsy,hsf,_⟩ := placementFormula s
    obtain ⟨hte,hty,htf,_⟩ := placementFormula t
    have he : s.ey = t.ey := by
      rw [hd] at hsy
      have hsq : s.ey^2 = t.ey^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
      · exact h
      · linarith [s.elbowPos,t.elbowPos]
    have hex : s.ex = t.ex := by linarith
    have hfx : s.fx = t.fx := by
      rw [hd] at hsf
      have h₁ : t.d*(s.fx-t.fx)=0 := by linear_combination (hsf-htf)/2
      rcases mul_eq_zero.mp h₁ with h₁|h₁
      · exact (t.diagPos.ne' h₁).elim
      · linarith
    have hfy : s.fy = t.fy := by
      simp only [chart,hd,he] at hy
      have hy' := (div_left_inj' (pow_ne_zero 2 (pow_ne_zero 2 t.diagPos.ne'))).mp hy
      have h₁ : (t.d^2*t.ey)*(s.fy-t.fy)=0 := by linear_combination hy'/96
      rcases mul_eq_zero.mp h₁ with h₁|h₁
      · exact ((mul_pos (pow_pos t.diagPos 2) t.elbowPos).ne' h₁).elim
      · linarith
    cases s; cases t; simp_all
  · rintro ⟨⟨x,y⟩,hw⟩
    rw [component] at hw
    obtain ⟨hy,hxl,hxh⟩ := hw
    change y^2 = polynomial x at hy
    have hx : x < 0 := by linarith
    obtain ⟨hl,hlh,hho,_,_,hL,_,_⟩ := constants
    obtain ⟨ha,hc,hcd⟩ := bars
    let t : ℝ := -12/x
    have ht : 0 < t := div_pos_of_neg_of_neg (by norm_num) hx
    have htl : lo ≤ t := by
      dsimp [t]
      apply (le_div_iff_of_neg hx).2
      have hh := mul_le_mul_of_nonneg_left hxl hl.le
      nlinarith
    have hth : t ≤ hi := by
      dsimp [t]; apply (div_le_iff_of_neg hx).2; unfold hi; linarith
    have hto : 0 < outer-t := by linarith
    let d := Real.sqrt t
    let e := Real.sqrt (outer-t)/2
    have hd : 0 < d := Real.sqrt_pos.2 ht
    have he : 0 < e := by dsimp [e]; positivity
    have hd2 : d^2 = t := Real.sq_sqrt ht.le
    have he2 : 4*e^2 = outer-t := by dsimp [e]; nlinarith [Real.sq_sqrt hto.le]
    have hxt : -12/t = x := by dsimp [t]; field_simp [hx.ne]
    rw [← hxt,productFormula _ ht.ne'] at hy
    let u := (t+barC^2-barD^2)/(2*d)
    let v := y*t/(96*e)
    have hu : 2*d*u = t+barC^2-barD^2 := by dsimp [u]; field_simp [hd.ne']
    have hv : 96*e*v = y*t := by dsimp [v]; field_simp [he.ne']
    have hv2 : 4*t*v^2 = (hi-t)*(t-lo) := by
      have hsq := congrArg (fun z : ℝ => z^2) hv
      have hy' := (eq_div_iff (pow_ne_zero 3 ht.ne')).mp hy
      have hh : (outer-t)*(4*t*v^2-(hi-t)*(t-lo)) = 0 := by
        linear_combination hsq/576*t + hy'/576 - 4*t*v^2*he2
      rcases mul_eq_zero.mp hh with h|h
      · exact (hto.ne' h).elim
      · linarith
    have hf : u^2+v^2 = barC^2 := by
      have hh := congrArg (fun z : ℝ => z^2) hu
      have h : 4*t*(u^2+v^2-barC^2)=0 := by
        linear_combination hh + hv2 - t*hc + hcd - 4*u^2*hd2
      rcases mul_eq_zero.mp h with h|h
      · linarith
      · linarith
    have hae : distSq (d/2) e = barA^2 := by unfold distSq; linear_combination hd2/4 + he2/4 - ha
    have hbe : distSq (d/2-d) e = barA^2 := by unfold distSq; linear_combination hd2/4 + he2/4 - ha
    have haf : distSq u v = barC^2 := hf
    have hbf : distSq (u-d) v = barD^2 := by unfold distSq; linear_combination hf - hu + hd2
    let s : Placement := ⟨d,d/2,e,u,v,hd,he,hae,hbe,haf,hbf⟩
    refine ⟨s,Subtype.ext ?_⟩
    change chart s = (x,y)
    apply Prod.ext
    · change -12/d^2 = x
      rw [hd2,hxt]
    · change 24*(2*d*e)*(2*d*v)/(d^2)^2 = y
      apply (div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hd.ne'))).2
      linear_combination t*hv + (96*e*v-y*(d^2+t))*hd2

theorem OMA.solution : type_of% @OMA.S_mo_264273.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b c hz
    have hΔ : model.Δ ≠ 0 := by norm_num [model,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_iff]
    change (wy a b c)^2+0*wx a b c*wy a b c+0*wy a b c = _ ↔ _
    have h : (wy a b c)^2 - polynomial (wx a b c) = 576*cubic a b c/(z a b c)^3 := by
      unfold wy wx polynomial cubic z at *
      field_simp [hz]
      ring
    change (wy a b c)^2 + 0 * wx a b c * wy a b c + 0 * wy a b c =
      polynomial (wx a b c) ↔ _
    simp only [zero_mul,add_zero]
    rw [← sub_eq_zero,h]
    simp [hz]
  · intro a b c hc hz
    have h : c = -2*(a+b) := by unfold z at hz; linarith
    rw [h] at hc
    have hh : (a+b)^3 = 0 := by unfold cubic at hc; linear_combination hc/3
    have := eq_zero_of_pow_eq_zero hh
    constructor <;> linarith
  · intro x y
    have hz : z (y-x) (-x-y) (24+4*x) = 24 := by unfold z; ring
    refine ⟨hz,?_,?_⟩ <;> (first | unfold wx | unfold wy) <;> rw [hz] <;> ring
  · intro a b c hz
    unfold decode wx wy
    apply Prod.ext
    · dsimp
      field_simp [hz]
      ring
    · apply Prod.ext
      · dsimp
        field_simp [hz]
        ring
      · dsimp
        field_simp [hz]
        unfold z
        ring
  · intro P Q
    cases P <;> cases Q <;> try rfl
    rename_i x y hx X Y hX
    have hn (x y : ℝ) : model.negY x y = -y := by simp [negY,model]
    by_cases h : x = X ∧ y = -Y
    · rw [Point.add_of_Y_eq h.1 (by rw [hn]; exact h.2)]
      simp [coordinates,constructSum,chord,h]
    · rw [Point.add_some (show ¬(x = X ∧ y = model.negY X Y) by rwa [hn])]
      simp only [coordinates,constructSum,chord,if_neg h]
      by_cases hxx : x = X
      · have hyy : y ≠ -Y := fun e => h ⟨hxx,e⟩
        simp [slope,hn,hxx,hyy,addX,addY,negAddY,model,negY]
        ring <;> simp
      · simp [slope,hn,hxx,addX,addY,negAddY,model,negY]
        ring <;> simp
  · intro a b ⟨x,y,hx,hy⟩
    unfold distSq at hx hy ⊢
    have h : apexX a b = x := by unfold apexX; nlinarith
    have hs : b^2-(apexX a b)^2 = y^2 := by rw [h]; linarith
    unfold apexY
    rw [Real.sq_sqrt (by rw [hs]; positivity),h]
    constructor <;> nlinarith
  · exact ⟨Equiv.ofBijective _ chart_bij,fun _ => rfl⟩
