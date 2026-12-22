import OMAStatements.S_mo_466791

open OMA.S_mo_466791 Filter

namespace SymmetricHopf

theorem crossing (F : ℝ × E → E) (D : (ℝ × E) →L[ℝ] E) (m b c : ℝ) (z : E)
    (hF : HasFDerivAt F D (m,z)) (hb : b ≠ 0) (hc : c ≠ 0)
    (hD : ∀ v, D (0,v) = block 0 b c v)
    (u v : ℝ → E) (u' v' : E) (hu : u m = z) (hv : v m = z)
    (du : HasDerivAt u u' m) (dv : HasDerivAt v v' m)
    (eu : ∀ᶠ t in nhds m, F (t,u t) = 0) (ev : ∀ᶠ t in nhds m, F (t,v t) = 0) :
    u' = v' := by
  have branch (w : ℝ → E) (w' : E) (hw : w m = z) (dw : HasDerivAt w w' m)
      (ew : ∀ᶠ t in nhds m, F (t,w t) = 0) : D (1,w') = 0 := by
    have H := (show HasFDerivAt F D (m,w m) by rwa [hw]).comp_hasDerivAt m
      ((hasDerivAt_id m).prodMk dw)
    exact H.unique ((hasDerivAt_const m (0:E)).congr_of_eventuallyEq ew)
  have he : D (0,u'-v') = 0 := by
    have := sub_eq_zero.mpr ((branch u u' hu du eu).trans (branch v v' hv dv ev).symm)
    rw [← map_sub] at this
    simpa using this
  rw [hD] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg (fun q : E ↦ q.2.1) he
  have h3 := congrArg (fun q : E ↦ q.2.2) he
  simp [block] at h1 h2 h3
  apply Prod.ext
  · exact sub_eq_zero.mp (h1.resolve_left hc)
  apply Prod.ext
  · exact sub_eq_zero.mp (h3.resolve_left hb)
  · exact sub_eq_zero.mp (h2.resolve_left hb)

theorem axial_center (m : Bool) (μ s : ℝ) (hs : s^2=1) :
    axial m μ s = 0 := by cases m <;> simp [axial,hs]

theorem fixed_center (m : Bool) (μ s : ℝ) (hs : s^2=1) :
    field m μ (center s) = 0 := by simp [field,center,axial_center m μ s hs]

theorem axial_d (m : Bool) (μ z : ℝ) :
    HasDerivAt (axial m μ)
      (if m then (1-3*z^2)*(1-z^2-μ)-2*z^2*(1-z^2) else 1-3*z^2) z := by
  have dz := hasDerivAt_id z
  have one := hasDerivAt_const z (1:ℝ)
  have f := one.sub (dz.pow 2)
  have a := dz.mul f
  cases m
  · convert a using 1 <;> first | rfl | (dsimp [axial]; ring)
  · convert a.mul (f.sub_const μ) using 1 <;> first | rfl | (dsimp [axial]; ring)

end SymmetricHopf


open OMA.S_mo_466791 Filter

namespace SymmetricHopf

theorem linear_center (m : Bool) (μ s : ℝ) (hs : s^2=1) (v : E) :
    HasDerivAt (fun h : ℝ ↦ field m μ (center s+h • v))
      (block μ 1 (if m then 2*μ else -2) v) 0 := by
  rcases v with ⟨z,x,y⟩
  have line (p q : ℝ) : HasDerivAt (fun h : ℝ ↦ p+h*q) q 0 := by
    exact (((hasDerivAt_const (0:ℝ) p).add ((hasDerivAt_id (0:ℝ)).mul_const q))).congr_deriv (by ring)
  have dz := line s z
  have dx := line 0 x
  have dy := line 0 y
  have dr := (hasDerivAt_const (0:ℝ) μ).sub ((dx.pow 2).add (dy.pow 2))
  have hz := (axial_d m μ (s+0*z)).comp 0 dz
  have h := hz.prodMk (((dr.mul dx).sub dy).prodMk (dx.add (dr.mul dy)))
  apply h.congr_deriv
  cases m <;> simp [block,hs,Pi.add_apply,Pi.sub_apply,Pi.pow_apply] <;> ring

theorem origin (m : Bool) (μ : ℝ) (hm : |μ| < 1/2) :
    ∃ δ > 0, ∀ z : ℝ, 0 < |z| → |z| < δ → z^2/8 ≤ z*axial m μ z := by
  let g (z : ℝ) := (1-z^2)*(if m then 1-z^2-μ else 1)
  have hg : Continuous g := by cases m <;> dsimp [g] <;> fun_prop
  have h0 : 1/8 < g 0 := by
    have := (abs_lt.mp hm).2
    cases m <;> simp [g] <;> linarith
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (Ioi_mem_nhds h0))
  refine ⟨δ,hδ,fun z _ hz ↦ ?_⟩
  have := hd (by simpa [Real.dist_eq] using hz)
  change 1/8 < g z at this
  have eq : z*axial m μ z = z^2*g z := by cases m <;> simp [axial,g] <;> ring
  rw [eq]
  nlinarith [mul_nonneg (sq_nonneg z) (le_of_lt (sub_pos.mpr this))]

theorem stable (m : Bool) (μ s : ℝ) (hm : μ < 0) (hs : s^2=1) :
    ∃ η > 0, ∃ c > 0, ∀ v : E,
      |v.1-s| < η → rate m μ s v ≤ -c*energy s v := by
  let g (z : ℝ) := -z*(z+s)*(if m then 1-z^2-μ else 1)
  have fact (z : ℝ) : axial m μ z = (z-s)*g z := by
    have H : 1-z^2 = -(z-s)*(z+s) := by nlinarith
    cases m <;> simp [axial,g,H] <;> ring
  have hg : Continuous g := by cases m <;> dsimp [g] <;> fun_prop
  have gs : g s = if m then 2*μ else -2 := by
    have h : s*(s+s) = 2 := by nlinarith
    cases m <;> simp [g,hs,h,neg_mul] <;> ring
  have hneg : g s < 0 := by rw [gs]; cases m <;> simp <;> linarith
  obtain ⟨η,hη,hz⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (Iio_mem_nhds (show g s < g s/2 by linarith)))
  let c := min (-μ) (-g s/2)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  refine ⟨η,hη,c,hc,?_⟩
  rintro ⟨z,x,y⟩ hnear
  have h := hz (by simpa [Real.dist_eq] using hnear)
  change g z < g s/2 at h
  have hc1 : c ≤ -μ := min_le_left _ _
  have hc2 : c ≤ -g s/2 := min_le_right _ _
  let R := x^2+y^2
  have hr : 0 ≤ R := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hA : 2*g z ≤ -c := by linarith
  have hR : 2*(μ-R) ≤ -c := by linarith
  have hAz := mul_le_mul_of_nonneg_right hA (sq_nonneg (z-s))
  have hRr := mul_le_mul_of_nonneg_right hR hr
  simp only [rate,energy,field,fact]
  dsimp [R] at hRr
  nlinarith only [hAz,hRr]

theorem unstable (m : Bool) (μ s : ℝ) (hm : 0 < μ) (hs : s^2=1)
    (x y : ℝ) (hr : x^2+y^2 ≤ μ/2) :
    μ*(x^2+y^2) ≤ rate m μ s (s,x,y) := by
  simp only [rate,field]
  nlinarith [mul_nonneg (show 0 ≤ μ-2*(x^2+y^2) by linarith)
    (add_nonneg (sq_nonneg x) (sq_nonneg y))]

theorem circles (m : Bool) (s : ℝ) (hs : s^2=1) (r : ℝ) (hr : 0 < r) :
    (∀ t, HasDerivAt (orbit s r) (field m (r^2) (orbit s r t)) t) ∧
    Function.Periodic (orbit s r) (2*Real.pi) ∧ orbit s r 0 ≠ orbit s r Real.pi ∧
    ∀ t, energy s (orbit s r t) = r^2 := by
  have sq (t : ℝ) : (r*Real.cos t)^2+(r*Real.sin t)^2 = r^2 := by
    nlinarith only [congrArg (fun a : ℝ ↦ r^2*a) (Real.sin_sq_add_cos_sq t)]
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have H := (hasDerivAt_const t s).prodMk
      (((Real.hasDerivAt_cos t).const_mul r).prodMk ((Real.hasDerivAt_sin t).const_mul r))
    apply H.congr_deriv
    simp [orbit,field,sq,axial_center m _ s hs]
  · intro t
    simp [orbit,Real.cos_add,Real.sin_add]
  · intro h
    have e := congrArg (fun q : E ↦ q.2.1) h
    simp [orbit] at e
    linarith
  · intro t
    simpa [energy,orbit] using sq t

end SymmetricHopf


open OMA.S_mo_466791
open Set (Icc)

namespace SymmetricHopf

theorem energy_d (m : Bool) (μ s : ℝ) (p : ℝ → E) (t : ℝ)
    (h : HasDerivAt p (field m μ (p t)) t) :
    HasDerivAt (fun a ↦ energy s (p a)) (rate m μ s (p t)) t := by
  have u := hasFDerivAt_fst.comp_hasDerivAt t h
  have v := hasFDerivAt_snd.comp_hasDerivAt t h
  have x := hasFDerivAt_fst.comp_hasDerivAt t v
  have y := hasFDerivAt_snd.comp_hasDerivAt t v
  have H := (((u.sub_const s).pow 2).add (x.pow 2)).add (y.pow 2)
  apply H.congr_deriv
  dsimp [rate]
  ring

theorem decay (m : Bool) (μ s : ℝ) (hm : μ < 0) (hs : s^2=1) :
    ∃ d > 0, ∃ c > 0, ∀ (T : ℝ) (p : ℝ → E), 0 ≤ T →
    (∀ t ∈ Icc 0 T, HasDerivAt p (field m μ (p t)) t) →
    energy s (p 0) < d → energy s (p T) ≤ energy s (p 0)*Real.exp (-c*T) := by
  obtain ⟨η,hη,c,hc,bound⟩ := stable m μ s hm hs
  refine ⟨η^2,sq_pos_of_pos hη,c,hc,?_⟩
  intro T p hT hde h0
  let V (t : ℝ) := energy s (p t)
  let V' (t : ℝ) := rate m μ s (p t)
  have Hv (t) (ht : t ∈ Icc 0 T) : HasDerivAt V (V' t) t := energy_d m μ s p t (hde t ht)
  let b := (V 0+η^2)/2
  have b1 : V 0 ≤ b := by dsimp [b,V]; linarith
  have b2 : b < η^2 := by dsimp [b,V]; linarith
  have vb (t : ℝ) (ht : V t < η^2) : V' t ≤ -c*V t := by
    apply bound
    dsimp [V,energy] at ht
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg ((p t).2.1),sq_nonneg ((p t).2.2)]
  have he : ∀ t ∈ Icc 0 T, V t ≤ b := by
    intro t ht
    apply image_le_of_deriv_right_lt_deriv_boundary (f:=V) (B:=fun _ ↦ b)
      (fun a ha ↦ (Hv a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ (Hv a ⟨ha.1,ha.2.le⟩).hasDerivWithinAt) b1
      (fun a ↦ hasDerivAt_const a b) _ ht
    intro a ha heq
    have H := vb a (heq.trans_lt b2)
    have hpos : 0 < b := by
      have hv : 0 ≤ V 0 := by dsimp [V,energy]; positivity
      dsimp [b]
      positivity
    rw [heq] at H
    exact H.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hpos)
  let W (a : ℝ) := V a * Real.exp (c*a)
  let W' (a : ℝ) := (V' a + c*V a)*Real.exp (c*a)
  have Hw (a) (ha : a ∈ Icc 0 T) : HasDerivAt W (W' a) a := by
    apply ((Hv a ha).mul (((hasDerivAt_id a).const_mul c).exp)).congr_deriv
    dsimp [W']
    ring
  have hfinal : W T ≤ V 0 := by
    apply image_le_of_deriv_right_le_deriv_boundary (f:=W) (B:=fun _ ↦ V 0)
      (fun a ha ↦ (Hw a ha).continuousAt.continuousWithinAt)
      (fun a ha ↦ (Hw a ⟨ha.1,ha.2.le⟩).hasDerivWithinAt)
      (by simp [W]) continuousOn_const (fun a _ ↦ (hasDerivAt_const a (V 0)).hasDerivWithinAt) _
      (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
    intro a ha
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    linarith [vb a ((he a ⟨ha.1,ha.2.le⟩).trans_lt b2)]
  change V T ≤ V 0 * Real.exp (-c*T)
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hfinal

end SymmetricHopf


open OMA.S_mo_466791

namespace SymmetricHopf

theorem fixed_iff (μ : ℝ) (v : E) : field false μ v = 0 ↔
    v = center 0 ∨ v = center 1 ∨ v = center (-1) := by
  constructor
  · rcases v with ⟨z,x,y⟩
    intro h
    let A := μ-(x^2+y^2)
    have h1 : z*(1-z^2) = 0 := congrArg Prod.fst h
    have h2 : A*x-y = 0 := congrArg (fun q : E ↦ q.2.1) h
    have h3 : x+A*y = 0 := congrArg (fun q : E ↦ q.2.2) h
    have h4 : x^2+y^2=0 := by
      linear_combination x*h3-y*h2
    have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    have hy : y=0 := by nlinarith [sq_nonneg y,sq_nonneg x]
    obtain h|h := mul_eq_zero.mp h1
    · simp [center,h,hx,hy]
    have e : (z-1)*(z+1)=0 := by nlinarith
    obtain h|h := mul_eq_zero.mp e
    · exact Or.inr (Or.inl (by simp [center,sub_eq_zero.mp h,hx,hy]))
    · exact Or.inr (Or.inr (by simp [center,show z = -1 by linarith,hx,hy]))
  · rintro (rfl|rfl|rfl)
    · simp [center,field,axial]
    · exact fixed_center false μ 1 (by norm_num)
    · exact fixed_center false μ (-1) (by norm_num)

theorem exchange (s : ℝ) (hs : s^2=1) (μ : ℝ) (hm : |μ| < 1/2) :
    let q := s*Real.sqrt (1-μ)
    field true μ (center q) = 0 ∧ (q = s ↔ μ = 0) ∧
    HasDerivAt (fun t ↦ s*Real.sqrt (1-t)) (-s/(2*Real.sqrt (1-μ))) μ ∧
    HasDerivAt (axial true μ) (2*μ) s ∧
    HasDerivAt (axial true μ) (-2*μ*(1-μ)) q ∧
    (μ ≠ 0 → (2*μ)*(-2*μ*(1-μ)) < 0) := by
  dsimp only
  have hp : 0 < 1-μ := by linarith [(abs_lt.mp hm).2]
  have sq : (s*Real.sqrt (1-μ))^2 = 1-μ := by
    rw [mul_pow,hs,Real.sq_sqrt hp.le,one_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [field,center,axial,sq]
  · constructor
    · intro h
      rw [h,hs] at sq
      linarith
    · rintro rfl
      simp
  · have H := (((hasDerivAt_const μ (1:ℝ)).sub (hasDerivAt_id μ)).sqrt hp.ne').const_mul s
    apply H.congr_deriv
    simp [Pi.sub_apply]
    ring
  · convert axial_d true μ s using 1 <;> simp [hs] <;> ring
  · convert axial_d true μ (s*Real.sqrt (1-μ)) using 1 <;> simp [sq] <;> ring
  · intro hn
    nlinarith [mul_pos (sq_pos_of_ne_zero hn) hp]

end SymmetricHopf

theorem OMA.solution : type_of% @OMA.S_mo_466791.main := by
  refine ⟨SymmetricHopf.crossing,?_,SymmetricHopf.fixed_iff,SymmetricHopf.exchange⟩
  intro m
  refine ⟨?_,SymmetricHopf.linear_center m,SymmetricHopf.origin m,
    SymmetricHopf.stable m,SymmetricHopf.decay m,SymmetricHopf.unstable m,SymmetricHopf.circles m⟩
  intro μ
  refine ⟨?_,SymmetricHopf.fixed_center m μ⟩
  cases m <;> simp [field,center,axial]
