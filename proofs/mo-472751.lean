import OMAStatements.S_mo_472751

open Set
open OMA.S_mo_472751

namespace OMA.P_mo_472751

private theorem causal_time_nonneg {n : ℕ} {x : Cover n} (h : CausalVector x) :
    0 ≤ x.1.1 := by
  obtain ⟨hfuture, hq⟩ := h
  unfold quadratic at hq
  by_contra! ht
  have hu : 0 < x.2.1 := by linarith
  nlinarith [mul_neg_of_neg_of_pos ht hu,
    sq_nonneg (x.2.2 - Real.sqrt 2 * x.2.1), sq_nonneg ‖x.1.2‖]

private theorem timelike_time_pos {n : ℕ} {x : Cover n} (h : TimelikeVector x) :
    0 < x.1.1 := by
  have hnonneg := causal_time_nonneg (show CausalVector x from ⟨h.1, h.2.le⟩)
  by_contra! ht
  have hz : x.1.1 = 0 := le_antisymm ht hnonneg
  have hq := h.2
  unfold quadratic at hq
  rw [hz] at hq
  nlinarith [sq_nonneg (x.2.2 - Real.sqrt 2 * x.2.1), sq_nonneg ‖x.1.2‖]

private theorem segment_timelike {n : ℕ} {a b : Cover n} (h : Segment TimelikeVector a b) :
    a.1.1 < b.1.1 := by
  obtain ⟨γ, hc, rfl, rfl, hd⟩ := h
  have hm : StrictMonoOn (fun s => (γ s).1.1) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.fst.fst
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨v, hv, htime⟩ := hd s hs
    rw [hv.hasFDerivAt.fst.fst.hasDerivAt.deriv]
    simpa using timelike_time_pos htime
  exact hm (by norm_num) (by norm_num) (by norm_num)

private theorem segment_causal {n : ℕ} {a b : Cover n} (h : Segment CausalVector a b) :
    a.1.1 ≤ b.1.1 ∧
      (a.1.1 = b.1.1 → a.2.1 < b.2.1 ∧
        a.2.2 - Real.sqrt 2 * a.2.1 = b.2.2 - Real.sqrt 2 * b.2.1) := by
  obtain ⟨γ, hc, rfl, rfl, hd⟩ := h
  let t : ℝ → ℝ := fun s => (γ s).1.1
  let u : ℝ → ℝ := fun s => (γ s).2.1
  let v : ℝ → ℝ := fun s => (γ s).2.2 - Real.sqrt 2 * (γ s).2.1
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have ht : MonotoneOn t (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc.fst.fst ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨w, hw, _⟩ := hd s hs
      exact hw.hasFDerivAt.fst.fst.hasDerivAt.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨w, hw, hcone⟩ := hd s hs
      change 0 ≤ deriv (fun s => (γ s).1.1) s
      rw [hw.hasFDerivAt.fst.fst.hasDerivAt.deriv]
      simpa using causal_time_nonneg hcone
  refine ⟨ht hzero hone zero_le_one, fun he => ?_⟩
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, t s = t 0 := by
    intro s hs
    apply le_antisymm _ (ht hzero hs hs.1)
    exact (ht hs hone hs.2).trans_eq he.symm
  have hvel : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ du : ℝ,
      0 < du ∧ HasDerivAt u du s ∧ HasDerivAt v 0 s := by
    intro s hs
    obtain ⟨w, hw, hfuture, hq⟩ := hd s hs
    have hlocal : t =ᶠ[nhds s] fun _ => t 0 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => hconst r (Ioo_subset_Icc_self hr)
    have hdt : w.1.1 = 0 := by
      simpa using hw.hasFDerivAt.fst.fst.hasDerivAt.unique
        ((hasDerivAt_const s (t 0)).congr_of_eventuallyEq hlocal)
    have hdu : 0 < w.2.1 := by simpa [hdt] using hfuture
    have hdv : w.2.2 - Real.sqrt 2 * w.2.1 = 0 := by
      unfold quadratic at hq
      rw [hdt] at hq
      nlinarith [sq_nonneg (w.2.2 - Real.sqrt 2 * w.2.1), sq_nonneg ‖w.1.2‖]
    have huReal : HasDerivAt u w.2.1 s := by
      simpa using hw.hasFDerivAt.snd.fst.hasDerivAt
    have hvReal : HasDerivAt (fun r => (γ r).2.2) w.2.2 s := by
      simpa using hw.hasFDerivAt.snd.snd.hasDerivAt
    have hvZero : HasDerivAt v (w.2.2 - Real.sqrt 2 * w.2.1) s :=
      hvReal.fun_sub (huReal.const_mul (Real.sqrt 2))
    rw [hdv] at hvZero
    exact ⟨w.2.1, hdu, huReal, hvZero⟩
  have hu : StrictMonoOn u (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.snd.fst
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨du, hdu, hu, _⟩ := hvel s hs
    rwa [hu.deriv]
  have hv : ContinuousOn v (Icc 0 1) := hc.snd.snd.sub (continuousOn_const.mul hc.snd.fst)
  have hv' : ∀ s ∈ interior (Icc (0 : ℝ) 1), HasDerivWithinAt v 0 (interior (Icc 0 1)) s := by
    intro s hs
    rw [interior_Icc] at hs
    obtain ⟨_, _, _, hv⟩ := hvel s hs
    exact hv.hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1) hv hv'
    (fun _ _ => le_rfl)
  have hanti : AntitoneOn v (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hv hv' (fun _ _ => le_rfl)
  exact ⟨hu hzero hone zero_lt_one,
    le_antisymm (hmono hzero hone zero_le_one) (hanti hzero hone zero_le_one)⟩

private theorem same_circle_integer {a b : ℝ} (h : (a : TorusCircle) = b) :
    ∃ k : ℤ, (k : ℝ) = a - b := by
  have h' : ((a - b : ℝ) : TorusCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h'

private theorem causal {n : ℕ} : Causal (n := n) := by
  rintro x ⟨a, b, ha, hb, hp⟩
  have he := ha.trans hb.symm
  have ht : a.1.1 = b.1.1 := congrArg (fun p : Spacetime n => p.1.1) he
  have haux : a.1.1 ≤ b.1.1 ∧ (a.1.1 = b.1.1 → a.2.1 < b.2.1 ∧
      a.2.2 - Real.sqrt 2 * a.2.1 = b.2.2 - Real.sqrt 2 * b.2.1) := by
    clear ha hb he ht x
    induction hp with
    | single h => exact segment_causal h
    | tail h₁ h₂ ih =>
      obtain ⟨hle, hmiddle⟩ := ih
      obtain ⟨hle', hlast⟩ := segment_causal h₂
      refine ⟨hle.trans hle', fun he => ?_⟩
      obtain ⟨hu, hv⟩ := hmiddle (le_antisymm hle (hle'.trans_eq he.symm))
      obtain ⟨hu', hv'⟩ := hlast (le_antisymm hle' (he.symm.le.trans hle))
      exact ⟨hu.trans hu', hv.trans hv'⟩
  obtain ⟨hu, hv⟩ := haux.2 ht
  obtain ⟨k, hk⟩ := same_circle_integer (congrArg (fun p : Spacetime n => p.2.1) he)
  obtain ⟨l, hl⟩ := same_circle_integer (congrArg (fun p : Spacetime n => p.2.2) he)
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  apply irrational_sqrt_two.ne_rational l k
  apply (eq_div_iff hk0).mpr
  rw [hk, hl]
  linarith

private theorem circle_add_integer (x : ℝ) (k : ℤ) :
    ((x + k : ℝ) : TorusCircle) = x := by
  have h : ((k : ℝ) : TorusCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, h, add_zero]

private theorem project_surjective {n : ℕ} : Function.Surjective (@project n) := by
  rintro ⟨tw, u, v⟩
  obtain ⟨u', rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨v', rfl⟩ := QuotientAddGroup.mk_surjective v
  exact ⟨(tw, u', v'), rfl⟩

private theorem chronology {n : ℕ} (x y : Spacetime n) :
    Chronological x y ↔ x.1.1 < y.1.1 := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have htime : a.1.1 < b.1.1 := by
      clear x y ha hb
      induction h with
      | single h => exact segment_timelike h
      | tail _ h ih => exact ih.trans (segment_timelike h)
    rw [← ha, ← hb]
    exact htime
  · intro ht
    obtain ⟨a, rfl⟩ := project_surjective x
    obtain ⟨b, rfl⟩ := project_surjective y
    let dt := b.1.1 - a.1.1
    let dw := b.1.2 - a.1.2
    have hdt : 0 < dt := sub_pos.mpr ht
    obtain ⟨k, hk⟩ := exists_int_gt ((1 + ‖dw‖ ^ 2) / (2 * dt) - (b.2.1 - a.2.1))
    let du := b.2.1 + (k : ℝ) - a.2.1
    let z := Real.sqrt 2 * du - (b.2.2 - a.2.2)
    let l := ⌊z⌋
    let c : Cover n := (b.1, b.2.1 + k, b.2.2 + l)
    have hproj : project c = project b := by
      simp only [project, c, circle_add_integer]
    have hdu : (1 + ‖dw‖ ^ 2) / (2 * dt) < du := by dsimp [du] at *; linarith
    have hlarge := (div_lt_iff₀ (by positivity : 0 < 2 * dt)).mp hdu
    have hpos : 0 < du := lt_trans (by positivity) hdu
    have hl₁ := Int.floor_le z
    have hl₂ := Int.lt_floor_add_one z
    have herr₁ : -1 < b.2.2 + l - a.2.2 - Real.sqrt 2 * du := by dsimp [l, z] at *; linarith
    have herr₂ : b.2.2 + l - a.2.2 - Real.sqrt 2 * du ≤ 0 := by dsimp [l, z] at *; linarith
    have hsquare : (b.2.2 + l - a.2.2 - Real.sqrt 2 * du) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 + (b.2.2 + l - a.2.2 - Real.sqrt 2 * du) by linarith)
        (show 0 ≤ 1 - (b.2.2 + l - a.2.2 - Real.sqrt 2 * du) by linarith)]
    have hcone : TimelikeVector (c - a) := by
      constructor
      · change 0 < dt + du
        positivity
      · change (b.2.2 + l - a.2.2 - Real.sqrt 2 * du) ^ 2 + ‖dw‖ ^ 2 - 2 * dt * du < 0
        linarith [show du * (2 * dt) = 2 * dt * du by ring]
    refine ⟨a, c, rfl, hproj, .single ?_⟩
    refine ⟨fun s => a + s • (c - a), by fun_prop, by simp, by simp, ?_⟩
    intro s _
    refine ⟨c - a, ?_, hcone⟩
    simpa using ((hasDerivAt_id s).smul_const (c - a)).const_add a

end OMA.P_mo_472751

namespace OMA.P_mo_472751

open scoped Cardinal

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem charts (n : ℕ) : Nonempty (ChartedSpace (Cover n) (Spacetime n)) := by
  letI : ChartedSpace ℝ TorusCircle :=
    (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace QuotientAddGroup.mk_surjective
  exact ⟨inferInstanceAs (ChartedSpace
    (ModelProd (ModelProd ℝ (Extra n)) (ModelProd ℝ ℝ)) (Spacetime n))⟩

private theorem dim (n : ℕ) : Module.finrank ℝ (Cover n) = 3 + n := by
  simp [Module.finrank_prod]
  omega

/-- A sphere in the two unbounded directions separates the image of the time-zero slice
from infinity. Opposite time rays both meet the sphere, contradicting connectedness. -/
private theorem nonhomeomorphic : ¬ Nonempty (Spacetime 0 ≃ₜ Spacetime 1) := by
  rintro ⟨h⟩
  let p (t : ℝ) : Spacetime 0 := ((t, 0), (0, 0))
  let time (x : Spacetime 0) := x.1.1
  let rad (x : Spacetime 1) := ‖x.1‖
  let S : Set (Spacetime 0) := {(0 : ℝ × Extra 0)} ×ˢ univ
  have hp : Continuous p := by fun_prop
  have ht : Continuous time := by fun_prop
  have hr : Continuous rad := by fun_prop
  have hS : IsCompact S := isCompact_singleton.prod isCompact_univ
  obtain ⟨M, hM⟩ := ((hS.image h.continuous).image hr).bddAbove
  let R : ℝ := max 0 M + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left (0 : ℝ) M]
  have hMR : M < R := by dsimp [R]; linarith [le_max_right (0 : ℝ) M]
  have hsmall : rad (h (p 0)) < R :=
    (hM (mem_image_of_mem _ (mem_image_of_mem _ (by simp [S, p])))).trans_lt hMR
  let K : Set (Spacetime 1) := Metric.closedBall (0 : ℝ × Extra 1) R ×ˢ univ
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_univ
  have htK := (hK.image h.symm.continuous).image ht
  obtain ⟨L, hL⟩ := htK.bddBelow
  obtain ⟨U, hU⟩ := htK.bddAbove
  let lo : ℝ := min 0 L - 1
  let hi : ℝ := max 0 U + 1
  have hlo : lo < 0 := by dsimp [lo]; linarith [min_le_left (0 : ℝ) L]
  have hhi : 0 < hi := by dsimp [hi]; linarith [le_max_left (0 : ℝ) U]
  have hlargeLo : R < rad (h (p lo)) := by
    by_contra! hf
    have hm : h (p lo) ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right, rad] using hf, trivial⟩
    have hbound := hL (mem_image_of_mem _ (mem_image_of_mem _ hm))
    simp [time, p] at hbound
    dsimp [lo] at hbound
    linarith [min_le_right (0 : ℝ) L]
  have hlargeHi : R < rad (h (p hi)) := by
    by_contra! hf
    have hm : h (p hi) ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right, rad] using hf, trivial⟩
    have hbound := hU (mem_image_of_mem _ (mem_image_of_mem _ hm))
    simp [time, p] at hbound
    dsimp [hi] at hbound
    linarith [le_max_right (0 : ℝ) U]
  have hc : Continuous (fun t => rad (h (p t))) := hr.comp (h.continuous.comp hp)
  obtain ⟨a, ha, har⟩ :=
    intermediate_value_Icc' hlo.le hc.continuousOn (show R ∈ Icc _ _ from ⟨hsmall.le, hlargeLo.le⟩)
  obtain ⟨b, hb, hbr⟩ :=
    intermediate_value_Icc hhi.le hc.continuousOn (show R ∈ Icc _ _ from ⟨hsmall.le, hlargeHi.le⟩)
  have hdim : 1 < Module.rank ℝ (ℝ × Extra 1) := by
    rw [← Module.finrank_eq_rank]
    norm_cast
    simp [Module.finrank_prod]
  let A : Set (Spacetime 1) := Metric.sphere (0 : ℝ × Extra 1) R ×ˢ univ
  have hA : IsConnected A := (isConnected_sphere hdim _ hR.le).prod isConnected_univ
  have ham : h (p a) ∈ A := ⟨by simpa [Metric.mem_sphere, dist_zero_right, rad] using har, trivial⟩
  have hbm : h (p b) ∈ A := ⟨by simpa [Metric.mem_sphere, dist_zero_right, rad] using hbr, trivial⟩
  let f : Spacetime 1 → ℝ := time ∘ h.symm
  have hf : Continuous f := ht.comp h.symm.continuous
  have han : a ∈ f '' A := ⟨_, ham, by simp [f, time, p]⟩
  have hbn : b ∈ f '' A := ⟨_, hbm, by simp [f, time, p]⟩
  have hzero : (0 : ℝ) ∈ f '' A :=
    (hA.isPreconnected.image f hf.continuousOn).ordConnected.out han hbn ⟨ha.2, hb.1⟩
  obtain ⟨x, hx, hx0⟩ := hzero
  have hSx : h.symm x ∈ S := by
    have ht0 : (h.symm x).1.1 = 0 := hx0
    refine ⟨?_, trivial⟩
    apply Set.mem_singleton_iff.mpr
    exact Prod.ext ht0 (Subsingleton.elim _ _)
  have hle : rad x ≤ M := hM ⟨x, ⟨h.symm x, hSx, h.apply_symm_apply x⟩, rfl⟩
  have hxR : rad x = R := by
    simpa [Metric.mem_sphere, dist_zero_right, rad] using hx.1
  linarith

private theorem circleCard : Cardinal.mk TorusCircle = Cardinal.continuum := by
  rw [Cardinal.mk_congr (AddCircle.equivIco (1 : ℝ) 0)]
  exact Cardinal.mk_Ico_real (by norm_num)

private theorem extraOneCard : Cardinal.mk (Extra 1) = Cardinal.continuum := by
  rw [Cardinal.mk_congr (WithLp.equiv 2 (Fin 1 → ℝ)), Cardinal.mk_congr (Equiv.funUnique (Fin 1) ℝ),
    Cardinal.mk_real]

private noncomputable def chronologyEquiv : Spacetime 0 ≃ Spacetime 1 :=
  (Equiv.prodAssoc ℝ (Extra 0) (TorusCircle × TorusCircle)).trans <|
    (Equiv.prodCongr (Equiv.refl ℝ) (Classical.choice (Cardinal.eq.mp (by
      simp [Cardinal.mk_prod, extraOneCard, circleCard, Cardinal.continuum_mul_self])))).trans
      (Equiv.prodAssoc ℝ (Extra 1) (TorusCircle × TorusCircle)).symm

end OMA.P_mo_472751

open OMA.P_mo_472751 in
theorem OMA.solution : type_of% @OMA.S_mo_472751.main := by
  refine ⟨causal, causal, charts 0, charts 1, by rw [dim, dim]; decide, nonhomeomorphic, chronologyEquiv, ?_⟩
  intro x y
  rw [chronology, chronology]
  rfl
