import OMAStatements.S_mo_452214

/-!
Source: https://mathoverflow.net/questions/452214
Credit: @Cameron-Lyons (Codex)

Lift the displacement of a hypothetical free involution to a complex
logarithm on the slit disk. The imaginary part of the log difference
changes sign on each orbit and must vanish somewhere. Its exponential
there would be positive real, yet the displacement quotient is -1.
-/

namespace OMA.S_mo_452214
noncomputable section
open Set Metric Topology Complex
open scoped ComplexConjugate

/-- Lift the contraction in reverse, starting with a constant logarithm. -/
lemma logOnStar {S : Set ℂ} {a : ℂ} (ha : a ∈ S) (h : StarConvex ℝ a S)
    (d : S → ℂ) (hd : Continuous d) (hd0 : ∀ z, d z ≠ 0) :
    ∃ l : S → ℂ, Continuous l ∧ ∀ z, exp (l z) = d z := by
  let P : unitInterval × S → S := fun x =>
    ⟨(1-x.1.val) • a + x.1.val • x.2.val,
      h x.2.property (sub_nonneg.mpr x.1.property.2) x.1.property.1 (sub_add_cancel _ _)⟩
  have hP : Continuous P := by unfold P; fun_prop
  let H : C(unitInterval × S, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨d (P x), hd0 _⟩, (hd.comp hP).subtype_mk _⟩
  let g : C(S, ℂ) := ContinuousMap.const _ (log (d ⟨a,ha⟩))
  have H0 : ∀ z : S, H (0,z) = ⟨exp (g z), exp_ne_zero _⟩ := by
    intro z
    apply Subtype.ext
    have h0 : P (0,z) = ⟨a,ha⟩ := Subtype.ext (by simp [P])
    change d (P (0,z)) = exp (log _)
    rw [h0, exp_log (hd0 _)]
  let L := Complex.isCoveringMap_exp.liftHomotopy H g H0
  refine ⟨fun z => L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro z
  have hl : exp (L (1,z)) = d (P (1,z)) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H g H0) (1,z))
  have h1 : P (1,z) = z := Subtype.ext (by simp [P])
  exact hl.trans (congrArg d h1)

/-- Every continuous involution of a nonempty star-convex plane set has a fixed point. -/
lemma fixedOnStar {S : Set ℂ} {a : ℂ} (ha : a ∈ S) (h : StarConvex ℝ a S)
    (f : S → S) (hf : Continuous f) (hi : Function.Involutive f) :
    ∃ z, f z = z := by
  by_contra! hfree
  let d := fun z : S => (f z).val - z.val
  have hd : ∀ z, d z ≠ 0 := fun z => sub_ne_zero.mpr (fun e => hfree z (Subtype.ext e))
  obtain ⟨l,hl,he⟩ := logOnStar ha h d (by unfold d; fun_prop) hd
  let x : S := ⟨a,ha⟩
  let g := fun z => (l (f z) - l z).im
  have hg : Continuous g := by unfold g; fun_prop
  have flip (z : S) : g (f z) = -g z := by simp [g,hi z, sub_eq_neg_add,add_comm]
  let _ : ContractibleSpace S := h.contractibleSpace ⟨a,ha⟩
  have hh : ∃ z, g z = 0 := by
    rcases le_total (g x) 0 with hx | hx
    · exact intermediate_value_univ x (f x) hg ⟨hx, by rw [flip]; linarith⟩
    · exact intermediate_value_univ (f x) x hg ⟨by rw [flip]; linarith,hx⟩
  obtain ⟨z,hz⟩ := hh
  have hneg : d (f z) = -d z := by simp [d,hi z]
  have hn : exp (l (f z) - l z) = -1 := by
    rw [exp_sub,he,he,hneg,neg_div,div_self (hd _)]
  have hp := congrArg Complex.re hn
  rw [exp_re,show (l (f z) - l z).im = 0 from hz,Real.cos_zero,mul_one,
    neg_re,one_re] at hp
  linarith [Real.exp_pos (l (f z) - l z).re]

lemma slit_iff (z : ℂ) : z ∈ slitPlane ↔ ¬opposite z := by
  simp only [Complex.mem_slitPlane_iff,opposite,not_and]
  constructor
  · rintro (hp|hn) he
    · exact not_le.mpr hp
    · exact (hn he).elim
  · intro h
    by_cases he : z.im = 0
    · exact .inl (lt_of_not_ge (h he))
    · exact .inr he

/-- An involution acts freely on the complement of its entire fixed set. -/
lemma noAction {S : Set ℂ} {a : ℂ} (ha : a ∈ S ∩ slitPlane)
    (hc : StarConvex ℝ a (S ∩ slitPlane)) : ¬realizes S := by
  rintro ⟨f,hf,hm,hi⟩
  have hmap : MapsTo f (S ∩ slitPlane) (S ∩ slitPlane) := by
    intro z hz
    refine ⟨hm hz.1,(slit_iff _).mpr ?_⟩
    intro hbad
    have he := (hi _ (hm hz.1)).2.mpr hbad
    rw [(hi _ hz.1).1] at he
    exact (slit_iff _).mp hz.2 ((hi _ hz.1).2.mp he.symm)
  let g : ↥(S ∩ slitPlane) → ↥(S ∩ slitPlane) := fun z => ⟨f z.val,hmap z.property⟩
  have hgc : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp (hf.mono inter_subset_left)).subtype_mk _
  obtain ⟨z,hz⟩ := fixedOnStar ha hc g hgc (fun t => Subtype.ext (hi _ t.property.1).1)
  exact (slit_iff _).mp z.property.2 ((hi _ z.property.1).2.mp (congrArg Subtype.val hz))

lemma noActions : ¬realizes openDisk ∧ ¬realizes fullDisk := by
  let a : ℝ := 1/2
  have ha : 0 < a := by unfold a; norm_num
  have hn : ‖(a:ℂ)‖ < 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos ha]
    unfold a
    norm_num
  have hs : (a:ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ha
  have ho : (a:ℂ) ∈ Metric.ball (0:ℂ) 1 := by simpa only [Metric.mem_ball,dist_zero_right]
  have hc : (a:ℂ) ∈ fullDisk := Metric.ball_subset_closedBall ho
  refine ⟨noAction (S := openDisk) (a := (a:ℂ))
    ⟨⟨ho,slitPlane_ne_zero hs⟩,hs⟩ ?_, noAction ⟨hc,hs⟩
      (((convex_closedBall (0:ℂ) 1).starConvex hc).inter (starConvex_ofReal_slitPlane ha))⟩
  have he : openDisk ∩ slitPlane = Metric.ball (0:ℂ) 1 ∩ slitPlane := by
    ext z
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,slitPlane_ne_zero h.2⟩,h.2⟩⟩
  rw [he]
  exact ((convex_ball (0:ℂ) 1).starConvex ho).inter (starConvex_ofReal_slitPlane ha)

lemma denom {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) :
    1 - (t:ℂ)*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have := congrArg norm h
  rw [norm_one,norm_mul,hz,mul_one,norm_real,Real.norm_eq_abs] at this
  exact ht.ne this.symm

lemma norm_change {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) :
    ‖change t z‖ = 1 := by
  have hz1 : z * conj z = 1 := by rw [mul_conj,normSq_eq_norm_sq,hz,one_pow,ofReal_one]
  have he : 1 - (t:ℂ)*z = z * conj (z - t) := by
    rw [map_sub,conj_ofReal,mul_sub,hz1,mul_comm z]
  have hd := norm_ne_zero_iff.mpr (denom ht hz)
  rw [he,norm_mul,hz,one_mul,RCLike.norm_conj] at hd
  rw [change,norm_div,he,norm_mul,hz,one_mul,RCLike.norm_conj,div_self hd]

lemma undo_change {t : ℝ} {z : ℂ} (ht : |t| < 1) (hz : ‖z‖ = 1) :
    change (-t) (change t z) = z := by
  have hd := denom (t := -t) (by rwa [abs_neg]) (norm_change ht hz)
  rw [change,div_eq_iff hd]
  rw [ofReal_neg]
  have h : change t z * (1 - (t:ℂ)*z) = z-t := div_mul_cancel₀ _ (denom ht hz)
  linear_combination h

lemma radius_abs (t : ↥Radius) : |t.val| < 1 := by rw [abs_of_pos t.property.1];exact t.property.2

lemma coord_norm (x : Annuli) : ‖coord x‖ = x.1.val := by
  rw [coord,norm_mul,norm_change (radius_abs _) x.2.property,mul_one,norm_real,
    Real.norm_eq_abs,abs_of_pos x.1.property.1]

lemma coord_mem (x : Annuli) : coord x ∈ openDisk := by
  simp only [openDisk,mem_sdiff,Metric.mem_ball,dist_zero_right,mem_singleton_iff]
  exact ⟨by rw [coord_norm];exact x.1.property.2,
    norm_pos_iff.mp (by rw [coord_norm];exact x.1.property.1)⟩

lemma radial (w : ↥openDisk) : ‖w.val‖ ∈ Radius := by
  exact ⟨norm_pos_iff.mpr w.property.2, by simpa [Metric.mem_ball] using w.property.1⟩

lemma unit_arg (w : ↥openDisk) : ‖w.val / (‖w.val‖:ℂ)‖ = 1 := by
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (radial w).1.ne']

lemma neg_radial (w : ↥openDisk) : |-‖w.val‖| < 1 := by
  rw [abs_neg,abs_of_nonneg (norm_nonneg _)]
  exact (radial w).2

/-- The inverse recovers radius by the norm and reverses the angular transformation. -/
def diskEquiv : Annuli ≃ₜ ↥openDisk where
  toFun x := ⟨coord x,coord_mem x⟩
  invFun w := (⟨‖w.val‖,radial w⟩,
    ⟨change (-‖w.val‖) (w.val / (‖w.val‖:ℂ)),norm_change (neg_radial w) (unit_arg w)⟩)
  left_inv x := by
    apply Prod.ext
    · exact Subtype.ext (coord_norm _)
    apply Subtype.ext
    change change (-‖coord x‖) (coord x / (‖coord x‖:ℂ)) = x.2.val
    have ht := ofReal_ne_zero.mpr x.1.property.1.ne'
    rw [coord_norm,coord,mul_div_cancel_left₀ _ ht,undo_change (radius_abs _) x.2.property]
  right_inv w := by
    apply Subtype.ext
    change (‖w.val‖:ℂ) * change ‖w.val‖ (change (-‖w.val‖) (w.val / (‖w.val‖:ℂ))) = w.val
    have he := undo_change (neg_radial w) (unit_arg w)
    rw [neg_neg] at he
    rw [he,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (radial w).1.ne')]
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coord change
    refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) ?_)
    exact fun x => denom (radius_abs x.1) x.2.property
  continuous_invFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    have h : Continuous (fun w : ↥openDisk => w.val / (‖w.val‖:ℂ)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun w => ofReal_ne_zero.mpr (radial w).1.ne')
    unfold change
    exact Continuous.div (by fun_prop) (by fun_prop) (fun w => denom (neg_radial w) (unit_arg w))

lemma coord_conj (x : Annuli) :
    coord (x.1,⟨conj x.2.val,by simp [x.2.property]⟩) = conj (coord x) := by
  simp [coord,change]

lemma fixed_phase (x : Annuli) : conj (coord x) = coord x ↔
    x.2.val = 1 ∨ x.2.val = -1 := by
  have hc : conj (coord x) = coord x ↔ conj x.2.val = x.2.val := by
    rw [← coord_conj]
    constructor
    · intro h
      have he := diskEquiv.injective (a₁ := (x.1,⟨conj x.2.val,by simp [x.2.property]⟩))
        (a₂ := x) (Subtype.ext h)
      exact congrArg (fun y : Annuli => y.2.val) he
    · intro h
      simp [coord,h]
  rw [hc]
  constructor
  · intro h
    have hm := mul_conj x.2.val
    rw [h,normSq_eq_norm_sq,x.2.property,one_pow,ofReal_one,← sq] at hm
    exact sq_eq_one_iff.mp hm
  · rintro (h|h) <;> simp [h]

lemma negative_phase (x : Annuli) (h : x.2.val = -1) :
    coord x = -(x.1.val:ℂ) := by
  have he : change x.1.val x.2.val = -1 := by
    rw [change,div_eq_iff (denom (radius_abs x.1) x.2.property),h]
    ring
  rw [coord,he,mul_neg_one]

lemma positive_phase (x : Annuli) (h : x.2.val = 1) :
    coord x = (x.1.val:ℂ) := by
  have he : change x.1.val x.2.val = 1 := by
    rw [change,div_eq_iff (denom (radius_abs x.1) x.2.property),h]
    ring
  rw [coord,he,mul_one]

lemma isOpposite (x : Annuli) : opposite (coord x) ↔ x.2.val = -1 := by
  constructor
  · intro h
    rcases (fixed_phase x).mp (conj_eq_iff_im.mpr h.1) with h1 | h2
    · have hn := h.2
      rw [positive_phase x h1,ofReal_re] at hn
      exact (not_lt.mpr hn x.1.property.1).elim
    · exact h2
  · intro h
    rw [negative_phase x h]
    exact ⟨by simp,by simpa using x.1.property.1.le⟩

lemma ray_cont : Continuous ray := by unfold ray; fun_prop

lemma ray_mem (t : ℝ) (h : 0 ≤ t) : opposite (ray t) ∧ ‖ray t‖ = t := by
  refine ⟨⟨by simp [ray],by simpa [ray] using h⟩,?_⟩
  rw [ray,norm_neg,norm_real,Real.norm_eq_abs,abs_of_nonneg h]

lemma ray_norm {w : ℂ} (hw : opposite w) : ray ‖w‖ = w := by
  have h := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hw.1)
  have hn : ‖w‖ = -w.re := by
    calc
      ‖w‖ = ‖(w.re:ℂ)‖ := congrArg norm h.symm
      _ = -w.re := by rw [norm_real,Real.norm_eq_abs,abs_of_nonpos hw.2]
  rw [hn,ray,ofReal_neg,neg_neg,h]

lemma open_image : ray '' Set.Ioo 0 1 = oppositeFamily := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have he := ray_mem t ht.1.le
    refine ⟨⟨?_,?_⟩,he.1⟩
    · rw [Metric.mem_ball,dist_zero_right,he.2]
      exact ht.2
    · exact norm_pos_iff.mp (he.2.symm ▸ ht.1)
  · intro h
    exact ⟨‖z‖,radial ⟨z,h.1⟩,ray_norm h.2⟩

lemma closed_image : ray '' Set.Icc 0 1 = closedFamily := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have he := ray_mem t ht.1
    refine ⟨?_,he.1⟩
    rw [fullDisk,Metric.mem_closedBall,dist_zero_right,he.2]
    exact ht.2
  · intro h
    exact ⟨‖z‖,⟨norm_nonneg _,by simpa [fullDisk] using h.1⟩,ray_norm h.2⟩

def intervalEquiv : unitInterval ≃ₜ ↥closedFamily where
  toFun t := ⟨ray t.val,by rw [← closed_image];exact ⟨t.val,t.property,rfl⟩⟩
  invFun w := ⟨‖w.val‖,norm_nonneg _,by simpa [fullDisk] using w.property.1⟩
  left_inv t := Subtype.ext (ray_mem _ t.property.1).2
  right_inv w := Subtype.ext (ray_norm w.property.2)
  continuous_toFun := by apply Continuous.subtype_mk; exact ray_cont.comp continuous_subtype_val
  continuous_invFun := by fun_prop

lemma close_family : closure oppositeFamily = closedFamily := by
  rw [← open_image, ← closed_image]
  apply Subset.antisymm
  · exact closure_minimal (Set.image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image ray_cont).isClosed
  · rw [← closure_Ioo zero_ne_one]
    exact image_closure_subset_closure_image ray_cont

lemma close_disk : closure openDisk = fullDisk := by
  have h0 : (0:ℂ) ∈ closure openDisk := by
    apply closure_mono (show oppositeFamily ⊆ openDisk from fun _ h => h.1)
    rw [close_family]
    simp [closedFamily,fullDisk,opposite]
  unfold fullDisk
  rw [← closure_ball _ one_ne_zero]
  refine Subset.antisymm (closure_mono sdiff_subset) ?_
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  by_cases h : z = 0
  · exact h ▸ h0
  · exact subset_closure ⟨hz,h⟩

lemma cayley_denom (s : ℝ) : 1 - I*s ≠ 0 := by
  intro hn
  have := congrArg Complex.re hn
  simp at this

lemma cayley_norm (s : ℝ) : ‖cayley s‖ = 1 := by
  have hc : 1 + I*s = conj (1 - I*s) := by simp [sub_eq_add_neg]
  rw [cayley,norm_div,hc,RCLike.norm_conj,div_self (norm_ne_zero_iff.mpr (cayley_denom s))]

/-- On the real boundary parameter the angular transformation is a dilation. -/
lemma angle_rule {t : ℝ} (ht : t ∈ Radius) (s : ℝ) :
    change t (cayley s) = cayley ((1+t)/(1-t)*s) := by
  have ha : |t| < 1 := radius_abs ⟨t,ht⟩
  have h := denom ha (cayley_norm s)
  rw [change,div_eq_iff h]
  have hu : (1:ℂ) - (t:ℂ) ≠ 0 := by
    rw [← ofReal_one,← ofReal_sub]
    exact ofReal_ne_zero.mpr (sub_ne_zero.mpr ht.2.ne')
  have he := cayley_denom ((1+t)/(1-t)*s)
  have hs := cayley_denom s
  unfold cayley
  rw [div_mul_eq_mul_div,eq_div_iff he]
  push_cast
  field_simp
  ring

lemma full_fixed (z : ℂ) (hz : z ∈ fullDisk) :
    conj z = z ↔ ∃ t ∈ Icc (-1:ℝ) 1, (t:ℂ) = z := by
  constructor
  · intro h
    have he := conj_eq_iff_re.mp h
    have hn : ‖z‖ ≤ 1 := by simpa [fullDisk] using hz
    rw [← he,norm_real,Real.norm_eq_abs] at hn
    exact ⟨z.re,abs_le.mp hn,he⟩
  · rintro ⟨t,_,rfl⟩
    exact conj_ofReal t

end
end OMA.S_mo_452214

open OMA.S_mo_452214

theorem OMA.solution : type_of% @OMA.S_mo_452214.main := by
  exact ⟨⟨diskEquiv,fun x => ⟨rfl,coord_norm x,coord_conj x,fixed_phase x,
    isOpposite x,negative_phase x⟩⟩,fun _ ht => angle_rule ht,close_disk,
      open_image.symm,close_family,⟨intervalEquiv,fun _ => rfl⟩,full_fixed,noActions⟩
