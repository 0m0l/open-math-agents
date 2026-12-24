import OMAReductions.R_mo_187583_R1

-- Credit: @bigdegenenergy
open Set OMA.S_mo_187583
open scoped ContDiff Manifold Pointwise

private abbrev DualE := E →L[ℝ] ℝ

private noncomputable def unitize (l : DualE) : DualE := ‖l‖⁻¹ • l

private lemma unitize_norm {l : DualE} (h : l ≠ 0) : ‖unitize l‖ = 1 := by
  rw [unitize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private lemma unitize_smooth {l : DualE} (h : l ≠ 0) :
    ContDiffAt ℝ ∞ unitize l := by
  let e := (InnerProductSpace.toDual ℝ E).symm
  have he : e l ≠ 0 := by simpa [e] using h
  have hn : ContDiffAt ℝ ∞ (fun m : DualE => ‖m‖) l := by
    have hc : ContDiffAt ℝ ∞ (fun m : DualE => ‖e m‖) l :=
      (contDiffAt_norm ℝ he).comp l e.toContinuousLinearEquiv.contDiff.contDiffAt
    simpa only [e.norm_map] using hc
  exact (hn.inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id

private lemma mix_pos (t : unitInterval) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - (t : ℝ))*a⁻¹*a + (t : ℝ)*b⁻¹*b := by
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_assoc, inv_mul_cancel₀ hb.ne',
    mul_one, mul_one, sub_add_cancel]
  exact zero_lt_one

private noncomputable def interp (p q : E → DualE) (V : E → E) (w : ℝ × E) : DualE :=
  ((1 - w.1) * (p w.2 (V w.2))⁻¹) • p w.2 +
    (w.1 * (q w.2 (V w.2))⁻¹) • q w.2

private lemma interp_nonzero (p q : E → DualE) (V : E → E) (t : unitInterval) (y : E)
    (hp : 0 < p y (V y)) (hq : 0 < q y (V y)) : interp p q V (t, y) ≠ 0 := by
  intro h
  have hh := congrArg (fun l : DualE => l (V y)) h
  exact (mix_pos t hp hq).ne' (by simpa [interp] using hh)

private lemma interp_smooth {s : Set E} (hs : IsOpen s) {p q : E → DualE} {V : E → E}
    (hp : ContDiffOn ℝ ∞ p s) (hq : ContDiffOn ℝ ∞ q s) (hV : ContDiffOn ℝ ∞ V s)
    (hpos : ∀ y ∈ s, 0 < p y (V y) ∧ 0 < q y (V y)) :
    ContDiffOn ℝ ∞ (interp p q V) ((univ : Set ℝ) ×ˢ s) := by
  have hm : MapsTo (Prod.snd : ℝ × E → E) ((univ : Set ℝ) ×ˢ s) s := fun _ h => h.2
  have hps := hp.comp contDiff_snd.contDiffOn hm
  have hqs := hq.comp contDiff_snd.contDiffOn hm
  have hVs := hV.comp contDiff_snd.contDiffOn hm
  have hi := (hps.clm_apply hVs).inv fun w hw => (hpos w.2 hw.2).1.ne'
  have hj := (hqs.clm_apply hVs).inv fun w hw => (hpos w.2 hw.2).2.ne'
  exact (((contDiff_const.sub contDiff_fst).contDiffOn.mul hi).smul hps).add
    ((contDiff_fst.contDiffOn.mul hj).smul hqs)

private lemma interp_compatible (t : ℝ) (p q p' q' : DualE) (v v' : E) (D : E →L[ℝ] E)
    (c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) (hv : D v = v')
    (hp : ∀ u, p' (D u) = c * p u) (hq : ∀ u, q' (D u) = d * q u) (u : E) :
    (((1-t)*(p' v')⁻¹) • p' + (t*(q' v')⁻¹) • q') (D u) =
      (((1-t)*(p v)⁻¹) • p + (t*(q v)⁻¹) • q) u := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ← hv, hp, hq, mul_inv_rev]
  have cancel (a b v c : ℝ) (hc : c ≠ 0) :
      a * (v⁻¹ * c⁻¹) * (c * b) = a * v⁻¹ * b := by
    calc
      _ = (c⁻¹ * c) * (a * v⁻¹ * b) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]
  rw [cancel _ _ _ _ hc, cancel _ _ _ _ hd]

private lemma unitize_compatible {l l' : DualE} (hl : l ≠ 0) (hl' : l' ≠ 0)
    (D : E →L[ℝ] E) (h : ∀ u, l' (D u) = l u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, unitize l' (D u) = c * unitize l u := by
  refine ⟨‖l‖ / ‖l'‖, div_pos (norm_pos_iff.mpr hl) (norm_pos_iff.mpr hl'), ?_⟩
  intro u
  simp only [unitize, ContinuousLinearMap.smul_apply, smul_eq_mul, h]
  field_simp [norm_ne_zero_iff.mpr hl, norm_ne_zero_iff.mpr hl']

private lemma unitize_pos_smul (l : DualE) {c : ℝ} (hc : 0 < c) (hl : ‖l‖ = 1) :
    unitize (c • l) = l := by
  rw [unitize, norm_smul, Real.norm_of_nonneg hc.le, hl, mul_one, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

-- Restrict the full derivatives on the product to the spatial directions.
private lemma jet_slice {G : ℝ × E → DualE} {S : Set (ℝ × E)} (hS : IsOpen S)
    (hG : ContDiffOn ℝ ∞ G S) {t : ℝ} {y : E} (h : (t, y) ∈ S) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z => G (t, z)) y =
      (iteratedFDerivWithin ℝ k G S (t, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let i := ContinuousLinearMap.inr ℝ ℝ E
  let a : ℝ × E := (t, 0)
  let U := (fun w : ℝ × E => a + w) ⁻¹' S
  let f := fun w : ℝ × E => G (a + w)
  have ha : Continuous (fun w : ℝ × E => a + w) := continuous_const.add continuous_id
  have hU : IsOpen U := hS.preimage ha
  have hf : ContDiffOn ℝ ∞ f U :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hw => hw)
  have hiy : i y ∈ U := by simpa [U, a, i] using h
  have hpre : IsOpen (i ⁻¹' U) := hU.preimage i.continuous
  have hy : y ∈ i ⁻¹' U := hiy
  have hfi : ContDiffOn ℝ ∞ (f ∘ i) (i ⁻¹' U) :=
    hf.comp i.contDiff.contDiffOn (fun _ hw => hw)
  have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hfi' : ContDiffAt ℝ (k : ℕ∞ω) (f ∘ i) y :=
    ((hfi y hy).contDiffAt (hpre.mem_nhds hy)).of_le hk
  have e := i.iteratedFDerivWithin_comp_right hf (hU.uniqueDiffOn) (hpre.uniqueDiffOn)
    hiy (i := k) hk
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hfi' hy] at e
  have htrans : a +ᵥ U = S := by
    ext w
    change (∃ v ∈ U, a + v = w) ↔ w ∈ S
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hw
      have he : a + (w - a) = w := by abel
      exact ⟨w - a, by simpa [U, he] using hw, he⟩
  change _ = (iteratedFDerivWithin ℝ k (fun w => G (a + w)) U (i y)).compContinuousLinearMap _ at e
  rw [iteratedFDerivWithin_comp_add_left, htrans] at e
  simpa [f, a, i, Function.comp_def] using e

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_187583_R1.H1 := by
  intro M _ _ p q V hp hq _ hVs hV hpos
  let G := fun a (w : ℝ × E) => unitize (interp (p a) (q a) (V a) w)
  let K : unitInterval → Conormals M := fun t a y => G a (t, y)
  let A := fun a : M => (univ : Set ℝ) ×ˢ (chartAt E a).target
  let S := fun a => A a ∩ (interp (p a) (q a) (V a)) ⁻¹' ({0}ᶜ : Set DualE)
  have hA (a : M) : IsOpen (A a) := isOpen_univ.prod (chartAt E a).open_target
  have hL (a : M) : ContDiffOn ℝ ∞ (interp (p a) (q a) (V a)) (A a) :=
    interp_smooth (chartAt E a).open_target (hp.1 a) (hq.1 a) (hVs a) (hpos a)
  have hS (a : M) : IsOpen (S a) :=
    (hL a).continuousOn.isOpen_inter_preimage (hA a) isOpen_compl_singleton
  have hne (a : M) (t : unitInterval) (y : E) (hy : y ∈ (chartAt E a).target) :
      interp (p a) (q a) (V a) (t, y) ≠ 0 :=
    interp_nonzero _ _ _ t y (hpos a y hy).1 (hpos a y hy).2
  have hm (a : M) (t : unitInterval) (y : E) (hy : y ∈ (chartAt E a).target) :
      ((t : ℝ), y) ∈ S a := ⟨⟨mem_univ _, hy⟩, by simpa using hne a t y hy⟩
  have hG (a : M) : ContDiffOn ℝ ∞ (G a) (S a) := by
    intro w hw
    have hz : interp (p a) (q a) (V a) w ≠ 0 := by simpa using hw.2
    exact (unitize_smooth hz).comp_contDiffWithinAt w ((hL a w hw.1).mono inter_subset_left)
  refine ⟨K, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a
      exact (hG a).comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
        (fun y hy => hm a t y hy)
    · exact fun a y hy => unitize_norm (hne a t y hy)
    · intro a y hy
      simp [K, G, interp, unitize, hp.2.2.1 a y hy, hq.2.2.1 a y hy]
    · intro a b x hax hbx
      dsimp only
      let D := fderiv ℝ (fun y => chartAt E b ((chartAt E a).symm y)) (chartAt E a x)
      obtain ⟨c, hc, hp'⟩ := hp.2.2.2 a b x hax hbx
      obtain ⟨d, hd, hq'⟩ := hq.2.2.2 a b x hax hbx
      exact unitize_compatible (hne a t _ ((chartAt E a).map_source hax))
        (hne b t _ ((chartAt E b).map_source hbx)) D
        (interp_compatible t _ _ _ _ _ _ D c d hc.ne' hd.ne' (hV a b x hax hbx) hp' hq')
  · intro a k
    let j : unitInterval × E → ℝ × E := fun w => (w.1, w.2)
    let L := ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ E) (F := DualE)
    have hj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hmap : MapsTo j (univ ×ˢ (chartAt E a).target) (S a) :=
      fun w hw => hm a w.1 w.2 hw.2
    have hcont := L.continuous.comp_continuousOn
      (((hG a).continuousOn_iteratedFDerivWithin (m := k)
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl k) (hS a).uniqueDiffOn).comp
        hj.continuousOn hmap)
    refine hcont.congr ?_
    intro w hw
    exact jet_slice (hS a) (hG a) (hmap hw) k
  · funext a y
    by_cases hy : y ∈ (chartAt E a).target
    · simpa [K, G, interp] using
        unitize_pos_smul (p a y) (inv_pos.mpr (hpos a y hy).1) (hp.2.1 a y hy)
    · simp [K, G, interp, unitize, hp.2.2.1 a y hy, hq.2.2.1 a y hy]
  · funext a y
    by_cases hy : y ∈ (chartAt E a).target
    · simpa [K, G, interp] using
        unitize_pos_smul (q a y) (inv_pos.mpr (hpos a y hy).2) (hq.2.1 a y hy)
    · simp [K, G, interp, unitize, hp.2.2.1 a y hy, hq.2.2.1 a y hy]
