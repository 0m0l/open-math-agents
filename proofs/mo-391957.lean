import OMAStatements.S_mo_391957
import Mathlib

namespace MO391957

private abbrev W : Type :=
  { p : ℝ × ℝ // (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 }

private def w0 : W := ⟨(0, 0), Or.inl (by norm_num)⟩

private lemma compact_W : CompactSpace W := by
  refine isCompact_iff_compactSpace.mp ?_
  let S : Set (ℝ × ℝ) := { p | (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 }
  have hclosed : IsClosed S :=
    (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  have hsub : S ⊆ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rintro ⟨x, y⟩ (h | h)
    · refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma connected_W : ConnectedSpace W := by
  refine isConnected_iff_connectedSpace.mp ?_
  let C₁ : Set (ℝ × ℝ) := (fun t : ℝ => (1 - Real.cos t, Real.sin t)) '' Set.univ
  let C₂ : Set (ℝ × ℝ) := (fun t : ℝ => (-1 + Real.cos t, Real.sin t)) '' Set.univ
  have hC₁ : IsConnected C₁ := isConnected_univ.image _ (by fun_prop)
  have hC₂ : IsConnected C₂ := isConnected_univ.image _ (by fun_prop)
  have h01 : ((0 : ℝ), (0 : ℝ)) ∈ C₁ := ⟨0, trivial, by simp⟩
  have h02 : ((0 : ℝ), (0 : ℝ)) ∈ C₂ := ⟨0, trivial, by simp⟩
  have hunion : IsConnected (C₁ ∪ C₂) := hC₁.union ⟨(0, 0), h01, h02⟩ hC₂
  have heq : C₁ ∪ C₂ = { p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 } := by
    ext ⟨x, y⟩
    constructor
    · rintro (⟨t, -, ht⟩ | ⟨t, -, ht⟩)
      · obtain ⟨hx, hy⟩ := Prod.mk.inj ht
        left; rw [← hx, ← hy]; nlinarith [Real.sin_sq_add_cos_sq t]
      · obtain ⟨hx, hy⟩ := Prod.mk.inj ht
        right; rw [← hx, ← hy]; nlinarith [Real.sin_sq_add_cos_sq t]
    · rintro (h | h)
      · left
        have hmem : Complex.mk (1 - x) y ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          have : ‖Complex.mk (1 - x) y‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_mk]; linarith
          nlinarith [norm_nonneg (Complex.mk (1 - x) y)]
        refine ⟨Complex.arg (Complex.mk (1 - x) y), trivial, ?_⟩
        have hnorm : ‖Complex.mk (1 - x) y‖ = 1 := by simpa [Metric.mem_sphere] using hmem
        have hcos := Complex.cos_arg (show Complex.mk (1 - x) y ≠ 0 by
          intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
        have hsin := Complex.sin_arg (Complex.mk (1 - x) y)
        rw [hnorm, div_one] at hcos hsin
        ext <;> simp [hcos, hsin]
      · right
        have hmem : Complex.mk (x + 1) y ∈ Metric.sphere (0 : ℂ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right]
          have : ‖Complex.mk (x + 1) y‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_mk]; linarith
          nlinarith [norm_nonneg (Complex.mk (x + 1) y)]
        refine ⟨Complex.arg (Complex.mk (x + 1) y), trivial, ?_⟩
        have hnorm : ‖Complex.mk (x + 1) y‖ = 1 := by simpa [Metric.mem_sphere] using hmem
        have hcos := Complex.cos_arg (show Complex.mk (x + 1) y ≠ 0 by
          intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm)
        have hsin := Complex.sin_arg (Complex.mk (x + 1) y)
        rw [hnorm, div_one] at hcos hsin
        ext <;> simp [hcos, hsin]
  change IsConnected { p : ℝ × ℝ | (p.1 - 1) ^ 2 + p.2 ^ 2 = 1 ∨ (p.1 + 1) ^ 2 + p.2 ^ 2 = 1 }
  rw [← heq]; exact hunion

private lemma w_right_of_pos {q : W} (hx : 0 < q.1.1) :
    (q.1.1 - 1) ^ 2 + q.1.2 ^ 2 = 1 := by
  rcases q.2 with h | h
  · exact h
  · exfalso; nlinarith

private lemma w_left_of_neg {q : W} (hx : q.1.1 < 0) :
    (q.1.1 + 1) ^ 2 + q.1.2 ^ 2 = 1 := by
  rcases q.2 with h | h
  · exfalso; nlinarith
  · exact h

private lemma w_eq_w0_of_x_zero {q : W} (hx : q.1.1 = 0) : q = w0 := by
  apply Subtype.ext; apply Prod.ext hx
  simp only [w0]; rcases q.2 with h | h <;> (rw [hx] at h; nlinarith)

private lemma w_eq_w0_of_y_zero_small {q : W} (hy : q.1.2 = 0) (hr : q.1.1 ^ 2 < 1) :
    q = w0 := by
  apply Subtype.ext; apply Prod.ext _ hy
  simp only [w0]; rcases q.2 with h | h <;> (rw [hy] at h; nlinarith)

private lemma contractible_wedge_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContractibleSpace { q : W // q.1.1 ^ 2 + q.1.2 ^ 2 < r ^ 2 } := by
  let V := { q : W // q.1.1 ^ 2 + q.1.2 ^ 2 < r ^ 2 }
  let base : V := ⟨w0, by simp [w0]; positivity⟩
  have hcoord : ∀ q : V,
      0 ≤ 1 - q.1.1.2 ^ 2 ∧
      (0 ≤ q.1.1.1 → q.1.1.1 = 1 - Real.sqrt (1 - q.1.1.2 ^ 2)) ∧
      (q.1.1.1 ≤ 0 → q.1.1.1 = -1 + Real.sqrt (1 - q.1.1.2 ^ 2)) := by
    intro q
    have hq_sq : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 < r ^ 2 := q.2
    have hy2 : q.1.1.2 ^ 2 < 1 := by nlinarith
    refine ⟨by linarith, ?_, ?_⟩
    · intro hx
      have hcirc : (q.1.1.1 - 1) ^ 2 + q.1.1.2 ^ 2 = 1 := by
        rcases eq_or_lt_of_le hx with h0 | hp
        · have hw := w_eq_w0_of_x_zero h0.symm; simp [hw, w0]
        · exact w_right_of_pos hp
      have h1mx : 0 ≤ 1 - q.1.1.1 := by nlinarith
      have hsq : (1 - q.1.1.1) ^ 2 = 1 - q.1.1.2 ^ 2 := by linarith
      have : Real.sqrt (1 - q.1.1.2 ^ 2) = 1 - q.1.1.1 := by
        rw [← hsq, Real.sqrt_sq h1mx]
      linarith
    · intro hx
      have hcirc : (q.1.1.1 + 1) ^ 2 + q.1.1.2 ^ 2 = 1 := by
        rcases eq_or_lt_of_le hx with h0 | hn
        · have hw := w_eq_w0_of_x_zero h0; simp [hw, w0]
        · exact w_left_of_neg hn
      have h1px : 0 ≤ 1 + q.1.1.1 := by nlinarith
      have hsq : (1 + q.1.1.1) ^ 2 = 1 - q.1.1.2 ^ 2 := by linarith
      have : Real.sqrt (1 - q.1.1.2 ^ 2) = 1 + q.1.1.1 := by
        rw [← hsq, Real.sqrt_sq h1px]
      linarith
  let hfun : unitInterval × V → ℝ × ℝ := fun ⟨t, q⟩ =>
    let y := (t : ℝ) * q.1.1.2
    let x := if 0 ≤ q.1.1.1 then 1 - Real.sqrt (1 - y ^ 2) else -1 + Real.sqrt (1 - y ^ 2)
    (x, y)
  have hmemW : ∀ p : unitInterval × V,
      (hfun p).1 ^ 2 - 2 * (hfun p).1 + (hfun p).2 ^ 2 = 0 ∨
      (hfun p).1 ^ 2 + 2 * (hfun p).1 + (hfun p).2 ^ 2 = 0 := by
    rintro ⟨t, q⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hq_sq : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 < r ^ 2 := q.2
    have hty2 : ((t : ℝ) * q.1.1.2) ^ 2 ≤ 1 := by
      have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsr : Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ^ 2 = 1 - ((t : ℝ) * q.1.1.2) ^ 2 :=
      Real.sq_sqrt (by linarith)
    by_cases hx : 0 ≤ q.1.1.1
    · left; simp only [hfun, if_pos hx]; nlinarith
    · right; simp only [hfun, if_neg hx]; nlinarith
  have hmemV : ∀ p : unitInterval × V,
      ((hfun p).1 - 1) ^ 2 + (hfun p).2 ^ 2 = 1 ∨
      ((hfun p).1 + 1) ^ 2 + (hfun p).2 ^ 2 = 1 := by
    intro p; rcases hmemW p with h | h
    · left; linarith
    · right; linarith
  have hball : ∀ p : unitInterval × V, (hfun p).1 ^ 2 + (hfun p).2 ^ 2 < r ^ 2 := by
    rintro ⟨t, q⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hq_sq : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 < r ^ 2 := q.2
    have hty : ((t : ℝ) * q.1.1.2) ^ 2 ≤ q.1.1.2 ^ 2 := by
      have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hsq_le : Real.sqrt (1 - q.1.1.2 ^ 2) ≤ Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsr_le : 1 - Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ≤ 1 - Real.sqrt (1 - q.1.1.2 ^ 2) :=
      by linarith
    have hc := hcoord q
    by_cases hx : 0 ≤ q.1.1.1
    · have h1 := hc.2.1 hx
      have h2 : (hfun (t, q)).1 ^ 2 + (hfun (t, q)).2 ^ 2 = 2 * (hfun (t, q)).1 := by
        rcases hmemW (t, q) with hm | hm
        · linarith
        · simp only [hfun, if_pos hx] at hm ⊢
          have hle1 : Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ≤ 1 :=
            Real.sqrt_le_one.mpr (by linarith [sq_nonneg ((t : ℝ) * q.1.1.2)])
          have hnn : 0 ≤ 1 - Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) := by linarith
          have hty2 : ((t : ℝ) * q.1.1.2) ^ 2 ≤ 1 := by
            have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
            nlinarith
          have hsr : Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ^ 2 = 1 - ((t : ℝ) * q.1.1.2) ^ 2 :=
            Real.sq_sqrt (by linarith)
          nlinarith
      have hqcirc : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 2 * q.1.1.1 := by
        rcases eq_or_lt_of_le hx with h0 | hp
        · have hw := w_eq_w0_of_x_zero h0.symm; simp [hw, w0]
        · linarith [w_right_of_pos hp]
      have hx' : (hfun (t, q)).1 = 1 - Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) := by
        simp [hfun, hx]
      linarith
    · have h1 := hc.2.2 (le_of_not_ge hx)
      have hx' : (hfun (t, q)).1 = -1 + Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) := by
        simp [hfun, hx]
      have hneg_x : (hfun (t, q)).1 ≤ 0 := by
        rw [hx']
        have hle1 : Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ≤ 1 :=
          Real.sqrt_le_one.mpr (by linarith [sq_nonneg ((t : ℝ) * q.1.1.2)])
        linarith
      have h2 : (hfun (t, q)).1 ^ 2 + (hfun (t, q)).2 ^ 2 = -2 * (hfun (t, q)).1 := by
        have hty2 : ((t : ℝ) * q.1.1.2) ^ 2 ≤ 1 := by
          have : (t : ℝ) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have hsr : Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2) ^ 2 = 1 - ((t : ℝ) * q.1.1.2) ^ 2 :=
          Real.sq_sqrt (by linarith)
        simp only [hfun, if_neg hx]; nlinarith
      have hqcirc : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = -2 * q.1.1.1 := by
        linarith [w_left_of_neg (lt_of_not_ge hx)]
      linarith
  have hcont : Continuous hfun := by
    let fPos : unitInterval × V → ℝ × ℝ := fun ⟨t, q⟩ =>
      (1 - Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2), (t : ℝ) * q.1.1.2)
    let fNeg : unitInterval × V → ℝ × ℝ := fun ⟨t, q⟩ =>
      (-1 + Real.sqrt (1 - ((t : ℝ) * q.1.1.2) ^ 2), (t : ℝ) * q.1.1.2)
    have hct : Continuous (fun p : unitInterval × V => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hcy : Continuous (fun p : unitInterval × V => p.2.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hcx : Continuous (fun p : unitInterval × V => p.2.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hcs : Continuous (fun p : unitInterval × V =>
        Real.sqrt (1 - ((p.1 : ℝ) * p.2.1.1.2) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub ((hct.mul hcy).pow 2))
    have hfp : Continuous fPos := (continuous_const.sub hcs).prodMk (hct.mul hcy)
    have hfn : Continuous fNeg := (continuous_const.add hcs).prodMk (hct.mul hcy)
    have heq_f : hfun = fun p => if 0 ≤ p.2.1.1.1 then fPos p else fNeg p := by
      ext ⟨t, q⟩ <;> by_cases h : 0 ≤ q.1.1.1 <;> simp [hfun, fPos, fNeg, h]
    rw [heq_f]
    refine Continuous.if_le hfp hfn continuous_const hcx ?_
    rintro ⟨t, q⟩ h0
    have hw := w_eq_w0_of_x_zero h0.symm
    have hy0 : q.1.1.2 = 0 := by
      have := congrArg (fun x : W => x.1.2) hw
      simpa [w0] using this
    simp [fPos, fNeg, hy0]
  let Hfun : unitInterval × V → V := fun p => ⟨⟨hfun p, hmemV p⟩, hball p⟩
  have hHcont : Continuous Hfun := (hcont.subtype_mk _).subtype_mk _
  let H : ContinuousMap.Homotopy (ContinuousMap.const V base) (ContinuousMap.id V) :=
    { toFun := Hfun
      continuous_toFun := hHcont
      map_zero_left := fun q => by
        apply Subtype.ext; apply Subtype.ext
        by_cases hx : 0 ≤ q.1.1.1 <;> simp [Hfun, hfun, base, w0, hx]
      map_one_left := fun q => by
        apply Subtype.ext; apply Subtype.ext
        have hc := hcoord q
        apply Prod.ext
        · by_cases hx : 0 ≤ q.1.1.1
          · simp [Hfun, hfun, hx]; exact (hc.2.1 hx).symm
          · simp [Hfun, hfun, hx]; exact (hc.2.2 (le_of_not_ge hx)).symm
        · simp [Hfun, hfun] }
  exact ⟨⟨{ toFun := ContinuousMap.const V ()
            invFun := ContinuousMap.const Unit base
            left_inv := ⟨H⟩
            right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Unit)⟩ }⟩⟩

set_option maxHeartbeats 800000 in
private lemma contractible_circle_ball {c : ℝ} (hc : c = 1 ∨ c = -1) {w : W}
    (hw_c : (w.1.1 - c) ^ 2 + w.1.2 ^ 2 = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsingle : ∀ q : W, (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 →
      (q.1.1 - c) ^ 2 + q.1.2 ^ 2 = 1) :
    ContractibleSpace { q : W // (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 } := by
  let V := { q : W // (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 }
  let base : V := ⟨w, by simp; positivity⟩
  let wx := w.1.1 - c
  let wy := w.1.2
  have hwnorm : wx ^ 2 + wy ^ 2 = 1 := hw_c
  let pfun : unitInterval × V → ℝ × ℝ := fun ⟨t, q⟩ =>
    ((1 - (t : ℝ)) * wx + (t : ℝ) * (q.1.1.1 - c),
     (1 - (t : ℝ)) * wy + (t : ℝ) * q.1.1.2)
  let nrm : unitInterval × V → ℝ := fun p => Real.sqrt ((pfun p).1 ^ 2 + (pfun p).2 ^ 2)
  have hdot : ∀ q : V, 1 / 2 < wx * (q.1.1.1 - c) + wy * q.1.1.2 := by
    intro q
    have hq_c : (q.1.1.1 - c) ^ 2 + q.1.1.2 ^ 2 = 1 := hsingle q.1 q.2
    have hdist : (q.1.1.1 - w.1.1) ^ 2 + (q.1.1.2 - w.1.2) ^ 2 < r ^ 2 := q.2
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hid : (q.1.1.1 - w.1.1) ^ 2 + (q.1.1.2 - w.1.2) ^ 2 =
        2 - 2 * (wx * (q.1.1.1 - c) + wy * q.1.1.2) := by
      simp only [wx, wy]; linear_combination hq_c + hwnorm
    linarith
  have hnrm_pos : ∀ p : unitInterval × V, 0 < nrm p := by
    rintro ⟨t, q⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hd := hdot q
    have hdp : 1 / 2 < (pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy := by
      have heq : (pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy =
          (1 - (t : ℝ)) + (t : ℝ) * (wx * (q.1.1.1 - c) + wy * q.1.1.2) := by
        simp only [pfun]; linear_combination (1 - (t : ℝ)) * hwnorm
      rw [heq]
      have h1 : (t : ℝ) * (1 / 2) ≤ (t : ℝ) * (wx * (q.1.1.1 - c) + wy * q.1.1.2) :=
        mul_le_mul_of_nonneg_left hd.le ht0
      by_cases ht_z : (t : ℝ) = 0
      · simp [ht_z]; norm_num
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_z)
        have h1' : (t : ℝ) * (1 / 2) < (t : ℝ) * (wx * (q.1.1.1 - c) + wy * q.1.1.2) :=
          mul_lt_mul_of_pos_left hd htp
        linarith
    have hsq_pos : 0 < (pfun (t, q)).1 ^ 2 + (pfun (t, q)).2 ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : (pfun (t, q)).1 = 0 := by nlinarith
      have h2 : (pfun (t, q)).2 = 0 := by nlinarith
      rw [h1, h2] at hdp; norm_num at hdp
    exact Real.sqrt_pos.mpr hsq_pos
  let hfun : unitInterval × V → ℝ × ℝ := fun p =>
    (c + (pfun p).1 / nrm p, (pfun p).2 / nrm p)
  have hmemW : ∀ p : unitInterval × V,
      ((hfun p).1 - 1) ^ 2 + (hfun p).2 ^ 2 = 1 ∨
      ((hfun p).1 + 1) ^ 2 + (hfun p).2 ^ 2 = 1 := by
    intro p
    have hp : nrm p ≠ 0 := (hnrm_pos p).ne'
    have hsq : nrm p ^ 2 = (pfun p).1 ^ 2 + (pfun p).2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hcirc : ((hfun p).1 - c) ^ 2 + (hfun p).2 ^ 2 = 1 := by
      change ((c + (pfun p).1 / nrm p) - c) ^ 2 + ((pfun p).2 / nrm p) ^ 2 = 1
      have : ((pfun p).1 / nrm p) ^ 2 + ((pfun p).2 / nrm p) ^ 2 =
          ((pfun p).1 ^ 2 + (pfun p).2 ^ 2) / nrm p ^ 2 := by ring
      rw [show (c + (pfun p).1 / nrm p) - c = (pfun p).1 / nrm p by ring, this, ← hsq,
        div_self (pow_ne_zero 2 hp)]
    rcases hc with rfl | rfl
    · left; exact hcirc
    · right; simpa [sub_neg_eq_add] using hcirc
  have hball : ∀ p : unitInterval × V,
      ((hfun p).1 - w.1.1) ^ 2 + ((hfun p).2 - w.1.2) ^ 2 < r ^ 2 := by
    rintro ⟨t, q⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hq_c : (q.1.1.1 - c) ^ 2 + q.1.1.2 ^ 2 = 1 := hsingle q.1 q.2
    set d := wx * (q.1.1.1 - c) + wy * q.1.1.2
    have hd_gt : 1 / 2 < d := hdot q
    have hd_le : d ≤ 1 := by
      have : 0 ≤ (q.1.1.1 - w.1.1) ^ 2 + (q.1.1.2 - w.1.2) ^ 2 := by positivity
      have hid : (q.1.1.1 - w.1.1) ^ 2 + (q.1.1.2 - w.1.2) ^ 2 = 2 - 2 * d := by
        simp only [d, wx, wy]; linear_combination hq_c + hwnorm
      linarith
    have hdist : 2 - 2 * d < r ^ 2 := by
      have : (q.1.1.1 - w.1.1) ^ 2 + (q.1.1.2 - w.1.2) ^ 2 = 2 - 2 * d := by
        simp only [d, wx, wy]; linear_combination hq_c + hwnorm
      linarith [q.2]
    have hnp := hnrm_pos (t, q)
    have hnsq : nrm (t, q) ^ 2 = (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (t : ℝ) * (1 - (t : ℝ)) * d := by
      rw [Real.sq_sqrt (by positivity)]
      simp only [pfun, d]
      linear_combination (1 - (t : ℝ)) ^ 2 * hwnorm + (t : ℝ) ^ 2 * hq_c
    have hdotp : (pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy = (1 - (t : ℝ)) + (t : ℝ) * d := by
      simp only [pfun, d]; linear_combination (1 - (t : ℝ)) * hwnorm
    have hineq_sq : (d * nrm (t, q)) ^ 2 ≤ ((1 - (t : ℝ)) + (t : ℝ) * d) ^ 2 := by
      have hdiff : ((1 - (t : ℝ)) + (t : ℝ) * d) ^ 2 - (d * nrm (t, q)) ^ 2 =
          (1 - (t : ℝ)) * (1 - d ^ 2) * ((1 - (t : ℝ)) + 2 * (t : ℝ) * d) := by
        rw [mul_pow, hnsq]; ring
      have h1 : 0 ≤ 1 - (t : ℝ) := by linarith
      have h2 : 0 ≤ 1 - d ^ 2 := by
        have : 0 ≤ (1 - d) * (1 + d) := mul_nonneg (by linarith) (by linarith)
        linarith
      have h3 : 0 ≤ (1 - (t : ℝ)) + 2 * (t : ℝ) * d := by
        have : 0 ≤ 2 * (t : ℝ) * d := mul_nonneg (by linarith) (by linarith)
        linarith
      have hnn : 0 ≤ (1 - (t : ℝ)) * (1 - d ^ 2) * ((1 - (t : ℝ)) + 2 * (t : ℝ) * d) :=
        mul_nonneg (mul_nonneg h1 h2) h3
      linarith
    have hd_nrm : d * nrm (t, q) ≤ (1 - (t : ℝ)) + (t : ℝ) * d := by
      have hpos : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * d := by
        have : 0 ≤ (t : ℝ) * d := mul_nonneg ht0 (by linarith)
        linarith
      have hdn : 0 ≤ d * nrm (t, q) := mul_nonneg (by linarith) hnp.le
      nlinarith [sq_nonneg (((1 - (t : ℝ)) + (t : ℝ) * d) - d * nrm (t, q))]
    have hratio : d ≤ ((pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy) / nrm (t, q) := by
      rw [hdotp, le_div_iff₀ hnp]; exact hd_nrm
    have hcirc : ((hfun (t, q)).1 - c) ^ 2 + (hfun (t, q)).2 ^ 2 = 1 := by
      have hp := hnp.ne'
      have hsq : nrm (t, q) ^ 2 = (pfun (t, q)).1 ^ 2 + (pfun (t, q)).2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      change ((c + (pfun (t, q)).1 / nrm (t, q)) - c) ^ 2 +
        ((pfun (t, q)).2 / nrm (t, q)) ^ 2 = 1
      have : ((pfun (t, q)).1 / nrm (t, q)) ^ 2 + ((pfun (t, q)).2 / nrm (t, q)) ^ 2 =
          ((pfun (t, q)).1 ^ 2 + (pfun (t, q)).2 ^ 2) / nrm (t, q) ^ 2 := by ring
      rw [show (c + (pfun (t, q)).1 / nrm (t, q)) - c = (pfun (t, q)).1 / nrm (t, q) by ring,
        this, ← hsq, div_self (pow_ne_zero 2 hp)]
    have hnorm_eq : ((hfun (t, q)).1 - w.1.1) ^ 2 + ((hfun (t, q)).2 - w.1.2) ^ 2 =
        2 - 2 * (((pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy) / nrm (t, q)) := by
      have : ((hfun (t, q)).1 - c) * wx + (hfun (t, q)).2 * wy =
          ((pfun (t, q)).1 * wx + (pfun (t, q)).2 * wy) / nrm (t, q) := by
        change ((c + (pfun (t, q)).1 / nrm (t, q)) - c) * wx +
          ((pfun (t, q)).2 / nrm (t, q)) * wy = _
        ring
      have : ((hfun (t, q)).1 - w.1.1) ^ 2 + ((hfun (t, q)).2 - w.1.2) ^ 2 =
          (((hfun (t, q)).1 - c) ^ 2 + (hfun (t, q)).2 ^ 2) + (wx ^ 2 + wy ^ 2) -
          2 * (((hfun (t, q)).1 - c) * wx + (hfun (t, q)).2 * wy) := by
        simp only [wx, wy]; ring
      linarith
    linarith
  have hct : Continuous (fun p : unitInterval × V => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hcx : Continuous (fun p : unitInterval × V => p.2.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcy : Continuous (fun p : unitInterval × V => p.2.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have h1mt : Continuous (fun p : unitInterval × V => 1 - (p.1 : ℝ)) :=
    continuous_const.sub hct
  have hcont_p : Continuous pfun :=
    ((h1mt.mul continuous_const).add (hct.mul (hcx.sub continuous_const))).prodMk
      ((h1mt.mul continuous_const).add (hct.mul hcy))
  have hcont_n : Continuous nrm :=
    Real.continuous_sqrt.comp
      (((continuous_fst.comp hcont_p).pow 2).add ((continuous_snd.comp hcont_p).pow 2))
  have hcont : Continuous hfun :=
    (continuous_const.add ((continuous_fst.comp hcont_p).div hcont_n fun p => (hnrm_pos p).ne')).prodMk
      ((continuous_snd.comp hcont_p).div hcont_n fun p => (hnrm_pos p).ne')
  let Hfun : unitInterval × V → V := fun p => ⟨⟨hfun p, hmemW p⟩, hball p⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.const V base) (ContinuousMap.id V) :=
    { toFun := Hfun
      continuous_toFun := (hcont.subtype_mk _).subtype_mk _
      map_zero_left := fun q => by
        have hn0 : nrm (0, q) = 1 := by
          dsimp only [nrm, pfun]
          have : ((1 - (0 : ℝ)) * wx + (0 : ℝ) * (q.1.1.1 - c)) ^ 2 +
              ((1 - (0 : ℝ)) * wy + (0 : ℝ) * q.1.1.2) ^ 2 = 1 := by
            simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hwnorm
          change Real.sqrt _ = 1
          rw [show ((1 - ((0 : unitInterval) : ℝ)) * wx + ((0 : unitInterval) : ℝ) * (q.1.1.1 - c)) ^ 2 +
            ((1 - ((0 : unitInterval) : ℝ)) * wy + ((0 : unitInterval) : ℝ) * q.1.1.2) ^ 2 = 1 from this,
            Real.sqrt_one]
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · change c + ((1 - ((0 : unitInterval) : ℝ)) * wx + ((0 : unitInterval) : ℝ) * (q.1.1.1 - c)) / nrm (0, q) = w.1.1
          rw [hn0]; simp [wx]
        · change ((1 - ((0 : unitInterval) : ℝ)) * wy + ((0 : unitInterval) : ℝ) * q.1.1.2) / nrm (0, q) = w.1.2
          rw [hn0]; simp [wy]
      map_one_left := fun q => by
        have hq_c : (q.1.1.1 - c) ^ 2 + q.1.1.2 ^ 2 = 1 := hsingle q.1 q.2
        have hn1 : nrm (1, q) = 1 := by
          dsimp only [nrm, pfun]
          change Real.sqrt _ = 1
          rw [show ((1 - ((1 : unitInterval) : ℝ)) * wx + ((1 : unitInterval) : ℝ) * (q.1.1.1 - c)) ^ 2 +
            ((1 - ((1 : unitInterval) : ℝ)) * wy + ((1 : unitInterval) : ℝ) * q.1.1.2) ^ 2 = 1 by
            simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; exact hq_c,
            Real.sqrt_one]
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · change c + ((1 - ((1 : unitInterval) : ℝ)) * wx + ((1 : unitInterval) : ℝ) * (q.1.1.1 - c)) / nrm (1, q) = q.1.1.1
          rw [hn1]; simp
        · change ((1 - ((1 : unitInterval) : ℝ)) * wy + ((1 : unitInterval) : ℝ) * q.1.1.2) / nrm (1, q) = q.1.1.2
          rw [hn1]; simp }
  exact ⟨⟨{ toFun := ContinuousMap.const V ()
            invFun := ContinuousMap.const Unit base
            left_inv := ⟨H⟩
            right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Unit)⟩ }⟩⟩

private lemma locally_contractible_W :
    ∀ (w : W) (U : Set W), IsOpen U → w ∈ U →
      ∃ V : Set W, IsOpen V ∧ w ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  intro w U hU hw
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU w hw
  have hsub_eucl : ∀ r : ℝ, 0 < r → r ≤ ε →
      { q : W | (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 } ⊆ U := by
    intro r hr hre q hq
    apply hballU
    have hq_sq : (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 := hq
    have hr_sq : r ^ 2 ≤ ε ^ 2 := by nlinarith
    have h1 : |q.1.1 - w.1.1| < ε := by
      have : (q.1.1 - w.1.1) ^ 2 < ε ^ 2 := by linarith [sq_nonneg (q.1.2 - w.1.2)]
      nlinarith [sq_abs (q.1.1 - w.1.1), abs_nonneg (q.1.1 - w.1.1)]
    have h2 : |q.1.2 - w.1.2| < ε := by
      have : (q.1.2 - w.1.2) ^ 2 < ε ^ 2 := by linarith [sq_nonneg (q.1.1 - w.1.1)]
      nlinarith [sq_abs (q.1.2 - w.1.2), abs_nonneg (q.1.2 - w.1.2)]
    rw [Metric.mem_ball]
    change max |q.1.1 - w.1.1| |q.1.2 - w.1.2| < ε
    exact max_lt h1 h2
  by_cases h0 : w = w0
  · subst h0
    let r := min ε (1 / 2)
    have hr0 : 0 < r := lt_min hε (by norm_num)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let V : Set W := { q : W | q.1.1 ^ 2 + q.1.2 ^ 2 < r ^ 2 }
    refine ⟨V, isOpen_lt (by fun_prop) continuous_const, ?_, ?_, contractible_wedge_ball hr0 hr1⟩
    · simp [V, w0]; positivity
    · simpa [V, w0] using hsub_eucl r hr0 (min_le_left _ _)
  · have hxne : w.1.1 ≠ 0 := fun hx => h0 (w_eq_w0_of_x_zero hx)
    rcases lt_or_gt_of_ne hxne with hneg | hpos
    · let r := min ε (min (-w.1.1 / 2) (1 / 2))
      have hr0 : 0 < r := lt_min hε (lt_min (by linarith) (by norm_num))
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      have hre : r ≤ ε := min_le_left _ _
      have hrw : r ≤ -w.1.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      let V : Set W := { q : W | (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 }
      refine ⟨V, isOpen_lt (by fun_prop) continuous_const, by simp [V]; positivity,
        hsub_eucl r hr0 hre, ?_⟩
      exact contractible_circle_ball (Or.inr rfl) (by linarith [w_left_of_neg hneg]) hr0 hr1
        fun q hq => by
          have hqn : q.1.1 < 0 := by
            have h1 : (q.1.1 - w.1.1) ^ 2 < r ^ 2 := by linarith [sq_nonneg (q.1.2 - w.1.2)]
            have h2 : |q.1.1 - w.1.1| < r := by
              nlinarith [sq_abs (q.1.1 - w.1.1), abs_nonneg (q.1.1 - w.1.1)]
            linarith [(abs_lt.mp h2).2]
          simpa [sub_neg_eq_add] using w_left_of_neg hqn
    · let r := min ε (min (w.1.1 / 2) (1 / 2))
      have hr0 : 0 < r := lt_min hε (lt_min (by linarith) (by norm_num))
      have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      have hre : r ≤ ε := min_le_left _ _
      have hrw : r ≤ w.1.1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      let V : Set W := { q : W | (q.1.1 - w.1.1) ^ 2 + (q.1.2 - w.1.2) ^ 2 < r ^ 2 }
      refine ⟨V, isOpen_lt (by fun_prop) continuous_const, by simp [V]; positivity,
        hsub_eucl r hr0 hre, ?_⟩
      exact contractible_circle_ball (Or.inl rfl) (w_right_of_pos hpos) hr0 hr1
        fun q hq => w_right_of_pos (by
          have h1 : (q.1.1 - w.1.1) ^ 2 < r ^ 2 := by linarith [sq_nonneg (q.1.2 - w.1.2)]
          have h2 : |q.1.1 - w.1.1| < r := by
            nlinarith [sq_abs (q.1.1 - w.1.1), abs_nonneg (q.1.1 - w.1.1)]
          linarith [(abs_lt.mp h2).1])

private lemma not_locally_euclidean_W :
    ¬ ∃ n : ℕ, ∀ w : W, ∃ U : Set W, IsOpen U ∧ w ∈ U ∧
      Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)) := by
  rintro ⟨n, hloc⟩
  obtain ⟨U, hU, hw0, ⟨e⟩⟩ := hloc w0
  let c : EuclideanSpace ℝ (Fin n) := e ⟨w0, hw0⟩
  obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.mp hU w0 hw0
  let r := min ρ (1 / 2)
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  -- Pick open ball B around c inside e '' (U ∩ ball w0 r)
  let Vset : Set U := { u : U | u.1.1.1 ^ 2 + u.1.1.2 ^ 2 < r ^ 2 }
  have hVopen : IsOpen Vset := isOpen_lt (by fun_prop) continuous_const
  have hw0V : (⟨w0, hw0⟩ : U) ∈ Vset := by simp [Vset, w0]; positivity
  have hBVopen : IsOpen (e '' Vset) := e.isOpenMap Vset hVopen
  obtain ⟨δ, hδ, hBsub⟩ := Metric.isOpen_iff.mp hBVopen c ⟨⟨w0, hw0⟩, hw0V, rfl⟩
  -- Pull back B to an open neighborhood U' of w0 inside Vset
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball c δ
  let U' : Set W := { q : W | ∃ hq : q ∈ U, e ⟨q, hq⟩ ∈ B }
  have hU'open : IsOpen U' := by
    have : IsOpen (e.symm '' B) := e.symm.isOpenMap B Metric.isOpen_ball
    have heq : U' = Subtype.val '' (e.symm '' B) := by
      ext q; constructor
      · rintro ⟨hq, hB⟩; exact ⟨⟨q, hq⟩, ⟨e ⟨q, hq⟩, hB, e.symm_apply_apply _⟩, rfl⟩
      · rintro ⟨⟨q', hq'⟩, ⟨y, hy, hyEq⟩, rfl⟩
        refine ⟨hq', ?_⟩
        have : e ⟨q', hq'⟩ = y := by rw [← hyEq]; exact e.apply_symm_apply y
        simpa [this] using hy
    rw [heq]
    exact hU.isOpenEmbedding_subtypeVal.isOpenMap _ this
  have hw0U' : w0 ∈ U' := ⟨hw0, Metric.mem_ball_self hδ⟩
  obtain ⟨η, hη, hηU'⟩ := Metric.isOpen_iff.mp hU'open w0 hw0U'
  have hU'subV : ∀ q ∈ U', q.1.1 ^ 2 + q.1.2 ^ 2 < r ^ 2 := by
    rintro q ⟨hq, hqB⟩
    obtain ⟨u, huV, huEq⟩ := hBsub hqB
    have : u = ⟨q, hq⟩ := e.injective huEq
    rw [this] at huV
    exact huV
  -- Construct 4 points in U' lying in the 4 open quadrants
  let t : ℝ := min (η / 2) (1 / 2)
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htη : t < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let s : ℝ := 1 - Real.sqrt (1 - t ^ 2)
  have hs_pos : 0 < s := by
    have : Real.sqrt (1 - t ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith
    linarith
  have hs_lt : s < t := by
    have h1 : 1 - t < Real.sqrt (1 - t ^ 2) := by
      rw [Real.lt_sqrt (by linarith)]; nlinarith
    linarith
  have hcirc_p : ∀ sx sy : ℝ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
      ((sx * s) - 1) ^ 2 + (sy * t) ^ 2 = 1 ∨ ((sx * s) + 1) ^ 2 + (sy * t) ^ 2 = 1 := by
    intro sx sy hsx hsy
    have hsr : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
    · left; simp only [s]; nlinarith
    · left; simp only [s]; nlinarith
    · right; simp only [s]; nlinarith
    · right; simp only [s]; nlinarith
  let mkPt : ∀ sx sy : ℝ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) → W :=
    fun sx sy hsx hsy => ⟨(sx * s, sy * t), hcirc_p sx sy hsx hsy⟩
  have hmkU' : ∀ sx sy hsx hsy, mkPt sx sy hsx hsy ∈ U' := by
    intro sx sy hsx hsy
    apply hηU'
    rw [Metric.mem_ball]
    change max |sx * s - 0| |sy * t - 0| < η
    rw [sub_zero, sub_zero, max_lt_iff]
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
      simp [abs_of_pos hs_pos, abs_of_pos ht0] <;> constructor <;> linarith
  let p₁ : W := mkPt 1 1 (Or.inl rfl) (Or.inl rfl)
  let p₂ : W := mkPt 1 (-1) (Or.inl rfl) (Or.inr rfl)
  let p₃ : W := mkPt (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hp₁U' : p₁ ∈ U' := hmkU' 1 1 (Or.inl rfl) (Or.inl rfl)
  have hp₂U' : p₂ ∈ U' := hmkU' 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hp₃U' : p₃ ∈ U' := hmkU' (-1) 1 (Or.inr rfl) (Or.inl rfl)
  -- The 4 pairwise disjoint open quadrant sets cover U' \ {w0}
  let Q₁ : Set W := { q | 0 < q.1.1 ∧ 0 < q.1.2 }
  let Q₂ : Set W := { q | 0 < q.1.1 ∧ q.1.2 < 0 }
  let Q₃ : Set W := { q | q.1.1 < 0 ∧ 0 < q.1.2 }
  let Q₄ : Set W := { q | q.1.1 < 0 ∧ q.1.2 < 0 }
  have hcxW : Continuous (fun q : W => q.1.1) := continuous_fst.comp continuous_subtype_val
  have hcyW : Continuous (fun q : W => q.1.2) := continuous_snd.comp continuous_subtype_val
  have hQopen : IsOpen Q₁ ∧ IsOpen Q₂ ∧ IsOpen Q₃ ∧ IsOpen Q₄ :=
    ⟨(isOpen_lt continuous_const hcxW).inter (isOpen_lt continuous_const hcyW),
     (isOpen_lt continuous_const hcxW).inter (isOpen_lt hcyW continuous_const),
     (isOpen_lt hcxW continuous_const).inter (isOpen_lt continuous_const hcyW),
     (isOpen_lt hcxW continuous_const).inter (isOpen_lt hcyW continuous_const)⟩
  have hcover : ∀ q ∈ U', q ≠ w0 → q ∈ Q₁ ∨ q ∈ Q₂ ∨ q ∈ Q₃ ∨ q ∈ Q₄ := by
    intro q hq hne
    have hxne : q.1.1 ≠ 0 := fun hx => hne (w_eq_w0_of_x_zero hx)
    have hsq : q.1.1 ^ 2 < 1 := by
      have := hU'subV q hq; nlinarith
    have hyne : q.1.2 ≠ 0 := fun hy => hne (w_eq_w0_of_y_zero_small hy hsq)
    rcases lt_or_gt_of_ne hxne with hx | hx <;> rcases lt_or_gt_of_ne hyne with hy | hy
    · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inl ⟨hx, hy⟩
  have no_conn_pair : ∀ (S : Set W), IsPreconnected S → S ⊆ U' → w0 ∉ S →
      ∀ (A : Set W), IsOpen A →
      ((A = Q₁ ∧ (S ∩ Q₁).Nonempty ∧ (S ∩ (Q₂ ∪ Q₃ ∪ Q₄)).Nonempty) ∨
       (A = Q₂ ∧ (S ∩ Q₂).Nonempty ∧ (S ∩ (Q₁ ∪ Q₃ ∪ Q₄)).Nonempty)) → False := by
    intro S hSc hSU hwS A _ hcase
    rcases hcase with ⟨_, ⟨a, haS, haQ⟩, ⟨b, hbS, hbQ⟩⟩ | ⟨_, ⟨a, haS, haQ⟩, ⟨b, hbS, hbQ⟩⟩
    · have hsub : S ⊆ Q₁ ∪ (Q₂ ∪ Q₃ ∪ Q₄) := fun q hq => by
        rcases hcover q (hSU hq) (fun h => hwS (h ▸ hq)) with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inl h2))
        · exact Or.inr (Or.inl (Or.inr h3))
        · exact Or.inr (Or.inr h4)
      have hdisj : (S ∩ (Q₁ ∩ (Q₂ ∪ Q₃ ∪ Q₄))).Nonempty → False := by
        rintro ⟨q, -, ⟨hx, hy⟩, (⟨_, hy'⟩ | ⟨hx', _⟩) | ⟨hx', _⟩⟩ <;> linarith
      obtain ⟨q, hqS, hq1, hq2⟩ := hSc Q₁ (Q₂ ∪ Q₃ ∪ Q₄)
        hQopen.1 ((hQopen.2.1.union hQopen.2.2.1).union hQopen.2.2.2)
        hsub ⟨a, haS, haQ⟩ ⟨b, hbS, hbQ⟩
      exact hdisj ⟨q, hqS, hq1, hq2⟩
    · have hsub : S ⊆ Q₂ ∪ (Q₁ ∪ Q₃ ∪ Q₄) := fun q hq => by
        rcases hcover q (hSU hq) (fun h => hwS (h ▸ hq)) with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl (Or.inl h1))
        · exact Or.inl h2
        · exact Or.inr (Or.inl (Or.inr h3))
        · exact Or.inr (Or.inr h4)
      have hdisj : (S ∩ (Q₂ ∩ (Q₁ ∪ Q₃ ∪ Q₄))).Nonempty → False := by
        rintro ⟨q, -, ⟨hx, hy⟩, (⟨_, hy'⟩ | ⟨hx', _⟩) | ⟨hx', _⟩⟩ <;> linarith
      obtain ⟨q, hqS, hq1, hq2⟩ := hSc Q₂ (Q₁ ∪ Q₃ ∪ Q₄)
        hQopen.2.1 ((hQopen.1.union hQopen.2.2.1).union hQopen.2.2.2)
        hsub ⟨a, haS, haQ⟩ ⟨b, hbS, hbQ⟩
      exact hdisj ⟨q, hqS, hq1, hq2⟩
  have hseg_pull : ∀ (a b : EuclideanSpace ℝ (Fin n)), a ∈ B → b ∈ B →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ c) →
      ∃ S : Set W, IsPreconnected S ∧ S ⊆ U' ∧ w0 ∉ S ∧
        (e.symm a).1 ∈ S ∧ (e.symm b).1 ∈ S := by
    intro a b haB hbB hmiss
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => (1 - t) • a + t • b
    have hγB : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B := fun t ht =>
      (convex_ball c δ) haB hbB (by linarith [ht.1, ht.2]) ht.1 (by ring)
    let f : ℝ → W := fun t => (e.symm (γ t)).1
    let S : Set W := f '' Set.Icc (0 : ℝ) 1
    refine ⟨S, isPreconnected_Icc.image f (by fun_prop), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨(e.symm (γ t)).2, ?_⟩
      change e (e.symm (γ t)) ∈ B
      rw [e.apply_symm_apply]; exact hγB t ht
    · rintro ⟨t, ht, hft⟩
      have heq : e.symm (γ t) = ⟨w0, hw0⟩ := Subtype.ext hft
      have : γ t = c := by simpa [c] using congrArg e heq
      exact hmiss t ht this
    · exact ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [f, γ]⟩
    · exact ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [f, γ]⟩
  -- Case split on n
  by_cases hn0 : n = 0
  · subst hn0
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have hp12 : p₁ = p₂ :=
      congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨p₁, hp₁U'.1⟩) (e ⟨p₂, hp₂U'.1⟩)))
    have : t = -t := by simpa [p₁, p₂, mkPt] using congrArg (fun q : W => q.1.2) hp12
    linarith
  · by_cases hn1 : n = 1
    · subst hn1
      let i0 : Fin 1 := ⟨0, by omega⟩
      let x₁ : ℝ := e ⟨p₁, hp₁U'.1⟩ i0
      let x₂ : ℝ := e ⟨p₂, hp₂U'.1⟩ i0
      let x₃ : ℝ := e ⟨p₃, hp₃U'.1⟩ i0
      let xc : ℝ := c i0
      have hne1 : x₁ ≠ xc := fun h => by
        have he : e ⟨p₁, hp₁U'.1⟩ = c := by ext i; fin_cases i; exact h
        have hp : p₁ = w0 := congrArg Subtype.val (e.injective he)
        have : s = 0 := by simpa [p₁, mkPt, w0] using congrArg (fun q : W => q.1.1) hp
        linarith
      have hne2 : x₂ ≠ xc := fun h => by
        have he : e ⟨p₂, hp₂U'.1⟩ = c := by ext i; fin_cases i; exact h
        have hp : p₂ = w0 := congrArg Subtype.val (e.injective he)
        have : s = 0 := by simpa [p₂, mkPt, w0] using congrArg (fun q : W => q.1.1) hp
        linarith
      have hne3 : x₃ ≠ xc := fun h => by
        have he : e ⟨p₃, hp₃U'.1⟩ = c := by ext i; fin_cases i; exact h
        have hp : p₃ = w0 := congrArg Subtype.val (e.injective he)
        have : -s = 0 := by simpa [p₃, mkPt, w0] using congrArg (fun q : W => q.1.1) hp
        linarith
      have hseg1 : ∀ (pa pb : W) (hpa : pa ∈ U') (hpb : pb ∈ U'),
          ((e ⟨pa, hpa.1⟩ i0 < xc ∧ e ⟨pb, hpb.1⟩ i0 < xc) ∨
           (xc < e ⟨pa, hpa.1⟩ i0 ∧ xc < e ⟨pb, hpb.1⟩ i0)) →
          ∃ S : Set W, IsPreconnected S ∧ S ⊆ U' ∧ w0 ∉ S ∧ pa ∈ S ∧ pb ∈ S := by
        intro pa pb hpa hpb hside
        obtain ⟨S, hSc, hSU, hwS, haS, hbS⟩ :=
          hseg_pull (e ⟨pa, hpa.1⟩) (e ⟨pb, hpb.1⟩) hpa.2 hpb.2 (fun u hu heq => by
            have := congrFun (congrArg WithLp.ofLp heq) i0
            change (1 - u) * e ⟨pa, hpa.1⟩ i0 + u * e ⟨pb, hpb.1⟩ i0 = xc at this
            by_cases hu_z : u = 0
            · rw [hu_z] at this; rcases hside with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
            · have hup : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu_z)
              rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := mul_lt_mul_of_pos_left h2 hup
                have := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - u by linarith [hu.2])
                linarith
              · have := mul_lt_mul_of_pos_left h2 hup
                have := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1 - u by linarith [hu.2])
                linarith)
        exact ⟨S, hSc, hSU, hwS, by simpa using haS, by simpa using hbS⟩
      have hp1Q1 : p₁ ∈ Q₁ := by simp [Q₁, p₁, mkPt, hs_pos, ht0]
      have hp2Q2 : p₂ ∈ Q₂ := by simp [Q₂, p₂, mkPt, hs_pos, ht0]
      have hp3Q3 : p₃ ∈ Q₃ := by simp [Q₃, p₃, mkPt, hs_pos, ht0]
      rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
        rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
        rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₂ hp₁U' hp₂U' (Or.inl ⟨h1, h2⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₂, hb, Or.inl (Or.inl hp2Q2)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₂ hp₁U' hp₂U' (Or.inl ⟨h1, h2⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₂, hb, Or.inl (Or.inl hp2Q2)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₃ hp₁U' hp₃U' (Or.inl ⟨h1, h3⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₃, hb, Or.inl (Or.inr hp3Q3)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₂ p₃ hp₂U' hp₃U' (Or.inr ⟨h2, h3⟩)
        exact no_conn_pair S hSc hSU hwS Q₂ hQopen.2.1
          (Or.inr ⟨rfl, ⟨p₂, ha, hp2Q2⟩, ⟨p₃, hb, Or.inl (Or.inr hp3Q3)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₂ p₃ hp₂U' hp₃U' (Or.inl ⟨h2, h3⟩)
        exact no_conn_pair S hSc hSU hwS Q₂ hQopen.2.1
          (Or.inr ⟨rfl, ⟨p₂, ha, hp2Q2⟩, ⟨p₃, hb, Or.inl (Or.inr hp3Q3)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₃ hp₁U' hp₃U' (Or.inr ⟨h1, h3⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₃, hb, Or.inl (Or.inr hp3Q3)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₂ hp₁U' hp₂U' (Or.inr ⟨h1, h2⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₂, hb, Or.inl (Or.inl hp2Q2)⟩⟩)
      · obtain ⟨S, hSc, hSU, hwS, ha, hb⟩ := hseg1 p₁ p₂ hp₁U' hp₂U' (Or.inr ⟨h1, h2⟩)
        exact no_conn_pair S hSc hSU hwS Q₁ hQopen.1
          (Or.inl ⟨rfl, ⟨p₁, ha, hp1Q1⟩, ⟨p₂, hb, Or.inl (Or.inl hp2Q2)⟩⟩)
    · -- n ≥ 2: B \ {c} is connected via two-segment detour
      have hn2 : 2 ≤ n := by omega
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      let a := e ⟨p₁, hp₁U'.1⟩
      let b := e ⟨p₂, hp₂U'.1⟩
      have haB : a ∈ B := hp₁U'.2
      have hbB : b ∈ B := hp₂U'.2
      have hp1Q1 : p₁ ∈ Q₁ := by simp [Q₁, p₁, mkPt, hs_pos, ht0]
      have hp2Q2 : p₂ ∈ Q₂ := by simp [Q₂, p₂, mkPt, hs_pos, ht0]
      have hne_a : a ≠ c := fun h => by
        have hp : p₁ = w0 := congrArg Subtype.val (e.injective h)
        have : s = 0 := by simpa [p₁, mkPt, w0] using congrArg (fun q : W => q.1.1) hp
        linarith
      have hne_b : b ≠ c := fun h => by
        have hp : p₂ = w0 := congrArg Subtype.val (e.injective h)
        have : s = 0 := by simpa [p₂, mkPt, w0] using congrArg (fun q : W => q.1.1) hp
        linarith
      -- Pick a vector m ∈ B \ {c} not collinear with either a-c or b-c!
      let u := a - c
      let v := b - c
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne_a
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne_b
      -- In ℝ^n (n ≥ 2), pick a nonzero vector w not in span{u} ∪ span{v}
      have hex_m : ∃ m : EuclideanSpace ℝ (Fin n), m ∈ B ∧ m ≠ c ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • m ≠ c) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m + t • b ≠ c) := by
        let wvec : ℝ → EuclideanSpace ℝ (Fin n) := fun lam =>
          (WithLp.equiv 2 (Fin n → ℝ)).symm fun i =>
            if i = i0 then 1 else if i = i1 then lam else 0
        have hi10 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
        have hpar_iff : ∀ (lam : ℝ) (z : EuclideanSpace ℝ (Fin n)),
            (∃ r : ℝ, r ≠ 0 ∧ wvec lam = r • z) →
            z i0 ≠ 0 ∧ z i1 = lam * z i0 := by
          rintro lam z ⟨r, hr, heq⟩
          have h0 : (1 : ℝ) = r * z i0 := by
            have := congrFun (congrArg WithLp.ofLp heq) i0
            simpa [wvec] using this
          have h1 : lam = r * z i1 := by
            have := congrFun (congrArg WithLp.ofLp heq) i1
            simpa [wvec, hi10] using this
          refine ⟨fun hz0 => by rw [hz0, mul_zero] at h0; norm_num at h0, ?_⟩
          apply mul_left_cancel₀ hr
          rw [← h1]
          calc lam = lam * 1 := by ring
            _ = lam * (r * z i0) := by rw [h0]
            _ = r * (lam * z i0) := by ring
        have hbad : ∃ lam : ℝ,
            ¬ (u i0 ≠ 0 ∧ u i1 = lam * u i0) ∧
            ¬ (v i0 ≠ 0 ∧ v i1 = lam * v i0) := by
          by_contra hall; push Not at hall
          by_cases hu0 : u i0 = 0
          · have h0 := hall 0 (fun h => absurd hu0 h)
            have h1 := hall 1 (fun h => absurd hu0 h)
            exact h0.1 (by linarith [h0.2, h1.2])
          · by_cases hv0 : v i0 = 0
            · have hu1 : u i1 = 0 * u i0 := by
                by_contra hne; exact absurd hv0 (hall 0 (fun _ => hne)).1
              have hu2 : u i1 = 1 * u i0 := by
                by_contra hne; exact absurd hv0 (hall 1 (fun _ => hne)).1
              exact hu0 (by linarith)
            · have hcase : ∀ lam : ℝ, u i1 = lam * u i0 ∨ v i1 = lam * v i0 := fun lam => by
                by_cases h : u i1 = lam * u i0
                · exact Or.inl h
                · exact Or.inr (hall lam (fun _ => h)).2
              rcases hcase 0 with hA | hA <;> rcases hcase 1 with hB | hB <;>
                rcases hcase 2 with hC | hC <;>
                (first | exact hu0 (by linarith) | exact hv0 (by linarith))
        obtain ⟨lam, hlamu, hlamv⟩ := hbad
        let w : EuclideanSpace ℝ (Fin n) := wvec lam
        have hw_ne : w ≠ 0 := fun h => by
          have := congrFun (congrArg WithLp.ofLp h) i0; simp [w, wvec] at this
        let ε : ℝ := δ / (2 * ‖w‖)
        have hε_pos : 0 < ε := by positivity
        let m : EuclideanSpace ℝ (Fin n) := c + ε • w
        refine ⟨m, ?_, ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show m - c = ε • w by simp [m], norm_smul,
            Real.norm_of_nonneg hε_pos.le]
          have : ε * ‖w‖ = δ / 2 := by
            have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
            simp only [ε]; field_simp
          linarith
        · intro heq
          have : ε • w = 0 := by simpa [m] using heq
          exact hw_ne ((smul_eq_zero.mp this).resolve_left hε_pos.ne')
        · intro t _ heq
          have heq' : (1 - t) • u + t • (ε • w) = 0 := by
            have hlin : (1 - t) • (a - c) + t • (m - c) = (1 - t) • a + t • m - c := by module
            rw [heq, sub_self] at hlin
            have hmc : m - c = ε • w := by simp [m]
            rw [hmc] at hlin
            exact hlin
          by_cases ht0' : t = 0
          · subst ht0'; simp at heq'; exact hu_ne heq'
          · have htu : t * ε ≠ 0 := mul_ne_zero ht0' hε_pos.ne'
            have h1t : 1 - t ≠ 0 := by
              intro h1; rw [h1, zero_smul, zero_add, smul_smul] at heq'
              exact hw_ne ((smul_eq_zero.mp heq').resolve_left htu)
            have hw_eq : w = (-(1 - t) / (t * ε)) • u := by
              have h1 : (t * ε) • w = (-(1 - t)) • u := by
                rw [← smul_smul, neg_smul]; exact eq_neg_of_add_eq_zero_right heq'
              have h2 := congrArg ((t * ε)⁻¹ • ·) h1
              rw [smul_smul, inv_mul_cancel₀ htu, one_smul, smul_smul] at h2
              rw [h2, div_eq_inv_mul]
            exact hlamu (hpar_iff lam u ⟨-(1 - t) / (t * ε), div_ne_zero (neg_ne_zero.mpr h1t) htu, hw_eq⟩)
        · intro t _ heq
          have heq' : (1 - t) • (ε • w) + t • v = 0 := by
            have hlin : (1 - t) • (m - c) + t • (b - c) = (1 - t) • m + t • b - c := by module
            rw [heq, sub_self] at hlin
            have hmc : m - c = ε • w := by simp [m]
            rw [hmc] at hlin
            exact hlin
          by_cases ht1' : t = 1
          · subst ht1'; simp at heq'; exact hv_ne heq'
          · have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1')
            have htu : (1 - t) * ε ≠ 0 := mul_ne_zero h1t hε_pos.ne'
            have ht0' : t ≠ 0 := by
              intro h0; rw [h0, zero_smul, add_zero, smul_smul] at heq'
              exact hw_ne ((smul_eq_zero.mp heq').resolve_left (by simpa [h0] using htu))
            have hw_eq : w = (-t / ((1 - t) * ε)) • v := by
              have h1 : ((1 - t) * ε) • w = (-t) • v := by
                rw [← smul_smul, neg_smul]; exact eq_neg_of_add_eq_zero_left heq'
              have h2 := congrArg (((1 - t) * ε)⁻¹ • ·) h1
              rw [smul_smul, inv_mul_cancel₀ htu, one_smul, smul_smul] at h2
              rw [h2, div_eq_inv_mul]
            exact hlamv (hpar_iff lam v ⟨-t / ((1 - t) * ε), div_ne_zero (neg_ne_zero.mpr ht0') htu, hw_eq⟩)
      obtain ⟨m, hmB, -, hm1, hm2⟩ := hex_m
      obtain ⟨S₁, hS₁c, hS₁U, hwS₁, haS₁, hmS₁⟩ := hseg_pull a m haB hmB hm1
      obtain ⟨S₂, hS₂c, hS₂U, hwS₂, hmS₂, hbS₂⟩ := hseg_pull m b hmB hbB hm2
      have hSc : IsPreconnected (S₁ ∪ S₂) := hS₁c.union (e.symm m).1 hmS₁ hmS₂ hS₂c
      exact no_conn_pair (S₁ ∪ S₂) hSc (Set.union_subset hS₁U hS₂U)
        (fun h => h.elim hwS₁ hwS₂) Q₁ hQopen.1
        (Or.inl ⟨rfl, ⟨p₁, Or.inl (by simpa [a] using haS₁), hp1Q1⟩,
          ⟨p₂, Or.inr (by simpa [b] using hbS₂), Or.inl (Or.inl hp2Q2)⟩⟩)

end MO391957

theorem OMA.solution : type_of% @OMA.S_mo_391957.main :=
  ⟨MO391957.compact_W, MO391957.connected_W,
    MO391957.locally_contractible_W, MO391957.not_locally_euclidean_W⟩
