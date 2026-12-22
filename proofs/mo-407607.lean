import OMAStatements.S_mo_407607

open OMA.S_mo_407607
open Set Filter Function
open scoped ContDiff Topology

namespace OMA.P_mo_407607

lemma const_interval {r : ℝ} {F : ℝ → ℝ}
    (h : ∀ s ∈ Ioo (-r) r, HasDerivAt F 0 s)
    {a b : ℝ} (ha : a ∈ Ioo (-r) r) (hb : b ∈ Ioo (-r) r) :
    F a = F b := by
  apply isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) ha hb

lemma plus_path (a s : ℝ) :
    HasDerivAt (fun y : ℝ => (a + y, y)) (spatial + temporal) s := by
  simpa [spatial, temporal] using
    ((hasDerivAt_id s).const_add a).prodMk (hasDerivAt_id s)

lemma minus_path (a s : ℝ) :
    HasDerivAt (fun y : ℝ => (a - y, y)) (temporal - spatial) s := by
  simpa [spatial, temporal] using
    ((hasDerivAt_id s).const_sub a).prodMk (hasDerivAt_id s)

lemma traveling {r : ℝ} {u : Point → ℝ} {f : ℝ → ℝ}
    (hr : 0 < r) (hw : wave r u)
    (hf : ∀ x, u (x, 0) = f x)
    (hg : ∀ x, directional temporal u (x, 0) = deriv f x) :
    ∀ t ∈ Ioo (-r) r, u (0, t) = f t := by
  have hOpen : IsOpen (strip r) := isOpen_Ioo.preimage continuous_snd
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hc (z : Point) (hz : z ∈ strip r) : ContDiffAt ℝ 2 u z :=
    (hw.1 z hz).contDiffAt (hOpen.mem_nhds hz)
  have hd (z : Point) (hz : z ∈ strip r) : DifferentiableAt ℝ u z :=
    (hc z hz).differentiableAt (by norm_num)
  have hd2 (z : Point) (hz : z ∈ strip r) :
      DifferentiableAt ℝ (fderiv ℝ u) z := by
    exact ((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs (x : ℝ) : fderiv ℝ u (x, 0) spatial = deriv f x := by
    have hp : HasDerivAt (fun y : ℝ => (y, (0 : ℝ))) spatial x := by
      simpa [spatial] using (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
    have hh := (hd (x, 0) h0).hasFDerivAt.comp_hasDerivAt x hp
    have he : u ∘ (fun y : ℝ => (y, (0 : ℝ))) = f := funext hf
    rw [he] at hh
    exact hh.deriv.symm
  have hW0 (z : Point) (hz : z ∈ strip r) :
      fderiv ℝ u z (temporal - spatial) = 0 := by
    let a := z.1 - z.2
    let W := fun s : ℝ => fderiv ℝ u (a + s, s) (temporal - spatial)
    have hW (s : ℝ) (hs' : s ∈ Ioo (-r) r) : HasDerivAt W 0 s := by
      have hD := (hd2 (a + s, s) hs').hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (a + y, y)) s (plus_path a s)
      have hD' := hD.clm_apply (hasDerivAt_const s (temporal - spatial))
      have heq : fderiv ℝ (fderiv ℝ u) (a + s, s) (spatial + temporal)
          (temporal - spatial) = 0 := by
        have hsym := (hc (a + s, s) hs').isSymmSndFDerivAt (by simp [minSmoothness])
        have hcross := hsym spatial temporal
        have hwave := hw.2 (a + s, s) hs'
        simp only [map_add, ContinuousLinearMap.add_apply, map_sub]
        linarith
      simpa only [W, Function.comp_def, heq, map_zero, add_zero] using hD'
    have he := const_interval hW (a := z.2) (b := 0) hz h0
    have hz' : (a + z.2, z.2) = z := by
      apply Prod.ext
      · dsimp [a]; ring
      · rfl
    change fderiv ℝ u (a + z.2, z.2) (temporal - spatial) =
      fderiv ℝ u (a + 0, 0) (temporal - spatial) at he
    rw [hz', add_zero, map_sub, map_sub, hs] at he
    have hga := hg a
    unfold directional at hga
    rw [hga, sub_self] at he
    rwa [map_sub]
  intro t ht
  let U := fun s : ℝ => u (t - s, s)
  have hU (s : ℝ) (hs' : s ∈ Ioo (-r) r) : HasDerivAt U 0 s := by
    have hD := (hd (t - s, s) hs').hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (t - y, y)) s (minus_path t s)
    simpa [U, Function.comp_def, hW0 (t - s, s) hs'] using hD
  have he := const_interval hU ht h0
  simpa [U, hf] using he

end OMA.P_mo_407607

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407607.main) := by
  intro H
  have hf : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hg : ContDiff ℝ ∞ (deriv expNegInvGlue) := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨r, u, hr, hw, hi, hj, ha⟩ := H expNegInvGlue (deriv expNegInvGlue) hf hg
  apply expNegInvGlue.not_analyticAt_zero
  apply ha.congr
  have hmem : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨by linarith, hr⟩
  filter_upwards [hmem] with t ht
  exact OMA.P_mo_407607.traveling hr hw hi hj t ht
