import OMAStatements.S_mo_446657

open OMA.S_mo_446657 Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_446657.main := by
  have off (R r s : ℝ) (hr : 0 < r) (hrR : r < R) (hs : s ∈ Ioo 0 1) :
      offset r s < offset R s := by
    have hR := hr.trans hrR
    let k := R / r
    let θ := arctan (1 / R)
    have hk : 1 < k := (one_lt_div hr).2 hrR
    have hθ : 0 < θ := arctan_pos.2 (by positivity)
    have hθ' : θ < π / 2 := arctan_lt_pi_div_two _
    have ht {x} (hx : x ∈ Icc 0 θ) : x ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [pi_pos, hx.1], hx.2.trans_lt hθ'⟩
    have hd {x} (hx : x ∈ Icc 0 θ) : HasDerivAt (fun x => arctan (k * tan x))
        (k * (1 + tan x ^ 2) / (1 + k ^ 2 * tan x ^ 2)) x := by
      have hc := (cos_pos_of_mem_Ioo (ht hx)).ne'
      have hsec : 1 / cos x ^ 2 = 1 + tan x ^ 2 := by
        simpa using (congrArg Inv.inv (inv_one_add_tan_sq hc)).symm
      convert ((hasDerivAt_tan hc).const_mul k).arctan using 1
      rw [hsec]; ring
    have hf : StrictConcaveOn ℝ (Icc 0 θ) (fun x => arctan (k * tan x)) := by
      refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 θ)
        (fun x hx => (hd hx).continuousAt.continuousWithinAt) ?_
      rw [interior_Icc]
      intro x hx y hy hxy
      have hx' := Ioo_subset_Icc_self hx
      have hy' := Ioo_subset_Icc_self hy
      rw [(hd hx').deriv, (hd hy').deriv]
      have h0 : 0 < tan x := by
        simpa using strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (ht hx') hx.1
      have hlt : tan x < tan y := strictMonoOn_tan (ht hx') (ht hy') hxy
      exact (div_lt_div_iff₀ (by positivity) (by positivity)).2
        (by nlinarith [mul_pos (show 0 < k * (k ^ 2 - 1) by nlinarith) (sub_pos.2 (by nlinarith : tan x ^ 2 < tan y ^ 2))])
    have hc := hf.2 ⟨hθ.le, le_rfl⟩ ⟨le_rfl, hθ.le⟩ hθ.ne' hs.1 (sub_pos.2 hs.2) (by ring)
    have harg : k * tan θ = 1 / r := by dsimp [k, θ]; rw [tan_arctan]; field_simp
    simp only [smul_eq_mul, mul_zero, add_zero, tan_zero, arctan_zero, harg] at hc
    have hTan := strictMonoOn_tan
      ⟨by linarith [pi_pos, mul_pos hs.1 (arctan_pos.2 (by positivity : 0 < 1 / r))],
       hc.trans (arctan_lt_pi_div_two _)⟩ (arctan_mem_Ioo _) hc
    rw [tan_arctan] at hTan
    unfold offset
    calc r * tan (s * arctan (1 / r)) < r * (k * tan (s * θ)) := mul_lt_mul_of_pos_left hTan hr
      _ = R * tan (s * θ) := by dsimp [k]; field_simp
  refine ⟨off, fun s t hs ht ⟨y, z, hy, hz, hrow, _⟩ => ?_⟩
  let R := sqrt 2
  let θ := arctan (1 / R)
  have hR : 0 < R := by positivity
  have hθ : 0 < θ := arctan_pos.2 (by positivity)
  have hθ' : θ < π / 2 := arctan_lt_pi_div_two _
  have hl : -θ < t * θ := by nlinarith [ht.1]
  have hr : t * θ < θ := by nlinarith [ht.2]
  have hm : t * θ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have h1 : R * tan θ = 1 := by dsimp [θ]; rw [tan_arctan]; field_simp
  have hlo := mul_lt_mul_of_pos_left (strictMonoOn_tan ⟨by linarith, by linarith [pi_pos]⟩ hm hl) hR
  have hhi := mul_lt_mul_of_pos_left (strictMonoOn_tan hm ⟨by linarith [pi_pos], hθ'⟩ hr) hR
  rw [tan_neg, mul_neg, h1, ← show edge t = R * tan (t * θ) from rfl, ← hz] at hlo
  rw [h1, ← show edge t = R * tan (t * θ) from rfl, ← hz] at hhi
  have hz2 : z ^ 2 < 1 := by nlinarith
  have h : offset (sqrt (1 + z ^ 2)) s < edge s :=
    off R (sqrt (1 + z ^ 2)) s (by positivity) (sqrt_lt_sqrt (by positivity) (by linarith)) hs
  linarith
