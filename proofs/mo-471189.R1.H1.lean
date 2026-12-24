import OMAReductions.R_mo_471189_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_471189 (E4)
open Set Filter
open scoped Topology

private theorem roundModel_analytic (R t : ℝ) (A B : E4) (x : ℝ) :
    AnalyticAt ℝ (fun u : ℝ => Real.cos ((u - t) / R) • A +
      Real.sin ((u - t) / R) • B) x := by
  have hh : AnalyticAt ℝ (fun u : ℝ => (u - t) / R) x :=
    (analyticAt_id.sub analyticAt_const).div_const
  exact ((Real.analyticAt_cos.comp hh).smul analyticAt_const).add
    ((Real.analyticAt_sin.comp hh).smul analyticAt_const)

-- The local distance equalities determine the Gram data of a great-circle arc.
private theorem localRoundModel (f : ℝ → E4) {R t δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (h : ∀ u ∈ Ioo (t - δ) (t + δ), ∀ v ∈ Ioo (t - δ) (t + δ),
      inner ℝ (f u) (f v) = Real.cos ((u - v) / R)) :
    ∃ B : E4, ∀ u ∈ Ioo (t - δ) (t + δ),
      f u = Real.cos ((u - t) / R) • f t + Real.sin ((u - t) / R) • B := by
  let k := min (δ / 2) (R * Real.pi / 2)
  have hk : 0 < k := lt_min (by linarith) (by positivity)
  have hkδ : k < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hkπ : k / R < Real.pi := by
    apply (div_lt_iff₀ hR).2
    have h₁ : k ≤ R * Real.pi / 2 := min_le_right ..
    have h₂ : 0 < R * Real.pi := by positivity
    linarith [mul_comm R Real.pi]
  let c := Real.cos (k / R)
  let s := Real.sin (k / R)
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (div_pos hk hR) hkπ).ne'
  let B : E4 := s⁻¹ • (f (t + k) - c • f t)
  have ht : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have htk : t + k ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hself (u) (hu : u ∈ Ioo (t - δ) (t + δ)) : inner ℝ (f u) (f u) = 1 := by
    rw [h u hu u hu, sub_self, zero_div, Real.cos_zero]
  have hcoeff (u) (hu : u ∈ Ioo (t - δ) (t + δ)) :
      inner ℝ (f u) B = Real.sin ((u - t) / R) := by
    have he : (u - (t + k)) / R = (u - t) / R - k / R := by ring
    dsimp only [B]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      h u hu _ htk, h u hu _ ht, he, Real.cos_sub]
    change s⁻¹ * (Real.cos ((u - t) / R) * c + Real.sin ((u - t) / R) * s -
      c * Real.cos ((u - t) / R)) = _
    field_simp
    ring
  have hortho : inner ℝ (f t) B = 0 := by
    simpa using hcoeff t ht
  have hsymmetric : ∀ x y : E4, inner ℝ x y = inner ℝ y x := fun _ _ => real_inner_comm _ _
  have hnorm : inner ℝ B B = 1 := by
    change inner ℝ B (s⁻¹ • (f (t + k) - c • f t)) = 1
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      hsymmetric B (f (t + k)), hsymmetric B (f t),
      hcoeff _ htk, hortho, add_sub_cancel_left]
    change s⁻¹ * (s - c * 0) = 1
    simp [hs]
  refine ⟨B, fun u hu => ?_⟩
  let C := Real.cos ((u - t) / R)
  let S := Real.sin ((u - t) / R)
  let v := C • f t + S • B
  change f u = v
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have huv : inner ℝ (f u) v = 1 := by
    simp only [v, inner_add_right, real_inner_smul_right, h u hu t ht, hcoeff u hu]
    simpa [C, S, pow_two, add_comm] using Real.sin_sq_add_cos_sq ((u - t) / R)
  have hvv : inner ℝ v v = 1 := by
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hself _ ht, hortho, hsymmetric B (f t), hnorm]
    have hsq : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    nlinarith
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hself _ hu, huv,
    hsymmetric v (f u), huv, hvv]
  ring

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_mo_471189_R1.H1 := by
  intro d R e hR _ hd γ L hγ
  obtain ⟨_, _, hinj, hloc⟩ := hγ
  let f : ℝ → E4 := fun u => ↑(e (γ u))
  have hf_norm (u : ℝ) : ‖f u‖ = 1 := norm_eq_of_mem_sphere (e (γ u))
  have hlocModel (t : ℝ) : ∃ B : E4, f =ᶠ[𝓝 t]
      (fun u => Real.cos ((u - t) / R) • f t + Real.sin ((u - t) / R) • B) := by
    obtain ⟨δ, hδ, hlocal⟩ := hloc t
    have hgram (u) (hu : u ∈ Ioo (t - δ) (t + δ))
        (v) (hv : v ∈ Ioo (t - δ) (t + δ)) :
        inner ℝ (f u) (f v) = Real.cos ((u - v) / R) := by
      have hb := abs_real_inner_le_norm (f u) (f v)
      rw [hf_norm, hf_norm, one_mul, abs_le] at hb
      have he := hlocal u hu v hv
      rw [hd] at he
      change R * Real.arccos (inner ℝ (f u) (f v)) = |u - v| at he
      have he' : Real.arccos (inner ℝ (f u) (f v)) = |u - v| / R :=
        (eq_div_iff hR.ne').2 (by simpa [mul_comm] using he)
      have habs : |u - v| / R = |(u - v) / R| := by rw [abs_div, abs_of_pos hR]
      calc
        inner ℝ (f u) (f v) = Real.cos (Real.arccos (inner ℝ (f u) (f v))) :=
          (Real.cos_arccos hb.1 hb.2).symm
        _ = Real.cos ((u - v) / R) := by rw [he', habs, Real.cos_abs]
    obtain ⟨B, hB⟩ := localRoundModel f hR hδ hgram
    exact ⟨B, mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) (fun u hu => hB u hu)⟩
  have hf : AnalyticOnNhd ℝ f univ := by
    intro t _
    obtain ⟨B, hB⟩ := hlocModel t
    exact (roundModel_analytic R t (f t) B t).congr hB.symm
  -- Analytic uniqueness extends one arc's expression to the whole real line.
  obtain ⟨B, hB⟩ := hlocModel 0
  have hg : f = (fun u => Real.cos ((u - 0) / R) • f 0 +
      Real.sin ((u - 0) / R) • B) :=
    hf.eq_of_eventuallyEq (fun x _ => roundModel_analytic R 0 (f 0) B x) hB
  let P := 2 * Real.pi * R
  have hP : 0 < P := by dsimp [P]; positivity
  have hfP : f P = f 0 := by
    have harg : (P - 0) / R = 2 * Real.pi := by
      rw [sub_zero, div_eq_iff hR.ne']
    have hh := congrFun hg P
    change f P = Real.cos ((P - 0) / R) • f 0 + Real.sin ((P - 0) / R) • B at hh
    simpa only [harg, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero] using hh
  by_contra! hPL
  have hγP : γ P = γ 0 := e.injective (Subtype.ext hfP)
  have heq := hinj P ⟨hP.le, hPL⟩ 0 ⟨le_rfl, hP.trans hPL⟩ hγP
  exact hP.ne' heq
