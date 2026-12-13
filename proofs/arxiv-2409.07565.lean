import OMAStatements.S_arxiv_2409_07565
import Mathlib

open Filter Topology

theorem OMA.p1_07565 {R : Type} [Ring R] [Algebra ℝ R] (tr : R →ₗ[ℝ] ℝ)
    (htr : ∀ U V, tr (U * V) = tr (V * U)) (g : ℝ) (A B : R) :
    OMA.S_arxiv_2409_07565.doubleAction tr g A B =
      OMA.S_arxiv_2409_07565.singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A + B)) +
      OMA.S_arxiv_2409_07565.singleAction tr (2 * g) ((Real.sqrt 2)⁻¹ • (A - B)) := by
  unfold OMA.S_arxiv_2409_07565.doubleAction OMA.S_arxiv_2409_07565.singleAction
  set s : ℝ := (Real.sqrt 2)⁻¹ with hs
  have hs2 : s ^ 2 = 1 / 2 := by
    rw [hs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs4 : s ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs2]; norm_num
  simp only [smul_pow, map_smul, smul_eq_mul]
  rw [hs2, hs4]
  have H2 : tr ((A + B) ^ 2) + tr ((A - B) ^ 2) = 2 * tr (A ^ 2 + B ^ 2) := by
    rw [← map_add, show (A + B) ^ 2 + (A - B) ^ 2 = (2 : ℝ) • (A ^ 2 + B ^ 2) by
      rw [two_smul]; noncomm_ring, map_smul, smul_eq_mul]
  have c1 : tr (A * A * B * B) = tr (A ^ 2 * B ^ 2) := by congr 1; noncomm_ring
  have c2 : tr (A * B * B * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show A * B * B * A = A * (B * B * A) by noncomm_ring, htr,
      show B * B * A * A = B ^ 2 * A ^ 2 by noncomm_ring, htr]
  have c3 : tr (B * A * A * B) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * A * A * B = B * (A * A * B) by noncomm_ring, htr, c1]
  have c4 : tr (B * B * A * A) = tr (A ^ 2 * B ^ 2) := by
    rw [show B * B * A * A = B ^ 2 * A ^ 2 by noncomm_ring, htr]
  have c5 : tr (B * A * B * A) = tr (A * B * A * B) := by
    rw [show B * A * B * A = B * (A * B * A) by noncomm_ring, htr]
  have H4 : tr ((A + B) ^ 4) + tr ((A - B) ^ 4) =
      2 * tr (A ^ 4 + B ^ 4) + 8 * tr (A ^ 2 * B ^ 2) + 4 * tr (A * B * A * B) := by
    rw [← map_add, show (A + B) ^ 4 + (A - B) ^ 4 = (2 : ℝ) • (A ^ 4 + B ^ 4) +
      (2 : ℝ) • (A * A * B * B) + (2 : ℝ) • (A * B * A * B) + (2 : ℝ) • (A * B * B * A) +
      (2 : ℝ) • (B * A * A * B) + (2 : ℝ) • (B * A * B * A) + (2 : ℝ) • (B * B * A * A) by
      simp only [two_smul]; noncomm_ring]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [c1, c2, c3, c4, c5]
    ring
  linear_combination (-1 / 4 : ℝ) * H2 - (g / 8) * H4

theorem OMA.p2_07565 (g : ℝ) (hg : OMA.S_arxiv_2409_07565.critical < g) (hg0 : g ≠ 0) :
    OMA.S_arxiv_2409_07565.freeEnergyDerivative g =
      (OMA.S_arxiv_2409_07565.secondMoment g - 1) / (2 * g) := by
  unfold OMA.S_arxiv_2409_07565.critical at hg
  simp only [OMA.S_arxiv_2409_07565.freeEnergyDerivative, OMA.S_arxiv_2409_07565.secondMoment]
  set s := Real.sqrt (1 + 24 * g) with hs
  have hpos : 0 ≤ 1 + 24 * g := by linarith
  have hs2 : s ^ 2 = 1 + 24 * g := Real.sq_sqrt hpos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hg' : g = (s ^ 2 - 1) / 24 := by linarith
  have hs1 : s ≠ 1 := by
    intro h; apply hg0; rw [hg', h]; norm_num
  have h1 : (1 + s) ≠ 0 := by linarith
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [hg']
  have h3 : (s ^ 2 - 1) ≠ 0 := by
    rw [show s ^ 2 - 1 = (s - 1) * (s + 1) by ring]
    exact mul_ne_zero h2 (by linarith)
  field_simp
  ring

theorem OMA.hu_07565 : Tendsto (fun h : ℝ => Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0)
  rw [Real.sqrt_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem OMA.hs_07565 (h : ℝ) (hh : 0 ≤ h) :
    Real.sqrt (1 + 24 * (OMA.S_arxiv_2409_07565.critical + h)) = Real.sqrt 24 * Real.sqrt h := by
  unfold OMA.S_arxiv_2409_07565.critical
  rw [show 1 + 24 * (-1 / 24 + h) = 24 * h by ring, Real.sqrt_mul (by norm_num)]

theorem OMA.p4_07565 : Tendsto (fun h : ℝ =>
    (OMA.S_arxiv_2409_07565.freeEnergyDerivative (OMA.S_arxiv_2409_07565.critical + h) + 4) /
      Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
  set k := Real.sqrt 24 with hk
  have hk2 : k ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  let G : ℝ → ℝ := fun y => 4 * k ^ 2 * y * (3 + k * y) / (1 + k * y) ^ 3
  have hG : ContinuousAt G 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have hT : Tendsto (fun h => G (Real.sqrt h)) (𝓝[>] 0) (𝓝 (G 0)) :=
    hG.tendsto.comp OMA.hu_07565
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0 : ℝ) < h := hh
  simp only [OMA.S_arxiv_2409_07565.freeEnergyDerivative, G]
  rw [OMA.hs_07565 h hh'.le, ← hk]
  set y := Real.sqrt h with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hh'
  have h1 : (1 + k * y) ≠ 0 := by nlinarith
  field_simp
  ring

theorem OMA.p5_07565 : Tendsto (fun h : ℝ =>
    (OMA.S_arxiv_2409_07565.freeEnergyDerivative (OMA.S_arxiv_2409_07565.critical + h) + 4
      - 288 * h) / (h * Real.sqrt h)) (𝓝[>] 0) (𝓝 (-768 * Real.sqrt 24)) := by
  set k := Real.sqrt 24 with hk
  have hk2 : k ^ 2 = 24 := Real.sq_sqrt (by norm_num)
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  let G : ℝ → ℝ := fun y => 4 * k ^ 3 * (-8 - 9 * (k * y) - 3 * (k * y) ^ 2) / (1 + k * y) ^ 3
  have hG : ContinuousAt G 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp
  have hT : Tendsto (fun h => G (Real.sqrt h)) (𝓝[>] 0) (𝓝 (G 0)) :=
    hG.tendsto.comp OMA.hu_07565
  have hG0 : G 0 = -768 * k := by
    simp only [G]
    have : k ^ 3 = 24 * k := by rw [pow_succ, hk2]
    rw [this]; ring
  rw [hG0] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0 : ℝ) < h := hh
  simp only [OMA.S_arxiv_2409_07565.freeEnergyDerivative, G]
  rw [OMA.hs_07565 h hh'.le, ← hk]
  have hyh : h = (Real.sqrt h) ^ 2 := (Real.sq_sqrt hh'.le).symm
  set y := Real.sqrt h with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hh'
  rw [hyh]
  have h1 : (1 + k * y) ≠ 0 := by nlinarith
  have e288 : (288 : ℝ) = 12 * k ^ 2 := by rw [hk2]; norm_num
  rw [e288]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_07565.main := by
  refine ⟨fun tr htr g A B => OMA.p1_07565 tr htr g A B, fun g hg hg0 => OMA.p2_07565 g hg hg0,
    fun c d hcd => ?_, OMA.p4_07565, OMA.p5_07565⟩
  have hF : Tendsto (fun h : ℝ =>
      OMA.S_arxiv_2409_07565.freeEnergyDerivative (OMA.S_arxiv_2409_07565.critical + h))
      (𝓝[>] 0) (𝓝 (-4)) := by
    have := OMA.p4_07565.mul OMA.hu_07565
    rw [zero_mul] at this
    have h2 := this.add_const (-4 : ℝ)
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hy0 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    field_simp
    ring
  have hF2 : Tendsto (fun h : ℝ =>
      OMA.S_arxiv_2409_07565.freeEnergyDerivative (OMA.S_arxiv_2409_07565.critical + h))
      (𝓝[>] 0) (𝓝 c) := by
    have := hcd.mul OMA.hu_07565
    rw [mul_zero] at this
    have h2 := this.add_const c
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hy0 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
    field_simp
    ring
  have hc : c = -4 := tendsto_nhds_unique hF2 hF
  refine ⟨hc, ?_⟩
  subst hc
  have h4 := OMA.p4_07565
  refine tendsto_nhds_unique hcd ?_
  refine h4.congr' ?_
  filter_upwards with h
  ring_nf
