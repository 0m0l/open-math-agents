import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Order `0` at `1`: `L` agrees near `1` with an analytic `g`, `g 1 ≠ 0`. Order `1`: `L` agrees
near `1` with `(z - 1) g z`, which vanishes at `1` with derivative `g 1 ≠ 0`
(`meromorphicOrderAt_eq_int_iff`). -/

open scoped Topology

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h E _ hex
  obtain ⟨L, hc, hord⟩ := hex
  apply h E
  have hm : MeromorphicAt L 1 := hc.1 1
  rcases hord with h0 | h1
  · obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff (n := 0) hm).1 (by simpa using h0)
    refine ⟨L, g, hc, hg, ?_, Or.inl hg1⟩
    filter_upwards [hev] with z hz
    simpa using hz
  · obtain ⟨g, hg, hg1, hev⟩ := (meromorphicOrderAt_eq_int_iff (n := 1) hm).1 (by simpa using h1)
    have hd := ((hasDerivAt_id' (1 : ℂ)).sub_const (1 : ℂ)).mul hg.differentiableAt.hasDerivAt
    refine ⟨L, fun z => (z - 1) * g z, hc, ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
    · exact (analyticAt_id.sub analyticAt_const).mul hg
    · filter_upwards [hev] with z hz
      simpa using hz
    · have e : deriv (fun z : ℂ => (z - 1) * g z) 1 = 1 * g 1 + (1 - 1) * deriv g 1 := hd.deriv
      rw [e]
      simpa using hg1
