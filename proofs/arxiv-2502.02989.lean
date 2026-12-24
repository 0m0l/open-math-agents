import OMAStatements.S_arxiv_2502_02989
import Mathlib
open Filter Set
open scoped Topology
open OMA.S_arxiv_2502_02989

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ h
  let s : ℝ := (n : ℝ) - d
  have hscale : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds.mul (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have hd := (h.comp hscale).sub h
  have hlim : Tendsto (fun r => z ^ s * (sausageVolume Ω (z*r) / (z*r)^s - sausageVolume Ω r / r^s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hd.const_mul (z ^ s)
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ne_of_gt (Real.rpow_pos_of_pos hr s)
  apply (Asymptotics.isLittleO_iff_tendsto' (hn.mono (fun r hr he => (hr he).elim))).mpr
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Real.mul_rpow hz.le (le_of_lt hr)]
  have hz' : z ^ s ≠ 0 := (Real.rpow_pos_of_pos hz s).ne'
  have hr' : r ^ s ≠ 0 := (Real.rpow_pos_of_pos hr s).ne'
  dsimp [s]
  dsimp [s] at hz' hr'
  field_simp
  <;> ring
