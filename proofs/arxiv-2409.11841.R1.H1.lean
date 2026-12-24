import OMAReductions.R_arxiv_2409_11841_R1
import Mathlib
open MeasureTheory Set

theorem OMA.solution : OMA.R_arxiv_2409_11841_R1.H1 := by
  intro X _ cover
  constructor
  intro s _ hs x hx y hy
  by_contra hne
  have hp := dist_pos.mpr hne
  obtain ⟨n,c,b,hb,small,h⟩ := cover (dist x y) (dist x y / 2) hp (half_pos hp)
  let J (i : Fin n) := Icc (dist x (c i) - b i) (dist x (c i) + b i)
  have incl : Icc 0 (dist x y) ⊆ ⋃ i, J i := by
    have img := hs.intermediate_value hx hy ((continuous_const (y := x)).dist (continuous_id : Continuous (id : X → X))).continuousOn
    simp only [id_eq, dist_self] at img
    intro t ht
    obtain ⟨z,hz,rfl⟩ := img ht
    rcases h z with ⟨i,hi⟩ | ⟨U,hu,hzu,diam⟩
    · refine mem_iUnion.mpr ⟨i,?_,?_⟩
      · linarith [dist_triangle x z (c i)]
      · linarith [dist_triangle x (c i) z, dist_comm (c i) z]
    · have hsu := hs.subset_isClopen hu ⟨z,hz,hzu⟩
      exact False.elim (lt_irrefl _ (diam _ (hsu hx) _ (hsu hy)))
  have meas (i : Fin n) : volume.real (J i) = 2 * b i := by
    unfold J
    rw [Real.volume_real_Icc_of_le (by linarith [hb i])]
    ring
  have bound := (measureReal_mono (μ := volume) incl
    ((isCompact_iUnion (fun i => (isCompact_Icc : IsCompact (J i)))).measure_lt_top.ne)).trans
      (measureReal_iUnion_fintype_le J)
  simp_rw [meas, ← Finset.mul_sum] at bound
  rw [Real.volume_real_Icc_of_le hp.le] at bound
  linarith
