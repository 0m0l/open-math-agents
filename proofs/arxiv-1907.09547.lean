import OMAStatements.S_arxiv_1907_09547
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_09547.main := by
  intro n f X U η μ γ m hX _ _ _ hη hμ _ _ _ S hS hc hs x hx hn ht
  obtain ⟨z, hz, he⟩ := hc.exists_infDist_eq_dist hS x
  have hz' : z ∈ X ∧ f z = m := hz
  have hd : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hn (h ▸ hz)))
  have he' : Metric.infDist x S = ‖z - x‖ := by rw [he, dist_comm, dist_eq_norm]
  rw [he'] at ht
  have hp := (le_div_iff₀ hη).mp ht
  have hsharp := hs x hx
  rw [he'] at hsharp
  apply le_iInf₂
  rintro v ⟨a, ha, b, hb, rfl⟩
  have h1 := ha z (hX hz'.1)
  have h2 := hb z hz'.1
  rw [hz'.2] at h1
  have h3 := abs_real_inner_le_norm (a+b) (z-x)
  rw [inner_add_left] at h3
  have h4 := (abs_le.mp h3).1
  rw [edist_dist, dist_zero_left]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_le_mul_of_nonneg_right hp hd.le]
