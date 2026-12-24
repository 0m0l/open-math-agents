import OMAStatements.S_mo_445103
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_445103.main := by
  intro X _ P _ _ r g hg e
  have hT : Tendsto g cofinite (𝓝 e) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro s
    apply tendsto_const_nhds.congr'
    have hev : ∀ᶠ x in cofinite, x ∉ s := by
      rw [eventually_cofinite]
      simp
    filter_upwards [hev] with x hx
    exact (hg x s hx).symm
  refine ⟨hT, ?_⟩
  intro H _ _ _ h hh
  rintro ⟨φ, hφ, he, hgx⟩
  have h1 : Tendsto (fun x => φ (g x)) cofinite (𝓝 (φ e)) := (hφ.tendsto e).comp hT
  simp only [hgx, he] at h1
  exact hh (tendsto_const_nhds_iff.mp h1)
