import OMAStatements.S_mo_342800
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  rintro ⟨M, t, hsc, ι, h⟩
  classical
  letI := t
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  choose F hF using h
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense M
  have hinj : Function.Injective fun (S : Set ℝ) (d : D) => F (fun x => decide (x ∈ S)) d := by
    intro S T e
    have := Continuous.ext_on hd (hF _).1 (hF _).1 (fun d hd => congr_fun e ⟨d, hd⟩ : Set.EqOn (F fun x => decide (x ∈ S)) (F fun x => decide (x ∈ T)) D)
    ext x
    have := congr_fun (hF fun x => decide (x ∈ S)).2 x
    have := congr_fun (hF fun x => decide (x ∈ T)).2 x
    simp_all
  have h3 := Cardinal.mk_le_of_injective hinj
  haveI := hD.to_subtype
  rw [Cardinal.mk_set, Cardinal.mk_arrow] at h3
  simp at h3
  have := h3.trans (Cardinal.power_le_power_left two_ne_zero (Cardinal.mk_le_aleph0 (α := D)))
  rw [Cardinal.two_power_aleph0, ← Cardinal.mk_real] at this
  exact (Cardinal.cantor _).not_ge this
