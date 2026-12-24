import OMAStatements.S_mo_334027
import Mathlib

open OMA.S_mo_334027 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hint : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]; simp
  have hae : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)),
      rep 0 (fun _ => (1:ℝ)) x ∈ {x : ℝ | x ≠ 0} := by
    apply ae_restrict_of_ae
    filter_upwards [h0] with x hx
    simp [rep, hx]
  have key := h {x : ℝ | x ≠ 0} isOpen_ne 0 (fun _ => (1:ℝ)) hint hae
  have h00 : rep 0 (fun _ => (1:ℝ)) 0 ≠ 0 := key.1
  apply h00
  simp [rep]
