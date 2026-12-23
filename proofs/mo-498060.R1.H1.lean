import OMAReductions.R_mo_498060_R1

/-!
A sphere meets each plane through the origin in an intrinsic sphere.
In positive dimension the latter is null for the plane's Haar measure.
-/

-- Credit: @sashaMSU
open MeasureTheory Set Metric
open OMA.S_mo_498060 (Space)

private theorem sphere_inter_plane_null {n d : ℕ} (hn : 0 < n)
    (P : Submodule ℝ (Space d)) (hP : Module.finrank ℝ P = n) (ρ : ℝ) :
    μHE[n] (sphere (0 : Space d) ρ ∩ (P : Set (Space d))) = 0 := by
  let : Nontrivial P := Module.finrank_pos_iff.mp (hP.symm ▸ hn)
  have iso : Isometry ((↑) : P → Space d) := fun _ _ => rfl
  have sub : sphere (0 : Space d) ρ ∩ (P : Set (Space d)) ⊆
      ((↑) : P → Space d) '' sphere (0 : P) ρ := by
    rintro x ⟨hx, hxP⟩
    exact ⟨⟨x, hxP⟩, hx, rfl⟩
  apply measure_mono_null sub
  rw [iso.euclideanHausdorffMeasure_image, ← hP]
  exact Measure.addHaar_sphere _ _ _

theorem OMA.solution : OMA.R_mo_498060_R1.H1 := by
  intro n d hn μ hac hplanes ρ
  obtain ⟨P, hdim, hcover⟩ := hplanes
  have hnull : μ (sphere (0 : Space d) ρ ∩ ⋃ i, (P i : Set (Space d))) = 0 := by
    rw [inter_iUnion]
    exact measure_iUnion_null_iff.mpr fun i =>
      hac (sphere_inter_plane_null hn (P i) (hdim i) ρ)
  apply measure_mono_null _ (measure_union_null hnull hcover)
  intro x hx
  by_cases h : x ∈ ⋃ i, (P i : Set (Space d))
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr h
