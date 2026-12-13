import OMAStatements.S_mo_234844
import Mathlib

open MeasureTheory Set Filter Topology OMA.S_mo_234844 in
theorem OMA.solution : type_of% @OMA.S_mo_234844.main := by
  classical
  intro n L D₁ D₂ U V B g hD1 hD2 hdisj hU hV hUV hD1U hD2V A J₁ J₂ J S W hA hint hbdd
  have hsplit : ∀ u ∈ A, J u = J₁ u + J₂ u := by
    intro u hu
    exact setIntegral_union hdisj hD2 ((hint u hu).mono_set subset_union_left)
      ((hint u hu).mono_set subset_union_right)
  have glue : ∀ u ∈ A, ∀ v ∈ S u, ∃ w ∈ A, J₁ w = J₁ u ∧ J₂ w = J₂ v := by
    intro u hu v hv
    let w : Space n → ℝ := fun x => if x ∈ U then u x else v x
    have hwU : ∀ x ∈ U, w x = u x := fun x hx => if_pos hx
    have hwV : ∀ x ∈ V, w x = v x := by
      intro x hx
      by_cases h : x ∈ U
      · simp only [w, if_pos h]; exact (hv.2 ⟨h, hx⟩).symm
      · simp only [w, if_neg h]
    have hevU : ∀ x ∈ U, w =ᶠ[𝓝 x] u := fun x hx =>
      Filter.eventually_of_mem (hU.mem_nhds hx) hwU
    have hevV : ∀ x ∈ V, w =ᶠ[𝓝 x] v := fun x hx =>
      Filter.eventually_of_mem (hV.mem_nhds hx) hwV
    have hxUV : ∀ x, x ∈ U ∨ x ∈ V := fun x => by
      have : x ∈ U ∪ V := by rw [hUV]; trivial
      exact this
    have hwA : w ∈ A := by
      refine ⟨?_, ?_⟩
      · rw [contDiff_iff_contDiffAt]
        intro x
        rcases hxUV x with hx | hx
        · exact hu.1.contDiffAt.congr_of_eventuallyEq (hevU x hx)
        · exact hv.1.1.contDiffAt.congr_of_eventuallyEq (hevV x hx)
      · intro x hx
        by_cases h : x ∈ U
        · rw [hwU x h]; exact hu.2 hx
        · simp only [w, if_neg h]; exact hv.1.2 hx
    refine ⟨w, hwA, ?_, ?_⟩
    · apply setIntegral_congr_fun hD1
      intro x hx
      simp only
      rw [hwU x (hD1U hx), (hevU x (hD1U hx)).fderiv_eq]
    · apply setIntegral_congr_fun hD2
      intro x hx
      simp only
      rw [hwV x (hD2V hx), (hevV x (hD2V hx)).fderiv_eq]
  have lower : ∀ u ∈ A, ∀ v ∈ S u, sInf (J '' A) ≤ J₁ u + J₂ v := by
    intro u hu v hv
    obtain ⟨w, hw, h1, h2⟩ := glue u hu v hv
    calc sInf (J '' A) ≤ J w := csInf_le hbdd ⟨w, hw, rfl⟩
      _ = J₁ u + J₂ v := by rw [hsplit w hw, h1, h2]
  have hSn : ∀ u ∈ A, u ∈ S u := fun u hu => ⟨hu, fun _ _ => rfl⟩
  have hbddW : ∀ u ∈ A, BddBelow (J₂ '' S u) := by
    intro u hu
    refine ⟨sInf (J '' A) - J₁ u, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    linarith [lower u hu v hv]
  have hWle : ∀ u ∈ A, W u ≤ J₂ u := fun u hu => csInf_le (hbddW u hu) ⟨u, hSn u hu, rfl⟩
  have hWge : ∀ u ∈ A, sInf (J '' A) - J₁ u ≤ W u := by
    intro u hu
    refine le_csInf (Set.Nonempty.image J₂ ⟨u, hSn u hu⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    linarith [lower u hu v hv]
  obtain ⟨u0, hu0⟩ := hA
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine le_csInf (Set.Nonempty.image _ ⟨u0, hu0⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    linarith [hWge u hu]
  · refine le_csInf (Set.Nonempty.image _ ⟨u0, hu0⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hb : BddBelow ((fun u => J₁ u + W u) '' A) := by
      refine ⟨sInf (J '' A), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      linarith [hWge w hw]
    calc sInf ((fun u => J₁ u + W u) '' A) ≤ J₁ u + W u := csInf_le hb ⟨u, hu, rfl⟩
      _ ≤ J₁ u + J₂ u := by linarith [hWle u hu]
      _ = J u := (hsplit u hu).symm
  · intro u hu hmin
    apply le_antisymm _ (hWle u hu)
    refine le_csInf (Set.Nonempty.image J₂ ⟨u, hSn u hu⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, h1, h2⟩ := glue u hu v hv
    have := hmin w hw
    rw [hsplit u hu, hsplit w hw, h1, h2] at this
    linarith
