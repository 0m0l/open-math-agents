import OMAStatements.S_mo_491711
import Mathlib.Order.Filter.Ultrafilter.Basic

open OMA.S_mo_491711

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U
    exact ⟨id, Ultrafilter.map_id U⟩
  · intro X Y Z U V W ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f ∘ g, ?_⟩
    rw [← Ultrafilter.map_map, hg, hf]
  · intro X Y x V
    refine ⟨fun _ => x, ?_⟩
    ext s
    simp only [Ultrafilter.mem_map, Ultrafilter.mem_pure]
    change (fun _ : Y => x) ⁻¹' s ∈ V ↔ x ∈ s
    by_cases hx : x ∈ s
    · have hpre : (fun _ : Y => x) ⁻¹' s = Set.univ := by ext _; simp [hx]
      rw [hpre]
      exact ⟨fun _ => hx, fun _ => V.univ_mem⟩
    · have hpre : (fun _ : Y => x) ⁻¹' s = ∅ := by ext _; simp [hx]
      rw [hpre]
      simp [hx]
  · intro X Y U y ⟨f, hf⟩
    exact ⟨f y, by rw [← hf, Ultrafilter.map_pure]⟩
