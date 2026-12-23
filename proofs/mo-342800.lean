import OMAStatements.S_mo_342800
import Mathlib
open Topology
 theorem OMA.solution : type_of% @OMA.S_mo_342800.main := by
  classical
  rintro ⟨M, t, hM, ι, h⟩
  letI : TopologicalSpace M := t
  letI : SecondCountableTopology M := hM
  letI : TopologicalSpace ℝ := TopologicalSpace.induced ι t
  have hi : Continuous ι := continuous_induced_dom
  have hopen (x : ℝ) : IsOpen ({x} : Set ℝ) := by
    obtain ⟨f, hf, he⟩ := h (fun y => decide (y = x))
    have hc := hf.comp hi
    rw [he] at hc
    have ho := hc.isOpen_preimage {true} (by simp)
    convert ho using 1
    ext y
    simp
  letI : DiscreteTopology ℝ := ⟨by
    apply le_antisymm _ bot_le
    intro s hs
    rw [show s = ⋃ x ∈ s, ({x} : Set ℝ) by ext; simp]
    exact isOpen_iUnion fun x => isOpen_iUnion fun _ => hopen x⟩
  haveI : SecondCountableTopology ℝ :=
    (show Topology.IsInducing ι from ⟨rfl⟩).secondCountableTopology
  have : Countable ℝ := by exact?
  exact not_countable this
