import OMAStatements.S_mo_309202
import Mathlib

-- Simplifies the evaluation-space counterexample in #98498.
open Set

private structure P where n : ℕ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309202.main) := by
  classical
  intro h
  let B := {f : P → ℝ // ∃ C, ∀ x, |f x| ≤ C}
  let ev : P → B → ℝ := fun x f => f.1 x
  let _ : UniformSpace P := UniformSpace.comap ev inferInstance
  have hi : IsUniformInducing ev := ⟨rfl⟩
  have ht (f : P → ℝ) (hb : ∃ C, ∀ x, |f x| ≤ C) : UniformContinuous f :=
    uniformContinuous_pi.1 hi.uniformContinuous ⟨f, hb⟩
  -- Invert a bounded, nowhere-zero coordinate to obtain an unbounded continuous function.
  let num (x : P) : ℝ := x.n + 1
  have hc : Continuous num := by
    have hi := ht num⁻¹ ⟨1, fun x => by
      rw [Pi.inv_apply, abs_of_pos (by unfold num; positivity)]
      exact inv_le_one_of_one_le₀ (by simp [num])⟩
    simpa using hi.continuous.inv₀ (fun x => by rw [Pi.inv_apply]; unfold num; positivity)
  have hK : IsCompact (univ.pi fun f : B => Icc (-f.2.choose) f.2.choose) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hSub : range ev ⊆ univ.pi fun f : B => Icc (-f.2.choose) f.2.choose := by
    rintro _ ⟨x, rfl⟩ f _; exact abs_le.1 (f.2.choose_spec x)
  have hTB : TotallyBounded (univ : Set P) := (totallyBounded_image_iff hi).1 <| by
    rw [image_univ]; exact hK.totallyBounded.subset hSub
  obtain ⟨R,hR⟩ := (hTB.image (h P (fun f _ => ht f) num hc)).isBounded.bddAbove
  obtain ⟨k,hk⟩ := exists_nat_gt R
  have : (k : ℝ) + 1 ≤ R := hR (mem_image_of_mem num (mem_univ (⟨k⟩ : P)))
  linarith
