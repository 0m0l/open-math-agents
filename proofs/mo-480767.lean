import OMAStatements.S_mo_480767
import Mathlib
open Finset Real

open OMA.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  intro n a
  obtain ⟨s₀, _, hmin⟩ := exists_min_image univ
    (fun s => |signedSum a s|) ⟨fun _ => false, mem_univ _⟩
  have hmin' (s : Fin n → Bool) := hmin s (mem_univ s)
  let g (s : Fin n → Bool) := exp (-|signedSum a s| / 2)
  have hg (s : Fin n → Bool) : 0 < g s := exp_pos _
  have hD : 0 < (2 : ℝ)^n := by positivity
  refine ⟨s₀, hmin', div_pos (hg _) hD, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right
      (single_le_sum (fun s _ => (hg s).le) (mem_univ s₀)) hD.le
  · apply (div_le_iff₀ hD).mpr
    change ∑ s, g s ≤ g s₀ * (2 : ℝ)^n
    calc
      _ ≤ ∑ _s : Fin n → Bool, g s₀ := sum_le_sum fun s _ =>
        exp_le_exp.mpr (by linarith [hmin' s])
      _ = _ := by simp [Fintype.card_fun, mul_comm]
  · have hne := (hg s₀).ne'
    change g s₀ / (g s₀ / (2 : ℝ)^n) = _
    field_simp
