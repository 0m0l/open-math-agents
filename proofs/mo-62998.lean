import OMAStatements.S_mo_62998
import Mathlib

-- Problem: mo-62998
-- Upstream: https://mathoverflow.net/questions/62998
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped Manifold ContDiff
open OMA.S_mo_62998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro h
  let V := Empty → ℝ
  let _ : Group V := inferInstanceAs (Group (Multiplicative V))
  let _ : LieGroup 𝓘(ℝ, V) ∞ V :=
    { contMDiff_mul := by
        convert (contMDiff_const (c := (0 : V)) :
          ContMDiff (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun _ : V × V => (0 : V))) using 1
      contMDiff_inv := by
        convert (contMDiff_const (c := (0 : V)) :
          ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun _ : V => (0 : V))) using 1
      }
  obtain ⟨α, ha, hc, hu⟩ := h V V 0 (by intros; rfl)
    (by
      intro u hn
      exact (hn (show (u : V) = 0 from @Subsingleton.elim V inferInstance _ _)).elim)
    (by simp)
  have hz : α = 0 := by
    funext x
    ext v
    simp [ha]
  obtain ⟨r, hr, uniq⟩ := hu α hc
  have hall : ∀ s : ℝ, Exact (α - s • α) := by
    intro s
    simpa [hz] using hr
  exact zero_ne_one ((uniq 0 (hall 0)).trans (uniq 1 (hall 1)).symm)
