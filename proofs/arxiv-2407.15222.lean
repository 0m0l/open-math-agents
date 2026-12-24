import OMAStatements.S_arxiv_2407_15222
import Mathlib

open Matrix OMA.S_arxiv_2407_15222

private noncomputable def coeff (_ : SpMatrix (Genus 1 1) ℚ) (T : Square (Genus 1 1) ℚ) : ℂ := if T = 0 then 1 else 0

private lemma support {g T} (h : coeff g T ≠ 0) : T = 0 := by
  by_contra hn
  simp [coeff, hn] at h

open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  intro h
  have hm : IsModularForm 1 0 ⊤ (fun _ _ => 1) (fun _ => 1) coeff := by
    refine ⟨by simp [SlashData], analyticOnNhd_const, ?_, ?_⟩
    · simp [factor]
    · intro g hg
      refine ⟨1, by decide, fun _ => rfl, ?_, ?_⟩
      · intro T ht
        rw [support ht]
        simp only [smul_zero]
        exact ⟨Matrix.PosSemidef.zero, fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
      · intro Z hZ
        convert hasSum_ite_eq (0 : Square (Genus 1 1) ℚ) (1 : ℂ) using 1 <;> simp [coeff, exponential, factor, ite_mul, eq_comm]
        funext T
        by_cases ht : T = 0 <;> simp [ht, Matrix.map_zero _ (Rat.cast_zero : (0 : ℚ) = (0 : ℂ))]

  have hc := h 1 1 1 0 (by decide) (by decide) (by decide) ⊤ (by intro; intros; trivial) _ _ _ hm
  have hh : SiegelCuspidal coeff := hc ⟨{0}, by
    intro M hM he g hg T hT hn
    rw [support hn] at hT
    exfalso
    apply he 0 (by simp)
    refine ⟨1, by simp, ?_⟩
    simp [← hT, Matrix.toBlocks₂₂]
    rfl⟩
  have hp := hh 1 (one_mem _) 0 (by simp [coeff])
  simpa using hp.diag_pos (i := Sum.inl 0)
