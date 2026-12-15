import OMAStatements.S_arxiv_2407_15222
import Mathlib

open Matrix
open scoped Matrix.Norms.Elementwise
open OMA.S_arxiv_2407_15222

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_15222.main) := by
  intro h
  let j : SpMatrix (Genus 1 1) ℚ → Square (Genus 1 1) ℂ → ℂ := fun _ _ => 0
  let F : Square (Genus 1 1) ℂ → ℂ := fun _ => 1
  let a : SpMatrix (Genus 1 1) ℚ → Square (Genus 1 1) ℚ → ℂ :=
    fun _ T => if T = 0 then 1 else 0
  have hfac : ∀ (g : SpMatrix (Genus 1 1) ℚ) (Z : Square (Genus 1 1) ℂ),
      factor 0 j g Z = 1 := by
    intro g Z
    simp [factor]
  have hmf : IsModularForm 1 0 ⊤ j F a := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk
      exact absurd hk (by decide)
    · exact analyticOnNhd_const
    · intro g Z _
      simp only [hfac]
      simp [F]
    · intro g _
      refine ⟨1, one_pos, fun _ => rfl, ?_, ?_⟩
      · intro T hT
        have hT0 : T = 0 := by
          by_contra hne
          exact hT (if_neg hne)
        subst hT0
        rw [smul_zero]
        refine ⟨Matrix.PosSemidef.zero, fun _ => ⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
      · intro Z _
        have hfun : (fun T => a g T * exponential T Z)
            = fun T => if T = 0 then (1 : ℂ) else 0 := by
          funext T
          by_cases hT : T = 0
          · subst hT
            have he : exponential (0 : Square (Genus 1 1) ℚ) Z = 1 := by
              have hm : (0 : Square (Genus 1 1) ℚ).map (Rat.cast : ℚ → ℂ) = 0 := by
                ext x y
                simp
              unfold exponential
              rw [hm]
              simp
            simp [a, he]
          · simp [a, hT]
        have hval : (factor 0 j g Z)⁻¹ * F (mobius g Z) = 1 := by
          rw [hfac]
          simp [F]
        rw [hfun, hval]
        exact hasSum_ite_eq (0 : Square (Genus 1 1) ℚ) (1 : ℂ)
  have hE : ∃ E : Finset (Square (Fin 1) ℚ), ∀ M, HalfIntegral M →
      (∀ B ∈ E, ¬ SameIndexClass B M) → JacobiCuspidal (s := 1) (r := 1) 1 a M := by
    refine ⟨{0}, ?_⟩
    intro M _ hB g _ T hT ha
    have hT0 : T = 0 := by
      by_contra hne
      exact ha (if_neg hne)
    have hM : M = 0 := by
      rw [← hT, hT0]
      ext x y
      simp [Matrix.toBlocks₂₂]
    exfalso
    apply hB 0 (Finset.mem_singleton_self 0)
    refine ⟨1, by simp, ?_⟩
    rw [hM]
    simp
  have hc : SiegelCuspidal a :=
    h 1 1 1 0 one_pos one_pos one_pos ⊤ (fun g _ => Subgroup.mem_top g) j F a hmf hE
  have hp : (0 : Square (Genus 1 1) ℚ).PosDef :=
    hc 1 (one_mem _) 0 (by simp [a])
  have hd := hp.diag_pos (i := Sum.inl 0)
  simp at hd
