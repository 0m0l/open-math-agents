import OMAStatements.S_mo_331719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  have hp : DifferentiableAt ℂ (Prod.fst : ℂ × ℂ → ℂ) 0 := differentiableAt_fst
  have hq : DifferentiableAt ℂ (Prod.snd : ℂ × ℂ → ℂ) 0 := differentiableAt_snd
  dsimp
  refine ⟨by fun_prop, by fun_prop, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have h := hp.fderiv_prodMk (hq.add (hp.pow 2))
    rw [fderiv_add hq (hp.pow 2), fderiv_pow 2 hp, fderiv_snd, fderiv_fst] at h
    convert h using 1 <;> ext <;> simp
  · have h := hp.fderiv_prodMk (hq.sub (hp.pow 2))
    rw [fderiv_sub hq (hp.pow 2), fderiv_pow 2 hp, fderiv_snd, fderiv_fst] at h
    convert h using 1 <;> ext <;> simp
  · intro z
    constructor <;> ext <;> ring
