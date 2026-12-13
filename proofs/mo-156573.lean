import OMAStatements.S_mo_156573
import Mathlib

open Polynomial OMA.S_mo_156573

theorem powersLI {n : ℕ} (a : Fin n → ℕ) (h : Function.Injective a) :
    LinearIndependent ℂ (fun i => (X : ℂ[X]) ^ a i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  simpa [finsetSum_coeff, coeff_smul, coeff_X_pow, h.eq_iff] using congrArg (fun p => p.coeff (a i)) hg

theorem OMA.solution : type_of% @OMA.S_mo_156573.main := by
  let a : Fin 4 → ℕ := ![0,1,3,7]
  let s : Fin 4 → ℂ[X] := fun i => X ^ a i
  refine ⟨7,s,by decide, ?_, ?_, ?_, powersLI a (by decide), ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [s,a]
  · intro z
    exact ⟨0, by simp [s,a]⟩
  · exact ⟨3, by simp [s,a,coeff_X_pow]⟩
  · simp [s,a]
  · simp [s,a]
  · let u : Fin 9 → Fin 4 := ![0,0,0,0,1,1,1,2,2]
    let v : Fin 9 → Fin 4 := ![0,1,2,3,1,2,3,2,3]
    let b : Fin 9 → ℕ := fun i => a (u i) + a (v i)
    let t : Fin 9 → products s := fun i =>
      ⟨X ^ b i, Submodule.subset_span ⟨(u i,v i), by simp only [s, b, pow_add]⟩⟩
    have ht : LinearIndependent ℂ t := (powersLI b (by decide)).of_comp (products s).subtype
    let : Module.Finite ℂ (products s) := .span_of_finite _ (Set.finite_range _)
    have hd := ht.fintype_card_le_finrank
    simp at hd
    omega
