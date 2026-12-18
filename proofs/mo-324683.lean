import OMAStatements.S_mo_324683
import Mathlib
open OMA.S_mo_324683
open Complex
namespace OrbExample
private def idx : Fin 4 ≃ Fin 2 × Fin 2 := (@finProdFinEquiv 2 2).symm
private noncomputable def fourier (v : Fin 4 → ℂ) : Fin 4 → ℂ := ![v 0+v 1+v 2+v 3, v 0+I*v 1-v 2-I*v 3, v 0-v 1+v 2-v 3, v 0-I*v 1-v 2+I*v 3]
private noncomputable def wal (v : Fin 4 → ℂ) : Fin 4 → ℂ := ![v 0+v 1+v 2+v 3,v 0-v 1+v 2-v 3,v 0+v 1-v 2-v 3,v 0-v 1-v 2+v 3]
set_option maxHeartbeats 0 in
private theorem cyclic : FourierModel (Fin 4) := by
  let e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) := { toFun := fourier, invFun := fun v j => fourier v (-j) / 4, left_inv := by intro v; funext j; fin_cases j <;> simp [fourier] <;> ring_nf <;> simp [I_sq] <;> ring, right_inv := by intro v; funext j; fin_cases j <;> simp [fourier] <;> ring_nf <;> simp [I_sq] <;> ring, map_add' := by intro v w; funext j; fin_cases j <;> simp [fourier] <;> ring, map_smul' := by intro a v; funext j; fin_cases j <;> simp [fourier] <;> ring }
  refine ⟨e, ?_, ?_⟩
  · intro v w; funext j; fin_cases j <;> simp [e, fourier, conv, Fin.sum_univ_four, show -(1 : Fin 4) = 3 by decide, show -(2 : Fin 4) = 2 by decide, show -(3 : Fin 4) = 1 by decide, show (1 : Fin 4)-2 = 3 by decide, show (1 : Fin 4)-3 = 2 by decide, show (2 : Fin 4)-1 = 1 by decide, show (2 : Fin 4)-3 = 3 by decide, show (3 : Fin 4)-1 = 2 by decide, show (3 : Fin 4)-2 = 1 by decide]  <;> ring_nf <;> simp [I_sq] <;> ring
  · intro v; funext j; fin_cases j <;> simp [e, fourier, invStar, star_def, Pi.star_apply, show -(1 : Fin 4) = 3 by decide, show -(2 : Fin 4) = 2 by decide, show -(3 : Fin 4) = 1 by decide] <;> ring
set_option maxHeartbeats 0 in
private theorem klein : FourierModel (Fin 2 × Fin 2) := by
  have h0 : idx 0 = (0,0) := by decide
  have h1 : idx 1 = (0,1) := by decide
  have h2 : idx 2 = (1,0) := by decide
  have h3 : idx 3 = (1,1) := by decide
  have t0 := idx.symm_apply_eq.mpr h0.symm
  have t1 := idx.symm_apply_eq.mpr h1.symm
  have t2 := idx.symm_apply_eq.mpr h2.symm
  have t3 := idx.symm_apply_eq.mpr h3.symm
  have hn : -(1 : Fin 2) = 1 := by decide
  let e : ((Fin 2 × Fin 2) → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) := { toFun := fun v => wal (v ∘ idx), invFun := fun v j => wal v (idx.symm j) / 4, left_inv := by intro v; funext j; rcases j with ⟨a,b⟩; fin_cases a <;> fin_cases b <;> simp [wal,h0,h1,h2,h3,t0,t1,t2,t3,Function.comp_def] <;> ring, right_inv := by intro v; funext j; fin_cases j <;> simp [wal,h0,h1,h2,h3,t0,t1,t2,t3,Function.comp_def] <;> ring, map_add' := by intro v w; funext j; fin_cases j <;> simp [wal,idx] <;> ring, map_smul' := by intro a v; funext j; fin_cases j <;> simp [wal,idx] <;> ring }
  refine ⟨e, ?_, ?_⟩
  · intro v w; funext j; fin_cases j <;> simp [e,wal,h0,h1,h2,h3,hn,Function.comp_def,conv,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring
  · intro v; funext j; fin_cases j <;> simp [e,wal,h0,h1,h2,h3,hn,Function.comp_def,invStar,star_def] <;> ring
end OrbExample
open OrbExample
theorem OMA.solution : type_of% @OMA.S_mo_324683.main := by
  refine ⟨cyclic, klein, ?_⟩
  rintro ⟨P, ⟨p⟩, l, r, lz, rz, la, ra, comm, lb, rb⟩
  obtain ⟨h, hh⟩ := (rb p).2 (l 1 p)
  have dbl : ∀ x : Fin 2 × Fin 2, x+x=0 := by decide
  have he : l (1+1) p = l 0 p := calc
    l (1+1) p = l 1 (l 1 p) := la ..
    _ = l 1 (r h p) := congrArg (l 1) hh.symm
    _ = r h (l 1 p) := comm ..
    _ = r h (r h p) := congrArg (r h) hh.symm
    _ = r (h+h) p := (ra ..).symm
    _ = l 0 p := by rw [dbl, rz, lz]
  exact (by decide : (1+1 : Fin 4) ≠ 0) ((lb p).1 he)
