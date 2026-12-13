import OMAStatements.S_mo_348612
import Mathlib

namespace P14mo348612
open OMA.S_mo_348612 MonoidAlgebra

theorem n01 : (1 : Equiv.Perm (Fin 3)) ≠ σ := by decide
theorem n02 : (1 : Equiv.Perm (Fin 3)) ≠ σ * σ := by decide
theorem n03 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap (0 : Fin 3) 1 := by decide
theorem n04 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap (1 : Fin 3) 2 := by decide
theorem n05 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap (2 : Fin 3) 0 := by decide
theorem n10 : σ ≠ (1 : Equiv.Perm (Fin 3)) := by decide
theorem n12 : σ ≠ σ * σ := by decide
theorem n13 : σ ≠ Equiv.swap (0 : Fin 3) 1 := by decide
theorem n14 : σ ≠ Equiv.swap (1 : Fin 3) 2 := by decide
theorem n15 : σ ≠ Equiv.swap (2 : Fin 3) 0 := by decide
theorem n20 : σ * σ ≠ (1 : Equiv.Perm (Fin 3)) := by decide
theorem n21 : σ * σ ≠ σ := by decide
theorem n23 : σ * σ ≠ Equiv.swap (0 : Fin 3) 1 := by decide
theorem n24 : σ * σ ≠ Equiv.swap (1 : Fin 3) 2 := by decide
theorem n25 : σ * σ ≠ Equiv.swap (2 : Fin 3) 0 := by decide
theorem n30 : Equiv.swap (0 : Fin 3) 1 ≠ (1 : Equiv.Perm (Fin 3)) := by decide
theorem n31 : Equiv.swap (0 : Fin 3) 1 ≠ σ := by decide
theorem n32 : Equiv.swap (0 : Fin 3) 1 ≠ σ * σ := by decide
theorem n34 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap (1 : Fin 3) 2 := by decide
theorem n35 : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap (2 : Fin 3) 0 := by decide
theorem n40 : Equiv.swap (1 : Fin 3) 2 ≠ (1 : Equiv.Perm (Fin 3)) := by decide
theorem n41 : Equiv.swap (1 : Fin 3) 2 ≠ σ := by decide
theorem n42 : Equiv.swap (1 : Fin 3) 2 ≠ σ * σ := by decide
theorem n43 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 1 := by decide
theorem n45 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (2 : Fin 3) 0 := by decide
theorem n50 : Equiv.swap (2 : Fin 3) 0 ≠ (1 : Equiv.Perm (Fin 3)) := by decide
theorem n51 : Equiv.swap (2 : Fin 3) 0 ≠ σ := by decide
theorem n52 : Equiv.swap (2 : Fin 3) 0 ≠ σ * σ := by decide
theorem n53 : Equiv.swap (2 : Fin 3) 0 ≠ Equiv.swap (0 : Fin 3) 1 := by decide
theorem n54 : Equiv.swap (2 : Fin 3) 0 ≠ Equiv.swap (1 : Fin 3) 2 := by decide

theorem enum (h : Equiv.Perm (Fin 3)) : h = 1 ∨ h = σ ∨ h = σ * σ ∨ h = Equiv.swap 0 1 ∨
    h = Equiv.swap 1 2 ∨ h = Equiv.swap 2 0 := by
  revert h
  decide

theorem c1 : σ * Equiv.swap 0 1 * σ⁻¹ = Equiv.swap 1 2 := by decide
theorem c2 : σ * Equiv.swap 1 2 * σ⁻¹ = Equiv.swap 2 0 := by decide

def ind (x : Equiv.Perm (Fin 3)) : Prop := x = Equiv.swap 0 1 ∨ x = Equiv.swap 1 2 ∨ x = Equiv.swap 2 0

instance : DecidablePred ind := fun x => by unfold ind; infer_instance

theorem ind_conj : ∀ h : Equiv.Perm (Fin 3), (ind (σ⁻¹ * h) ↔ ind (h * σ⁻¹)) := by
  unfold ind
  decide

theorem t_coeff (x : Equiv.Perm (Fin 3)) : t.coeff x = if ind x then 1 else 0 := by
  unfold ind
  rcases enum x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [t, e, coeff_single, Finsupp.single_apply, n01, n02, n03, n04, n05, n10, n12, n13, n14, n15, n20, n21, n23, n24, n25, n30, n31, n32, n34, n35, n40, n41, n42, n43, n45, n50, n51, n52, n53, n54]

theorem t_comm : e σ * t = t * e σ := by
  ext h
  rw [coeff_single_mul_apply, coeff_mul_single_apply, t_coeff, t_coeff]
  by_cases hh : ind (σ⁻¹ * h)
  · rw [if_pos hh, if_pos ((ind_conj h).mp hh)]
  · rw [if_neg hh, if_neg (fun h' => hh ((ind_conj h).mpr h'))]
    simp

theorem decomp (f : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (hc : e σ * f = f * e σ) :
    f = f.coeff 1 • e 1 + f.coeff σ • e σ + f.coeff (σ * σ) • e (σ * σ) +
      f.coeff (Equiv.swap 0 1) • t := by
  have k : ∀ y, f.coeff (σ⁻¹ * y) = f.coeff (y * σ⁻¹) := by
    intro y
    have := congrArg (fun x => x.coeff y) hc
    simpa [e] using this
  have k1 : f.coeff (Equiv.swap 0 1) = f.coeff (Equiv.swap 1 2) := by
    have := k (σ * Equiv.swap 0 1)
    rwa [inv_mul_cancel_left, c1] at this
  have k2 : f.coeff (Equiv.swap 1 2) = f.coeff (Equiv.swap 2 0) := by
    have := k (σ * Equiv.swap 1 2)
    rwa [inv_mul_cancel_left, c2] at this
  ext h
  rcases enum h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [t, e, coeff_single, Finsupp.single_apply, n01, n02, n03, n04, n05, n10, n12, n13, n14, n15, n20, n21, n23, n24, n25, n30, n31, n32, n34, n35, n40, n41, n42, n43, n45, n50, n51, n52, n53, n54, k1, k2]

end P14mo348612

open P14mo348612 OMA.S_mo_348612 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_348612.main := by
  refine ⟨?_, ?_⟩
  · intro f
    constructor
    · intro hc
      rw [decomp f hc]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
        apply Submodule.smul_mem <;> apply Submodule.subset_span <;> simp
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp [e]
        · rfl
        · simp [e, mul_assoc]
        · exact t_comm
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
      | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun x => x.coeff 1) hg
    have h1 := congrArg (fun x => x.coeff σ) hg
    have h2 := congrArg (fun x => x.coeff (σ * σ)) hg
    have h3 := congrArg (fun x => x.coeff (Equiv.swap 0 1)) hg
    simp [Fin.sum_univ_four, t, e, coeff_single, Finsupp.single_apply, n01, n02, n03, n04, n05, n10, n12, n13, n14, n15, n20, n21, n23, n24, n25, n30, n31, n32, n34, n35, n40, n41, n42, n43, n45, n50, n51, n52, n53, n54] at h0 h1 h2 h3
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
