import OMAStatements.S_mo_347176
import Mathlib

namespace OMA.P347176
open OMA.S_mo_347176 Submodule

abbrev E := EuclideanSpace ℝ (Fin 6)

/-- The real plane underlying the complex line through `(1, 2, 3)`. -/
noncomputable def u : E := !₂[1,0,2,0,3,0]

noncomputable def v : E := !₂[0,1,0,2,0,3]

noncomputable def W : Submodule ℝ E := span ℝ {u, v}

lemma top (a b c d : E) (f : E → Fin 6 → ℝ)
    (h : ∀ x, x = f x 0 • a + f x 1 • b + (f x 2 • c + f x 3 • d)
      + (f x 4 • u + f x 5 • v)) :
    span ℝ {a, b} ⊔ span ℝ {c, d} ⊔ W = ⊤ :=
  eq_top_iff.2 fun x _ => mem_sup.2 ⟨_, mem_sup.2
    ⟨_, mem_span_pair.2 ⟨_, _, rfl⟩, _, mem_span_pair.2 ⟨_, _, rfl⟩, rfl⟩,
    _, mem_span_pair.2 ⟨_, _, rfl⟩, (h x).symm⟩

lemma key : ∀ i j : Fin 4, i < j → planes i ⊔ planes j ⊔ W = ⊤ := by
  have k01 : planes 0 ⊔ planes 1 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 0 - x 4 / 3, x 1 - x 5 / 3, x 2 - 2 * x 4 / 3, x 3 - 2 * x 5 / 3, x 4 / 3, x 5 / 3])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  have k02 : planes 0 ⊔ planes 2 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 0 - x 2 / 2, x 1 - x 3 / 2, x 4 - 3 * x 2 / 2, x 5 - 3 * x 3 / 2, x 2 / 2, x 3 / 2])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  have k03 : planes 0 ⊔ planes 3 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 0 + x 4 - 2 * x 2, x 1 + x 5 - 2 * x 3, 3 * x 2 - 2 * x 4, 3 * x 3 - 2 * x 5, x 4 - x 2, x 5 - x 3])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  have k12 : planes 1 ⊔ planes 2 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 2 - 2 * x 0, x 3 - 2 * x 1, x 4 - 3 * x 0, x 5 - 3 * x 1, x 0, x 1])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  have k13 : planes 1 ⊔ planes 3 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 2 - (x 0 + x 4) / 2, x 3 - (x 1 + x 5) / 2, (3 * x 0 - x 4) / 2, (3 * x 1 - x 5) / 2, (x 4 - x 0) / 2, (x 5 - x 1) / 2])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  have k23 : planes 2 ⊔ planes 3 ⊔ W = ⊤ := top _ _ _ _ (fun x => ![x 4 + x 0 - 2 * x 2, x 5 + x 1 - 2 * x 3, 2 * x 0 - x 2, 2 * x 1 - x 3, x 2 - x 0, x 3 - x 1])
    fun x => by ext m; fin_cases m <;> simp [u, v] <;> ring
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact k01
    | exact k02
    | exact k03
    | exact k12
    | exact k13
    | exact k23

end OMA.P347176

open OMA.S_mo_347176 OMA.P347176 Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_347176.main := by
  have hW : Module.finrank ℝ W = 2 := by
    have := finrank_span_eq_card (R := ℝ) (b := ![u, v])
      (LinearIndependent.pair_iff.2 fun s t h => by
        have h0 := congrArg (fun v : E => v 0) h
        have h1 := congrArg (fun v : E => v 1) h
        simpa [u, v] using And.intro h0 h1)
    rwa [Matrix.range_cons_cons_empty] at this
  have h := finrank_add_finrank_orthogonal W
  refine ⟨fun _ => 0, fun _ => 0, Wᗮ, differentiable_const _, differentiable_const _, ?_, ?_, ?_⟩
  · have h6 : Module.finrank ℝ E = 6 := by simp
    rw [hW, h6] at h
    exact Nat.add_left_cancel (h : 2 + _ = 2 + 4)
  · intro i j hij
    rw [orthogonal_orthogonal]
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · rw [sup_comm (planes i)]; exact key j i h
  · intro z a b hmem
    have := (mem_orthogonal _ _).1 hmem u (subset_span (by simp))
    simp [PiLp.inner_apply, Fin.sum_univ_six, a, b, u] at this
    norm_num at this
