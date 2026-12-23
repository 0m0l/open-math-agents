import OMAStatements.S_mo_271750
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

namespace OMA.SymplecticProof

open OMA.S_mo_271750

private abbrev E := Fin 4 → ℂ

private lemma coordinates (u v : E) :
    sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [sympForm, sympJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

private def form : LinearMap.BilinForm ℂ E :=
  LinearMap.mk₂ ℂ sympForm
    (by intros; simp [coordinates, Pi.add_apply]; ring)
    (by intros; simp [coordinates, Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; simp [coordinates, Pi.add_apply]; ring)
    (by intros; simp [coordinates, Pi.smul_apply, smul_eq_mul]; ring)

private lemma alternating (u : E) : sympForm u u = 0 := by
  rw [coordinates]
  ring

private lemma separating (u : E) (h : ∀ v : E, sympForm u v = 0) : u = 0 := by
  have h0 := h (Pi.single 3 1)
  have h1 := h (Pi.single 2 1)
  have h2 := h (Pi.single 1 1)
  have h3 := h (Pi.single 0 1)
  norm_num [coordinates, Pi.single_apply, Fin.ext_iff, Fin.val_ofNat] at h0 h1 h2 h3
  ext i
  fin_cases i <;> assumption

private lemma reflexive : form.IsRefl :=
  (show LinearMap.IsAlt form from alternating).isRefl

private lemma nondegenerate : form.Nondegenerate := by
  refine ⟨separating, ?_⟩
  intro v hv
  exact separating v (fun u => reflexive u v (hv u))

private lemma orthogonal_eq (V : Submodule ℂ E) : form.orthogonal V = sympOrth V := by
  ext v
  rfl

private lemma fixed_plane :
    sympOrth (Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set E)) =
      Submodule.span ℂ ({Pi.single 0 (1 : ℂ), Pi.single 1 (1 : ℂ)} : Set E) := by
  let e (i : Fin 4) : E := Pi.single i 1
  let W : Submodule ℂ E := Submodule.span ℂ {e 0, e 1}
  change sympOrth W = W
  ext v
  change (∀ u ∈ W, sympForm u v = 0) ↔ v ∈ W
  constructor
  · intro h
    have h3 := h (e 0) (Submodule.subset_span (by simp))
    have h2 := h (e 1) (Submodule.subset_span (by simp))
    norm_num [e, coordinates, Pi.single_apply, Fin.ext_iff, Fin.val_ofNat] at h2 h3
    apply Submodule.mem_span_pair.mpr
    refine ⟨v 0, v 1, ?_⟩
    ext i
    fin_cases i <;>
      norm_num [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.ext_iff, Fin.val_ofNat] <;> first | exact h2.symm | exact h3.symm
  · intro hv u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hu
    norm_num [coordinates, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Fin.ext_iff, Fin.val_ofNat]

end OMA.SymplecticProof

open OMA.S_mo_271750 OMA.SymplecticProof in
theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  refine ⟨?_, ?_, alternating, separating, ?_, fixed_plane⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sympJ, Matrix.transpose_apply, Matrix.neg_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sympJ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · intro V
    constructor
    · have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal reflexive V
      have hbot : V ⊓ form.orthogonal ⊤ = ⊥ := by
        rw [LinearMap.BilinForm.orthogonal_top_eq_bot nondegenerate, inf_bot_eq]
      rw [congrArg (fun W : Submodule ℂ E => Module.finrank ℂ W) hbot,
        finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h
      rw [← congrArg (fun W : Submodule ℂ E => Module.finrank ℂ W) (orthogonal_eq V)]
      exact h
    · simpa only [orthogonal_eq] using
        LinearMap.BilinForm.orthogonal_orthogonal nondegenerate reflexive V
