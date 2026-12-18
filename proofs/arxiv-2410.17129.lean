import OMAStatements.S_arxiv_2410_17129
import Mathlib

namespace A241017129
open OMA.S_arxiv_2410_17129

theorem final :
    ∀ n : ℕ, 1 ≤ n →
      ∃ e : PresentedGroup (relDA n) ≃* PresentedGroup (relBS n),
        e (PresentedGroup.of 0) = PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ ∧
        e (PresentedGroup.of 1) = PresentedGroup.of 1 := by
  intro n _
  have relB : (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n *
      (PresentedGroup.of 1 * PresentedGroup.of 0 ^ n * (PresentedGroup.of 1)⁻¹)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem (rels := relBS n) (Set.mem_singleton _)
    simpa [PresentedGroup.of] using this
  have relA : ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n *
      ((PresentedGroup.of 1 * PresentedGroup.of 0) ^ n)⁻¹ = 1 := by
    have := PresentedGroup.one_of_mem (rels := relDA n) (Set.mem_singleton _)
    simpa [PresentedGroup.of] using this
  let f : Fin 2 → PresentedGroup (relBS n) :=
    ![PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹, PresentedGroup.of 1]
  let g : Fin 2 → PresentedGroup (relDA n) :=
    ![PresentedGroup.of 0 * PresentedGroup.of 1, PresentedGroup.of 1]
  have hf : ∀ r ∈ relDA n, FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [relDA, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, inv_mul_cancel_right]
    rw [show (PresentedGroup.of 1 * (PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹) :
        PresentedGroup (relBS n)) = PresentedGroup.of 1 * PresentedGroup.of 0 *
        (PresentedGroup.of 1)⁻¹ by group, conj_pow]
    exact relB
  have hg : ∀ r ∈ relBS n, FreeGroup.lift g r = 1 := by
    intro r hr
    simp only [relBS, Set.mem_singleton_iff] at hr
    subst hr
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, g, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← conj_pow]
    rw [show (PresentedGroup.of 1 * (PresentedGroup.of 0 * PresentedGroup.of 1) *
        (PresentedGroup.of 1)⁻¹ : PresentedGroup (relDA n)) =
        PresentedGroup.of 1 * PresentedGroup.of 0 by group]
    exact relA
  let φ := PresentedGroup.toGroup hf
  let ψ := PresentedGroup.toGroup hg
  have h1 : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;> simp [φ, ψ, PresentedGroup.toGroup.of, f, g]
  have h2 : φ.comp ψ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;> simp [φ, ψ, PresentedGroup.toGroup.of, f, g]
  refine ⟨MonoidHom.toMulEquiv φ ψ h1 h2, ?_, ?_⟩
  · show φ (PresentedGroup.of 0) = _
    simp [φ, PresentedGroup.toGroup.of, f]
  · show φ (PresentedGroup.of 1) = _
    simp [φ, PresentedGroup.toGroup.of, f]

end A241017129

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := A241017129.final
