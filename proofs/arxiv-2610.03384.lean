import OMAStatements.S_arxiv_2610_03384
import Mathlib

open OMA.S_arxiv_2610_03384

universe u

theorem OMA.quatHelper (V : Type u) [AddCommGroup V] [Module ℝ V] :
    (∀ X : Fin 4 → V, I₁ (I₁ X) = -X ∧ I₂ (I₂ X) = -X ∧ I₃ (I₃ X) = -X ∧
      I₁ (I₂ X) = I₃ X ∧ I₂ (I₃ X) = I₁ X ∧ I₃ (I₁ X) = I₂ X) ∧
    (∀ (β : LinearMap.BilinForm ℝ V) (X Y : Fin 4 → V),
      metric β (I₁ X) (I₁ Y) = metric β X Y ∧ metric β (I₂ X) (I₂ Y) = metric β X Y ∧
      metric β (I₃ X) (I₃ Y) = metric β X Y) := by
  refine ⟨fun X => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun β X Y => ⟨?_, ?_, ?_⟩⟩
  all_goals first
    | (funext i; fin_cases i <;> simp [I₁, I₂, I₃])
    | (simp only [metric, I₁, I₂, I₃, Fin.sum_univ_four]
       simp
       abel)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03384.main :=
  fun V _ _ => OMA.quatHelper V
