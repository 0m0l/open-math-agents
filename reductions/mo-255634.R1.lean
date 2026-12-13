import OMAStatements.S_mo_255634

/-!
Question de Ben W sur la fermeture d'une classe d'opérateurs.
Énoncé Lean de @jwr404. On ramène la question à l'uniformité de la
constante des témoins, en établissant la fermeture de chaque classe fixée.
Source: https://mathoverflow.net/questions/255634
-/
namespace OMA.R_mo_255634_R1

open OMA.S_mo_255634

def H1 : Prop := ∀ p : ℝ, 1 < p →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X],
      ∀ C : ℝ, 0 < C → IsClosed {T : X →L[ℝ] X | memAC p C T}

def H2 : Prop := ∀ p : ℝ, 1 < p →
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      ∃ C : ℝ, 0 < C ∧ ∀ T ∈ AInfty p X, memAC p C T

theorem main : H1 → H2 → type_of% @OMA.S_mo_255634.main := by
  intro hc h p hp X _ _ _
  obtain ⟨C, hC, hbound⟩ := h p hp (X := X)
  have heq : AInfty p X = {T : X →L[ℝ] X | memAC p C T} :=
    Set.ext fun T => ⟨hbound T, fun hT => ⟨C, hC, hT⟩⟩
  rw [heq]
  exact hc p hp C hC

end OMA.R_mo_255634_R1
