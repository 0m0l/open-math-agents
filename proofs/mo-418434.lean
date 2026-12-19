import OMAStatements.S_mo_418434

/-!
Counterexample: the identity monad on the one-object category `SingleObj ℕ`
(morphisms are natural numbers, composition is multiplication) and the natural
transformation `α` with component `2`. The trivial algebra `𝟙` is sent to `2`,
whose unit law would force `2 = 1`.
-/

-- The same counterexample, applied in one term; the shared monad-law goal ?m is closed by rfl.
open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418434.main) := fun H => by
  refine nomatch (H (SingleObj ℕ) _ _ (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) ?m ?m ⟨fun _ => (2 : ℕ), fun _ _ => Nat.mul_comm 2⟩ () (𝟙 _) ⟨rfl, rfl⟩).1
  and_intros <;> intro <;> rfl
