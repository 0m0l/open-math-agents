import Mathlib

/-!
Source: https://mathoverflow.net/questions/457563
Credit: @Kay0k1

Conditional mapping-class obstruction for stabilized framings. For compatible ordinary and cylinder class groups, a nonidentity element of the ordinary kernel with a framed lift obstructs faithfulness whenever the framed cylinder kernel of forgetting is trivial. No geometric existence claim.
-/

namespace OMA.S_mo_457563

theorem main :
  ∀ (A B C D : Type) [Group A] [Group B] [Group C] [Group D]
    (stab : A →* B) (forget : A →* C) (u : B →* D) (v : C →* D),
    (∀ a, u (stab a) = v (forget a)) → Function.Injective u →
    (∃ c, c ≠ 1 ∧ v c = 1 ∧ c ∈ Set.range forget) → ¬ Function.Injective stab := by
  sorry

end OMA.S_mo_457563
