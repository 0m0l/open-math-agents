import Mathlib

/-!
# Hom out of a limit versus Hom out of a pro-object
Source: https://mathoverflow.net/questions/172173

The asker (first question, about Exp. XIII of SGA 1) believes that for an object `c` of a category
`C` and a pro-object `p` (an inverse system in `C`), one has `Hom_C (lim p, c) = Hom_{Pro C} (p, c)`.
Since `Hom_{Pro C} (p, c) = colim_n Hom_C (p_n, c)`, the canonical comparison map
`colim_n Hom (p_n, c) → Hom (lim p, c)` (precompose with the projection `lim p → p_n`) is the
claim in question.  This fails already in `C = Type` for a sequential inverse system: there is
`p : ℕᵒᵖ ⥤ Type` and a set `c` such that some map `lim p → c` does not factor through any
projection `lim p → p_n`, i.e. the comparison map from `Σ n, (p_n → c)` (which surjects onto
`colim_n Hom (p_n, c)`) to `Hom (lim p, c)` is not surjective, where `lim p` is the set of
compatible families `p.sections`.
-/

namespace OMA.S_mo_172173

open CategoryTheory Opposite

theorem main : ∃ (p : ℕᵒᵖ ⥤ Type) (c : Type),
    ¬ Function.Surjective
      (fun (g : (n : ℕ) × (p.obj (op n) → c)) (s : p.sections) => g.2 (s.1 (op g.1))) := by
  sorry

end OMA.S_mo_172173
