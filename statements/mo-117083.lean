import Mathlib

/-! # Cameron-Martin like RKHS
Source: https://mathoverflow.net/questions/117083 -/

namespace OMA.S_mo_117083

/-- Work in the original Cameron–Martin RKHS, specified by its evaluation
map and its Brownian reproducing sections. The resulting function space is
parametrized without redundancy by the indicated closed Hilbert subspace;
its norm is the norm of the unique parameter. -/
theorem main :
    ∀ {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (eval : H →ₗ[ℝ] (NNReal → ℝ)) (k : NNReal → H),
      (∀ h t, eval h t = inner ℝ (k t) h) →
      (∀ s t, eval (k s) t = (↑(min s t) : ℝ)) →
      ∀ f : X → NNReal,
      let V := (Submodule.span ℝ (Set.range (k ∘ f))).topologicalClosure
      let A : V →ₗ[ℝ] (X → ℝ) :=
        { toFun := fun h x => eval (h : H) (f x)
          map_add' := by intro a b; funext x; exact congrFun (eval.map_add (a : H) (b : H)) (f x)
          map_smul' := by intro c a; funext x; exact congrFun (eval.map_smul c (a : H)) (f x) }
      Function.Injective A ∧ CompleteSpace V ∧
        ∃ sections : X → V,
          (∀ x, (sections x : H) = k (f x)) ∧
          (∀ x y, A (sections x) y = (↑(min (f x) (f y)) : ℝ)) ∧
          (∀ h x, A h x = inner ℝ (sections x) h) ∧
          (∀ x, Continuous (fun h : V => A h x)) := by sorry

end OMA.S_mo_117083
