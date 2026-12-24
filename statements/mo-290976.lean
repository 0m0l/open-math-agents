import Mathlib

namespace OMA.S_mo_290976

open scoped Matrix RestrictedProduct
open Filter

abbrev Primes := {p : ℕ // p.Prime}
instance (p : Primes) : Fact p.val.Prime := ⟨p.property⟩

abbrev FiniteAdeles :=
  Πʳ p : Primes, [ℚ_[p.val], PadicInt.subring p.val]

abbrev Adeles := ℝ × FiniteAdeles
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) Adeles

noncomputable def unipotent (x : Adeles) : SL2 :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

-- MathOverflow question 290976 asks if only finitely many adelic conjugacy
-- orbits of rational elements can meet a compact subset.
-- The counterexample is for the connected reductive group SL₂ over ℚ.
-- The diagonal rational points used here have natural-prime upper-right entries.
theorem main :
    {p : ℕ | p.Prime}.Infinite ∧
    ∃ K : Set SL2, IsCompact K ∧
      (∀ p : Primes, ∃ g ∈ K, IsConj (unipotent (p.val : Adeles)) g) ∧
      ∀ p q : Primes, p ≠ q →
        ¬ IsConj (unipotent (p.val : Adeles)) (unipotent (q.val : Adeles)) := by
  sorry

end OMA.S_mo_290976
