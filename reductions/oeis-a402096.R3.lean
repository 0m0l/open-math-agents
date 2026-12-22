import OMAStatements.S_oeis_a402096

/-!
For squared step bounds up through 5 the component is confined to
the rectangle [-383,383] by [-268,268]. The certificate can use just
one quadrant since reflection toward it does not increase distance.
-/

namespace OMA.R_oeis_a402096_R3

open OMA.S_oeis_a402096

def H1 : Prop :=
  ∀ z : ℤ × ℤ, Relation.ReflTransGen (Adj 5) (0,0) z →
    z.1.natAbs ≤ 383 ∧ z.2.natAbs ≤ 268

def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → Set.Finite {z : ℤ × ℤ | Relation.ReflTransGen (Adj k) (0,0) z}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402096.main := by
  intro small big k
  by_cases large : 8 ≤ k
  · exact big k large
  have sub : ∀ a b, Adj k a b → Adj 5 a b := by
    rintro a b ⟨av,bv,h⟩
    refine ⟨av,bv,?_⟩
    have d : ∀ x y : ℤ, x^2 + y^2 < 8 → x^2 + y^2 ≤ 5 := by
      intro x y le
      have u : -2 ≤ x := by nlinarith [sq_nonneg y]
      have v : x ≤ 2 := by nlinarith [sq_nonneg y]
      have w : -2 ≤ y := by nlinarith [sq_nonneg x]
      have r : y ≤ 2 := by nlinarith [sq_nonneg x]
      interval_cases x <;> interval_cases y <;> (norm_num at le <;> norm_num)
    exact d _ _ (by omega)
  apply ((Set.finite_Icc (-383 : ℤ) 383).prod (Set.finite_Icc (-268 : ℤ) 268)).subset
  intro z h
  have path : Relation.ReflTransGen (Adj 5) (0,0) z := by
    change Relation.ReflTransGen (Adj k) (0,0) z at h
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (sub _ _ step)
  have := small z path
  change (-383 ≤ z.1 ∧ z.1 ≤ 383) ∧ -268 ≤ z.2 ∧ z.2 ≤ 268
  omega

end OMA.R_oeis_a402096_R3
