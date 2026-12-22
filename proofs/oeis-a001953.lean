import OMAStatements.S_oeis_a001953

/-!
Kimberling's two tail estimates in luciusacarr's formalization give
incompatible bounds on the same constant at n = 1 and n = 2.
The earlier disproofs by SSmurf and luciusacarr bound the zeta value directly.
-/

open OMA.S_oeis_a001953

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001953.main) := by
  intro h
  have lo : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hi : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨f, g⟩ : a 1 = 2 ∧ a 2 = 3 := by
    constructor <;> unfold a <;> rw [Nat.floor_eq_iff (by positivity)] <;>
      norm_num <;> constructor <;> linarith
  have lower := (h 1 (by decide)).2
  have upper := (h 2 (by decide)).1
  norm_num [s, f, g, show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide] at lower upper
  linarith
