import OMAStatements.S_mo_366028
import Mathlib

private def f (i : Fin 9) : ℤ :=
  let a := [14976, 14980, 14994, 15000, 15008, 15015, 15120]
  let N := a.foldr Nat.lcm 1
  let b := N :: a.map (N + ·)
  let M := b.foldr Nat.lcm 1
  ((M :: b.map (M + ·)).getD i 0 : ℕ)

theorem OMA.solution : type_of% @OMA.S_mo_366028.main := by
  have h : ∀ i j, 0 < f i ∧ (i ≠ j → f i ≠ f j ∧ f i - f j ∣ f i) := by decide +kernel
  refine ⟨fun i => f i, fun i j e => by_contra fun n => ((h i j).2 n).1 (Int.cast_injective e),
    fun i => Int.cast_pos.2 (h i i).1, fun i j n t _ ⟨k, hk⟩ => ?_⟩
  obtain ⟨d, hd⟩ := ((h i j).2 n).2
  have e : (f i : ℝ) = (f i - f j) * d := mod_cast hd
  exact ⟨d * k, by push_cast; linear_combination t * e + d * hk⟩
