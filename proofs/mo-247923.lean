import OMAStatements.S_mo_247923
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  constructor
  · intro p hp hs
    let f : ℂ → A := fun z => 1 + (z - 1) • p
    have h1 : f 1 = 1 := by simp [f]
    have hm (z w : ℂ) : f (z * w) = f z * f w := by
      unfold f
      rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
        hp, smul_smul, add_assoc, ← add_smul, ← add_smul]
      congr 2
      ring
    refine ⟨h1, hm, ?_⟩
    intro z hz
    have hstar : star (f z) = f (star z) := by
      simp only [f, star_add, star_one, star_smul, star_sub, hs]
    change star (f z) * f z = 1 ∧ f z * star (f z) = 1
    rw [hstar, ← hm, ← hm, mul_comm z (star z), hz, h1]
    exact ⟨rfl, rfl⟩
  · intro p q _ _ hpq _ z
    rw [smul_add, mul_add, mul_one, add_mul, one_mul, smul_mul_assoc,
      mul_smul_comm, hpq, smul_zero, smul_zero, add_zero, add_assoc]
