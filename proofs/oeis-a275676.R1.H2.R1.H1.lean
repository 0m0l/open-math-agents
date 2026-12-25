import OMAReductions.R_oeis_a275676_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

private theorem plane (x y : ℕ) (h : x % 3 = y % 3 ∨ (x+y) % 3 = 0) :
    ∃ a b : ℕ, a ≤ b ∧ 5*a^2 + b^2 = 5*x^2 + y^2 := by
  by_cases hxy : x ≤ y
  · exact ⟨x, y, hxy, rfl⟩
  rcases h with h|h
  · let a := (2*x+y)/3
    let b := (5*x-2*y)/3
    have ha : 3*a = 2*x+y := by unfold a; omega
    have hb : 3*b+2*y = 5*x := by unfold b; omega
    refine ⟨a, b, by omega, ?_⟩
    have eq : 5*(3*a)^2 + (3*b)^2 = 9*(5*x^2+y^2) := by
      rw [ha]
      nlinarith [congrArg (fun t : ℕ => t^2) hb,
        congrArg (fun t : ℕ => t * y) hb]
    nlinarith
  · let a := (2*x-y)/3
    let b := (5*x+2*y)/3
    have ha : 3*a + y = 2*x := by unfold a; omega
    have hb : 3*b = 5*x+2*y := by unfold b; omega
    refine ⟨a, b, by omega, ?_⟩
    have eq : 5*(3*a)^2 + (3*b)^2 = 9*(5*x^2+y^2) := by
      rw [hb]
      nlinarith [congrArg (fun t : ℕ => t^2) ha,
        congrArg (fun t : ℕ => t * y) ha]
    nlinarith

private theorem residue_three (x : ℕ) : x^2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0 < 3)
  interval_cases (x % 3) <;> decide

theorem OMA.solution : OMA.R_oeis_a275676_R1_H2_R1.H1 := by
  intro x y z h
  by_cases hy : x % 3 = y % 3 ∨ (x+y) % 3 = 0
  · obtain ⟨a,b,hab,e⟩ := plane x y hy
    exact ⟨a,b,z,hab,congrArg (· + z^2) e⟩
  by_cases hz : x % 3 = z % 3 ∨ (x+z) % 3 = 0
  · obtain ⟨a,b,hab,e⟩ := plane x z hz
    exact ⟨a,b,y,hab,by omega⟩
  have h1 := residue_three x
  have h2 := residue_three y
  have h3 := residue_three z
  split_ifs at h1 h2 h3 <;> omega
