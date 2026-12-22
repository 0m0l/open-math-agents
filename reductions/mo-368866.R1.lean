import OMAStatements.S_mo_368866

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_368866_R1

/-- If the cube contributes residue one modulo three or four, no square can
supply its additive inverse modulo that divisor of the factorial. -/
def H1 : Prop :=
  ∀ x y z : ℕ, 21 < z → (y % 3 = 1 ∨ y % 4 = 1) →
    x ^ 2 + y ^ 3 ≠ z.factorial

/-- The remaining case: neither of the two residue obstructions applies. -/
def H2 : Prop :=
  ∀ x y z : ℕ, 21 < z → y % 3 ≠ 1 → y % 4 ≠ 1 →
    x ^ 2 + y ^ 3 ≠ z.factorial

/-- Reduction to the two complementary residue cases. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_368866.main := by
  intro h1 h2 x y z heq
  by_contra hn
  have hz : 21 < z := by omega
  by_cases hy : y % 3 = 1 ∨ y % 4 = 1
  · exact h1 x y z hz hy heq
  · exact h2 x y z hz (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h)) heq

/-- The modular-obstruction case is unconditional. -/
theorem h1_proof : H1 := by
  intro x y z hz hy heq
  rcases hy with hy | hy
  · have hd : 3 ∣ z.factorial := Nat.dvd_factorial (by decide) (by omega)
    have hm := congrArg (fun n : ℕ => n % 3) heq
    change (x ^ 2 + y ^ 3) % 3 = z.factorial % 3 at hm
    have hc : y ^ 3 % 3 = (y % 3) ^ 3 % 3 := by apply Nat.pow_mod
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_mod, Nat.pow_mod, hc, hy] at hm
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hx with hx | hx | hx <;> norm_num [hx] at hm
  · have hd : 4 ∣ z.factorial := Nat.dvd_factorial (by decide) (by omega)
    have hm := congrArg (fun n : ℕ => n % 4) heq
    change (x ^ 2 + y ^ 3) % 4 = z.factorial % 4 at hm
    have hc : y ^ 3 % 4 = (y % 4) ^ 3 % 4 := by apply Nat.pow_mod
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.add_mod, Nat.pow_mod, hc, hy] at hm
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with hx | hx | hx | hx <;> norm_num [hx] at hm

end OMA.R_mo_368866_R1
