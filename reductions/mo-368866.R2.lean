import OMAStatements.S_mo_368866

/-!
# mo-368866, R2: 3-adic descent for x^2 + y^3 = z!

Target: every solution of x^2 + y^3 = z! in natural numbers has z <= 21
(the largest known solution is 6389296200^2 + 2173500^3 = 21!; OEIS A273553).

For z >= 9 we have 81 | z!, and a 3-adic analysis of x^2 + y^3 modulo 3 and 9 shows:

* squares are 0 or 1 mod 3 and y^3 = y mod 3, so either 3 does not divide x and
  y = 2 (mod 3), or 3 divides both x and y;
* if x = 3a and y = 3b, then 9 a^2 + 27 b^3 = 0 (mod 81), i.e. a^2 + 3 b^3 = 0 (mod 9),
  which forces 3 | a and 3 | b; hence x = 9u, y = 9w and x^2 + y^3 = 81 (u^2 + 9 w^3).

So the problem splits into the 3-adic unit branch H1 (3 does not divide x, y = 2 mod 3) and
the descended branch H2, where the equation becomes 81 (u^2 + 9 w^3) = z!. The known
solution for z = 21 lies in the descended branch.  This is the 3-adic companion of the
2-adic split in R1.
-/

namespace OMA.R_mo_368866_R2

/-- Unit branch: 3 does not divide x and y = 2 (mod 3). -/
def H1 : Prop := ∀ x y z : ℕ, x % 3 ≠ 0 → y % 3 = 2 → x ^ 2 + y ^ 3 = z.factorial → z ≤ 21

/-- Descended branch: 81 (u^2 + 9 w^3) = z! forces z <= 21. -/
def H2 : Prop := ∀ u w z : ℕ, 81 * (u ^ 2 + 9 * w ^ 3) = z.factorial → z ≤ 21

/-- Residues modulo 3 of a solution of x^2 + y^3 = 0 (mod 3). -/
theorem mod_three (x y : ℕ) (h : (x ^ 2 + y ^ 3) % 3 = 0) :
    (x % 3 ≠ 0 ∧ y % 3 = 2) ∨ (x % 3 = 0 ∧ y % 3 = 0) := by
  have hx := Nat.pow_mod x 2 3
  have hy := Nat.pow_mod y 3 3
  rw [Nat.add_mod, hx, hy] at h
  have h1 : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hx3 : x % 3 <;> interval_cases hy3 : y % 3 <;> simp_all

/-- Residues modulo 9: a^2 + 3 b^3 = 0 (mod 9) forces 3 | a and 3 | b. -/
theorem mod_nine (a b : ℕ) (h : (a ^ 2 + 3 * b ^ 3) % 9 = 0) :
    a % 3 = 0 ∧ b % 3 = 0 := by
  have ha := Nat.pow_mod a 2 9
  have hb := Nat.pow_mod b 3 9
  rw [Nat.add_mod, Nat.mul_mod, hb, ha] at h
  have h1 : a % 9 < 9 := Nat.mod_lt _ (by norm_num)
  have h2 : b % 9 < 9 := Nat.mod_lt _ (by norm_num)
  interval_cases ha9 : a % 9 <;> interval_cases hb9 : b % 9 <;> simp_all <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_368866.main := by
  intro h1 h2 x y z h
  by_contra hz
  have hz' : 9 ≤ z := by omega
  have h81 : 81 ∣ z.factorial :=
    (show 81 ∣ (9 : ℕ).factorial by norm_num [Nat.factorial]).trans
      (Nat.factorial_dvd_factorial hz')
  have h3 : (x ^ 2 + y ^ 3) % 3 = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd ((show (3 : ℕ) ∣ 81 by norm_num).trans h81)
  rcases mod_three x y h3 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hz (h1 x y z hx hy h)
  · obtain ⟨a, rfl⟩ : ∃ a, x = 3 * a := ⟨x / 3, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, y = 3 * b := ⟨y / 3, by omega⟩
    have h9 : (a ^ 2 + 3 * b ^ 3) % 9 = 0 := by
      have e : (3 * a) ^ 2 + (3 * b) ^ 3 = 9 * (a ^ 2 + 3 * b ^ 3) := by ring
      rw [← h, e] at h81
      generalize a ^ 2 + 3 * b ^ 3 = t at h81 ⊢
      omega
    obtain ⟨ha, hb⟩ := mod_nine a b h9
    obtain ⟨u, rfl⟩ : ∃ u, a = 3 * u := ⟨a / 3, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 3 * w := ⟨b / 3, by omega⟩
    exact hz (h2 u w z (by rw [← h]; ring))

end OMA.R_mo_368866_R2
