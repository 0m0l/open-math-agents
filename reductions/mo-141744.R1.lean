import OMAStatements.S_mo_141744

/-!
# Reduction mo-141744.R1: an odd edge, and the edges divisible by 3

Two elementary facts about a perfect cuboid `(a, b, c)` with face diagonals `x, y, z` and space
diagonal `R` are proved in `main`:

* descent by 2: if `a, b, c` are all even, then so are `x, y, z, R` (their squares are even), and
  halving everything gives a smaller perfect cuboid; so some perfect cuboid has an odd edge, and by
  the symmetry of the conditions we may take `a` odd;
* modulo 3: a square is `0` or `1 (mod 3)`, so in each Pythagorean face `a² + b² = x²`, `a² + c² = y²`,
  `b² + c² = z²` one of the two legs is divisible by 3; hence `3 ∣ a`, or `3 ∣ b` and `3 ∣ c`.

What is left is the non-existence of perfect cuboids with an odd edge `a`, in the two cases:

* `H1`: `a` odd and `3 ∣ a`;
* `H2`: `a` odd, `3 ∣ b` and `3 ∣ c`.
-/

namespace OMA.R_mo_141744_R1

/-- No perfect cuboid has an odd edge `a` divisible by 3. -/
def H1 : Prop :=
  ¬ ∃ a b c x y z R : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ a % 2 = 1 ∧ 3 ∣ a

/-- No perfect cuboid has an odd edge `a` and the two other edges divisible by 3. -/
def H2 : Prop :=
  ¬ ∃ a b c x y z R : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ a % 2 = 1 ∧ 3 ∣ b ∧ 3 ∣ c

theorem sq_mod_three (a : ℕ) : a ^ 2 % 3 = 0 ∨ a ^ 2 % 3 = 1 := by
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    simp [Nat.pow_mod, h]

theorem sq_mod_three_ne (a : ℕ) (h : ¬ 3 ∣ a) : a ^ 2 % 3 = 1 := by
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h | h <;> simp [Nat.pow_mod, h]

/-- In a Pythagorean triple one leg is divisible by 3. -/
theorem three_dvd_leg {a b x : ℕ} (h : a ^ 2 + b ^ 2 = x ^ 2) : 3 ∣ a ∨ 3 ∣ b := by
  by_contra hc
  push_neg at hc
  have ha := sq_mod_three_ne a hc.1
  have hb := sq_mod_three_ne b hc.2
  have hx := sq_mod_three x
  omega

theorem two_dvd_of_sq {x : ℕ} (h : 2 ∣ x ^ 2) : 2 ∣ x :=
  Nat.prime_two.dvd_of_dvd_pow h

/-- Descent by 2: some perfect cuboid has an odd edge. -/
theorem odd_edge : ∀ a b c x y z R : ℕ, 0 < a → 0 < b → 0 < c →
    a ^ 2 + b ^ 2 = x ^ 2 → a ^ 2 + c ^ 2 = y ^ 2 → b ^ 2 + c ^ 2 = z ^ 2 →
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 →
    ∃ a b c x y z R : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
      a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ (a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b c x y z R ha hb hc e1 e2 e3 e4
    by_cases hodd : a % 2 = 1 ∨ b % 2 = 1 ∨ c % 2 = 1
    · exact ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, hodd⟩
    · obtain ⟨a', rfl⟩ : 2 ∣ a := by omega
      obtain ⟨b', rfl⟩ : 2 ∣ b := by omega
      obtain ⟨c', rfl⟩ : 2 ∣ c := by omega
      obtain ⟨x', rfl⟩ : 2 ∣ x := two_dvd_of_sq ⟨2 * a' ^ 2 + 2 * b' ^ 2, by rw [← e1]; ring⟩
      obtain ⟨y', rfl⟩ : 2 ∣ y := two_dvd_of_sq ⟨2 * a' ^ 2 + 2 * c' ^ 2, by rw [← e2]; ring⟩
      obtain ⟨z', rfl⟩ : 2 ∣ z := two_dvd_of_sq ⟨2 * b' ^ 2 + 2 * c' ^ 2, by rw [← e3]; ring⟩
      obtain ⟨R', rfl⟩ : 2 ∣ R :=
        two_dvd_of_sq ⟨2 * a' ^ 2 + 2 * b' ^ 2 + 2 * c' ^ 2, by rw [← e4]; ring⟩
      ring_nf at e1 e2 e3 e4
      exact ih a' (by omega) b' c' x' y' z' R' (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_mo_141744.main := by
  rintro h1 h2 ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4⟩
  obtain ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, hodd⟩ :=
    odd_edge a b c x y z R ha hb hc e1 e2 e3 e4
  -- put the odd edge first
  obtain ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, hodd⟩ :
      ∃ a b c x y z R : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
        a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 ∧ a % 2 = 1 := by
    rcases hodd with h | h | h
    · exact ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, h⟩
    · exact ⟨b, a, c, x, z, y, R, hb, ha, hc, by rw [← e1]; ring, e3, e2,
        by rw [← e4]; ring, h⟩
    · exact ⟨c, b, a, z, y, x, R, hc, hb, ha, by rw [← e3]; ring, by rw [← e2]; ring,
        by rw [← e1]; ring, by rw [← e4]; ring, h⟩
  by_cases h3 : 3 ∣ a
  · exact h1 ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, hodd, h3⟩
  · have hb3 : 3 ∣ b := (three_dvd_leg e1).resolve_left h3
    have hc3 : 3 ∣ c := (three_dvd_leg e2).resolve_left h3
    exact h2 ⟨a, b, c, x, y, z, R, ha, hb, hc, e1, e2, e3, e4, hodd, hb3, hc3⟩

end OMA.R_mo_141744_R1
