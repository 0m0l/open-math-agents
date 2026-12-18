import OMAStatements.S_oeis_a060464

-- Reduction oeis-a060464.R2 of A060464: Numbers that are not congruent to 4 or 5 mod 9.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Content: the mod 9 obstruction (only-if) is proved here, and every `n ≤ 74` of the statement is proved
-- here by an explicit sum-of-three-cubes table. What remains are the two open tails `n > 74`
-- (`H1` for multiples of 3, `H2` for the residues 1, 2, 7, 8 mod 9).

namespace OMA.R_oeis_a060464_R2

/-- Cubes are `0, 1, 8 (mod 9)`, so three of them never sum to `4` or `5 (mod 9)`. -/
private lemma key : ∀ a b c : ZMod 9, a ^ 3 + b ^ 3 + c ^ 3 ≠ 4 ∧ a ^ 3 + b ^ 3 + c ^ 3 ≠ 5 := by
  decide

private lemma finite : ∀ n : ℕ, n ≤ 74 → n % 9 = 4 ∨ n % 9 = 5 ∨ ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3 := by
  intro n hn
  let s : ℕ → ℤ × ℤ × ℤ := fun m =>
    match m with
    | 0 => (0, 0, 0)
    | 1 => (0, 0, 1)
    | 2 => (0, 1, 1)
    | 3 => (1, 1, 1)
    | 4 => (0, 0, 0)
    | 5 => (0, 0, 0)
    | 6 => (-1, -1, 2)
    | 7 => (0, -1, 2)
    | 8 => (0, 0, 2)
    | 9 => (0, 1, 2)
    | 10 => (1, 1, 2)
    | 11 => (-2, -2, 3)
    | 12 => (7, 10, -11)
    | 13 => (0, 0, 0)
    | 14 => (0, 0, 0)
    | 15 => (-1, 2, 2)
    | 16 => (-511, -1609, 1626)
    | 17 => (1, 2, 2)
    | 18 => (-1, -2, 3)
    | 19 => (0, -2, 3)
    | 20 => (1, -2, 3)
    | 21 => (-11, -14, 16)
    | 22 => (0, 0, 0)
    | 23 => (0, 0, 0)
    | 24 => (-2901096694, -15550555555, 15584139827)
    | 25 => (-1, -1, 3)
    | 26 => (0, -1, 3)
    | 27 => (0, 0, 3)
    | 28 => (0, 1, 3)
    | 29 => (1, 1, 3)
    | 30 => (-283059965, -2218888517, 2220422932)
    | 31 => (0, 0, 0)
    | 32 => (0, 0, 0)
    | 33 => (-2736111468807040, -8778405442862239, 8866128975287528)
    | 34 => (-1, 2, 3)
    | 35 => (0, 2, 3)
    | 36 => (1, 2, 3)
    | 37 => (0, -3, 4)
    | 38 => (1, -3, 4)
    | 39 => (117367, 134476, -159380)
    | 40 => (0, 0, 0)
    | 41 => (0, 0, 0)
    | 42 => (12602123297335631, 80435758145817515, -80538738812075974)
    | 43 => (2, 2, 3)
    | 44 => (-5, -7, 8)
    | 45 => (2, -3, 4)
    | 46 => (-2, 3, 3)
    | 47 => (6, 7, -8)
    | 48 => (-23, -26, 31)
    | 49 => (0, 0, 0)
    | 50 => (0, 0, 0)
    | 51 => (602, 659, -796)
    | 52 => (23961292454, 60702901317, -61922712865)
    | 53 => (-1, 3, 3)
    | 54 => (-7, -11, 12)
    | 55 => (1, 3, 3)
    | 56 => (-11, -21, 22)
    | 57 => (1, -2, 4)
    | 58 => (0, 0, 0)
    | 59 => (0, 0, 0)
    | 60 => (-1, -4, 5)
    | 61 => (0, -4, 5)
    | 62 => (2, 3, 3)
    | 63 => (0, -1, 4)
    | 64 => (0, 0, 4)
    | 65 => (0, 1, 4)
    | 66 => (1, 1, 4)
    | 67 => (0, 0, 0)
    | 68 => (0, 0, 0)
    | 69 => (2, -4, 5)
    | 70 => (11, 20, -21)
    | 71 => (-1, 2, 4)
    | 72 => (7, 9, -10)
    | 73 => (1, 2, 4)
    | 74 => (66229832190556, 283450105697727, -284650292555885)
    | _ => (0, 0, 0)

  have hs : (n : ℤ) = (s n).1 ^ 3 + (s n).2.1 ^ 3 + (s n).2.2 ^ 3 ∨ n % 9 = 4 ∨ n % 9 = 5 := by
    interval_cases n <;> decide
  rcases hs with h | h | h
  · exact Or.inr (Or.inr ⟨_, _, _, h⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
/-- Tail of the multiples of 3: every `n > 74` with `3 ∣ n` is a sum of three integer cubes. -/
def H1 : Prop :=
  ∀ n : ℕ, 74 < n → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

/-- Tail of the residues `1, 2, 7, 8 (mod 9)`: every such `n > 74` is a sum of three integer cubes. -/
def H2 : Prop :=
  ∀ n : ℕ, 74 < n → (n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 7 ∨ n % 9 = 8) →
    ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060464.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨x, y, z, h⟩
    have hn : (n : ZMod 9) = (x : ZMod 9) ^ 3 + (y : ZMod 9) ^ 3 + (z : ZMod 9) ^ 3 := by
      have := congrArg (Int.cast : ℤ → ZMod 9) h
      push_cast at this
      exact this
    constructor <;> intro hm
    · have h4 : ((n % 9 : ℕ) : ZMod 9) = 4 := by rw [hm]; rfl
      rw [ZMod.natCast_mod] at h4
      exact (key _ _ _).1 (hn.symm.trans h4)
    · have h5 : ((n % 9 : ℕ) : ZMod 9) = 5 := by rw [hm]; rfl
      rw [ZMod.natCast_mod] at h5
      exact (key _ _ _).2 (hn.symm.trans h5)
  · rintro ⟨h4, h5⟩
    by_cases hle : n ≤ 74
    · rcases finite n hle with h | h | h
      · exact absurd h h4
      · exact absurd h h5
      · exact h
    · have hgt : 74 < n := by omega
      by_cases h3 : n % 3 = 0
      · exact h1 n hgt h3
      · exact h2 n hgt (by omega)

end OMA.R_oeis_a060464_R2
