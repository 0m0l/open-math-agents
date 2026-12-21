import OMAStatements.S_mo_357848

/-!
The four cubics in Henri Cohen's question give four pairs of inverse
cube classes on the single Mordell curve Y² = X³ + 9p². The two choices
of sign in the coordinate criterion also cover the points with X = 0.
If two distinct lines occur, the three-descent group law gives the others.
The remaining issue is whether exactly one line can occur.

Source: https://mathoverflow.net/questions/357848
The interpretation of the four lines is due to dan_fulea in answer 360881.
Formalization: @manolosake.
-/

namespace OMA.R_mo_357848_R2

open OMA.S_mo_357848 (Rep)

/-- A point on a diagonal cubic is equivalent to a point on the Mordell
curve with one of two specified nonzero cube coordinates. -/
theorem coordinate_correspondence :
  ∀ t a b d : ℚ, t ≠ 0 → a ≠ 0 → b ≠ 0 → d ^ 3 = 36 * a * b →
    ((∃ x y : ℚ, t = a * x ^ 3 + b * y ^ 3) ↔
      ∃ X Y : ℚ, Y ^ 2 = X ^ 3 + 9 * t ^ 2 ∧
        ((∃ u : ℚ, u ≠ 0 ∧ Y + 3 * t = 6 * a * u ^ 3) ∨
          (∃ v : ℚ, v ≠ 0 ∧ 3 * t - Y = 6 * b * v ^ 3))) := by
  intro t a b d ht ha hb hd
  constructor
  · rintro ⟨x, y, he⟩
    refine ⟨-d * x * y, 3 * (a * x ^ 3 - b * y ^ 3), ?_, ?_⟩
    · rw [he, show (-d * x * y) ^ 3 = -(d ^ 3) * x ^ 3 * y ^ 3 by ring, hd]
      ring
    · by_cases hx : x = 0
      · have hy : y ≠ 0 := by
          intro h
          simp [hx, h] at he
          exact ht he
        exact Or.inr ⟨y, hy, by rw [he]; ring⟩
      · exact Or.inl ⟨x, hx, by rw [he]; ring⟩
  · rintro ⟨X, Y, hE, h⟩
    have hc : X ^ 3 = (Y - 3 * t) * (Y + 3 * t) := by nlinarith [hE]
    rcases h with ⟨x, hx, hY⟩ | ⟨y, hy, hY⟩
    · refine ⟨x, -X / (d * x), ?_⟩
      rw [show Y = 6 * a * x ^ 3 - 3 * t by linarith] at hc
      rw [div_pow, mul_pow, show (-X) ^ 3 = -(X ^ 3) by ring, hd, hc]
      field_simp [ha, hb, hx]
      ring
    · refine ⟨-X / (d * y), y, ?_⟩
      rw [show Y = 3 * t - 6 * b * y ^ 3 by linarith] at hc
      rw [div_pow, mul_pow, show (-X) ^ 3 = -(X ^ 3) by ring, hd, hc]
      field_simp [ha, hb, hy]
      ring

/-- The rational Mordell curve meets a number of these descent lines
different from one. This is the arithmetic obstruction in the question. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 →
    let a : Fin 4 → ℚ := ![1, 2, 4, 9]
    let b : Fin 4 → ℚ := ![6, 3, 12, 18]
    ¬ ∃! i : Fin 4, ∃ X Y : ℚ, Y ^ 2 = X ^ 3 + 9 * (p : ℚ) ^ 2 ∧
      ((∃ u : ℚ, u ≠ 0 ∧ Y + 3 * p = 6 * a i * u ^ 3) ∨
        (∃ v : ℚ, v ≠ 0 ∧ 3 * p - Y = 6 * b i * v ^ 3))

/-- Rational points on two distinct diagonal cubics give points on all four.
This is the closure under addition in the two-dimensional descent space. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 →
    let a : Fin 4 → ℚ := ![1, 2, 4, 9]
    let b : Fin 4 → ℚ := ![6, 3, 12, 18]
    ∀ i j : Fin 4, i ≠ j → Rep (a i) (b i) p → Rep (a j) (b j) p →
      ∀ k : Fin 4, Rep (a k) (b k) p

theorem main : H1 → H2 → type_of% @OMA.S_mo_357848.main := by
  intro no_singleton two_give_four p hp hm
  let a : Fin 4 → ℚ := ![1, 2, 4, 9]
  let b : Fin 4 → ℚ := ![6, 3, 12, 18]
  let d : Fin 4 → ℚ := ![6, 6, 12, 18]
  let meets (i : Fin 4) := ∃ X Y : ℚ, Y ^ 2 = X ^ 3 + 9 * (p : ℚ) ^ 2 ∧
    ((∃ u : ℚ, u ≠ 0 ∧ Y + 3 * p = 6 * a i * u ^ 3) ∨
      (∃ v : ℚ, v ≠ 0 ∧ 3 * p - Y = 6 * b i * v ^ 3))
  have hcor (i : Fin 4) : Rep (a i) (b i) p ↔ meets i := by
    apply coordinate_correspondence p (a i) (b i) (d i)
    · exact_mod_cast hp.ne_zero
    · fin_cases i <;> norm_num [a]
    · fin_cases i <;> norm_num [b]
    · fin_cases i <;> norm_num [a, b, d]
  have hno : ¬ ∃! i : Fin 4, meets i := no_singleton p hp hm
  have all_of_one (i j : Fin 4) (hi : Rep (a i) (b i) p) : Rep (a j) (b j) p := by
    by_contra hj
    apply hno
    refine ⟨i, (hcor i).mp hi, ?_⟩
    intro k hk
    by_contra hki
    exact hj (two_give_four p hp hm k i hki ((hcor k).mpr hk) hi j)
  exact ⟨⟨all_of_one 0 1, all_of_one 1 0⟩, ⟨all_of_one 0 2, all_of_one 2 0⟩,
    ⟨all_of_one 0 3, all_of_one 3 0⟩⟩

end OMA.R_mo_357848_R2
