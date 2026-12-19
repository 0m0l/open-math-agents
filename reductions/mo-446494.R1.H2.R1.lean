import OMAReductions.R_mo_446494_R1

-- Reduction mo-446494.R1.H2.R1 of step mo-446494.R1.H2
-- Credit: @TheBeems

/-!
# High denominators and a polynomial square for four cubes

Use the unscaled Hadamard coordinates `s`, `u`, `v`, and `w` of the four
summands. Two denominator bounds give a large power of three in `s` and in
one of the three other directions. The cubic identity is symmetric in
those three directions, so the latter witness can be placed in `u`.
Completing the square in `w` gives `R = u * v + s * w`. Its values satisfy
the required divisibility relation with `s` because `w` is integer-valued.
-/

namespace OMA.R_mo_446494_R1_H2_R1

open Polynomial

/-- A slope prime to three forces a high denominator in the sum coordinate. -/
def H1 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ n : ℤ, (α i).eval (z : ℚ) = (n : ℚ)) →
    (∑ i : Fin 4, α i ^ 3) = C (P : ℚ) * X + C (Q : ℚ) →
    ¬ (3 : ℤ) ∣ P →
    let s := α 0 + α 1 + α 2 + α 3
    ∃ j : ℕ, 33 ≤ j ∧ (3 : ℕ) ^ 14 ∣ (s.coeff j).den

/-- A slope prime to three forces a high denominator in a signed direction. -/
def H2 : Prop :=
  ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ n : ℤ, (α i).eval (z : ℚ) = (n : ℚ)) →
    (∑ i : Fin 4, α i ^ 3) = C (P : ℚ) * X + C (Q : ℚ) →
    ¬ (3 : ℤ) ∣ P →
    let u := α 0 + α 1 - α 2 - α 3
    let v := α 0 - α 1 + α 2 - α 3
    let w := α 0 - α 1 - α 2 + α 3
    ∃ j : ℕ, 53 ≤ j ∧
      ((3 : ℕ) ^ 23 ∣ (u.coeff j).den ∨
       (3 : ℕ) ^ 23 ∣ (v.coeff j).den ∨
       (3 : ℕ) ^ 23 ∣ (w.coeff j).den)

/-- The high denominators obstruct the square with its pointwise divisibility condition. -/
def H3 : Prop :=
  ∀ (s u v R : Polynomial ℚ) (P Q : ℤ),
    ¬ (3 : ℤ) ∣ P →
    (∀ z : ℤ, ∃ n : ℤ, s.eval (z : ℚ) = (n : ℚ)) →
    (∀ z : ℤ, ∃ n : ℤ, u.eval (z : ℚ) = (n : ℚ)) →
    (∀ z : ℤ, ∃ n : ℤ, v.eval (z : ℚ) = (n : ℚ)) →
    (∃ j : ℕ, 33 ≤ j ∧ (3 : ℕ) ^ 14 ∣ (s.coeff j).den) →
    (∃ j : ℕ, 53 ≤ j ∧ (3 : ℕ) ^ 23 ∣ (u.coeff j).den) →
    3 * R ^ 2 = 16 * s * (C (P : ℚ) * X + C (Q : ℚ)) - s ^ 4 -
      3 * s ^ 2 * (u ^ 2 + v ^ 2) + 3 * u ^ 2 * v ^ 2 →
    (∀ z : ℤ, ∃ n : ℤ,
      R.eval (z : ℚ) = (u * v).eval (z : ℚ) + s.eval (z : ℚ) * (n : ℚ)) →
    False

section

private theorem eval_add_int {p q : Polynomial ℚ}
    (hp : ∀ z : ℤ, ∃ n : ℤ, p.eval (z : ℚ) = (n : ℚ))
    (hq : ∀ z : ℤ, ∃ n : ℤ, q.eval (z : ℚ) = (n : ℚ)) :
    ∀ z : ℤ, ∃ n : ℤ, (p + q).eval (z : ℚ) = (n : ℚ) := by
  intro z
  obtain ⟨a, ha⟩ := hp z
  obtain ⟨b, hb⟩ := hq z
  exact ⟨a + b, by simp only [eval_add, ha, hb, Int.cast_add]⟩

private theorem eval_sub_int {p q : Polynomial ℚ}
    (hp : ∀ z : ℤ, ∃ n : ℤ, p.eval (z : ℚ) = (n : ℚ))
    (hq : ∀ z : ℤ, ∃ n : ℤ, q.eval (z : ℚ) = (n : ℚ)) :
    ∀ z : ℤ, ∃ n : ℤ, (p - q).eval (z : ℚ) = (n : ℚ) := by
  intro z
  obtain ⟨a, ha⟩ := hp z
  obtain ⟨b, hb⟩ := hq z
  exact ⟨a - b, by simp only [eval_sub, ha, hb, Int.cast_sub]⟩

private theorem cubic_obstruction (h3 : H3) (P Q : ℤ) (s u v w : Polynomial ℚ)
    (hP : ¬ (3 : ℤ) ∣ P)
    (hs : ∀ z : ℤ, ∃ n : ℤ, s.eval (z : ℚ) = (n : ℚ))
    (hu : ∀ z : ℤ, ∃ n : ℤ, u.eval (z : ℚ) = (n : ℚ))
    (hv : ∀ z : ℤ, ∃ n : ℤ, v.eval (z : ℚ) = (n : ℚ))
    (hw : ∀ z : ℤ, ∃ n : ℤ, w.eval (z : ℚ) = (n : ℚ))
    (hS : ∃ j : ℕ, 33 ≤ j ∧ (3 : ℕ) ^ 14 ∣ (s.coeff j).den)
    (hU : ∃ j : ℕ, 53 ≤ j ∧ (3 : ℕ) ^ 23 ∣ (u.coeff j).den)
    (hCube : 16 * (C (P : ℚ) * X + C (Q : ℚ)) =
      s ^ 3 + 3 * s * (u ^ 2 + v ^ 2 + w ^ 2) + 6 * u * v * w) : False := by
  refine h3 s u v (u * v + s * w) P Q hP hs hu hv hS hU ?_ ?_
  · calc
      3 * (u * v + s * w) ^ 2 =
          s * (s ^ 3 + 3 * s * (u ^ 2 + v ^ 2 + w ^ 2) + 6 * u * v * w) -
            s ^ 4 - 3 * s ^ 2 * (u ^ 2 + v ^ 2) + 3 * u ^ 2 * v ^ 2 := by ring
      _ = _ := by
        rw [← hCube]
        ring
  · intro z
    obtain ⟨n, hn⟩ := hw z
    exact ⟨n, by simp only [eval_add, eval_mul, hn]⟩

end

theorem main : H1 → H2 → H3 → OMA.R_mo_446494_R1.H2 := by
  intro h1 h2 h3 α P Q hval _ hsum
  by_contra hP
  let a := α 0
  let b := α 1
  let c := α 2
  let d := α 3
  let s := a + b + c + d
  let u := a + b - c - d
  let v := a - b + c - d
  let w := a - b - c + d
  have ha : ∀ z : ℤ, ∃ n : ℤ, a.eval (z : ℚ) = (n : ℚ) := hval 0
  have hb : ∀ z : ℤ, ∃ n : ℤ, b.eval (z : ℚ) = (n : ℚ) := hval 1
  have hc : ∀ z : ℤ, ∃ n : ℤ, c.eval (z : ℚ) = (n : ℚ) := hval 2
  have hd : ∀ z : ℤ, ∃ n : ℤ, d.eval (z : ℚ) = (n : ℚ) := hval 3
  have hs := eval_add_int (eval_add_int (eval_add_int ha hb) hc) hd
  have hu := eval_sub_int (eval_sub_int (eval_add_int ha hb) hc) hd
  have hv := eval_sub_int (eval_add_int (eval_sub_int ha hb) hc) hd
  have hw := eval_add_int (eval_sub_int (eval_sub_int ha hb) hc) hd
  have hsum' : a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = C (P : ℚ) * X + C (Q : ℚ) := by
    simpa only [Fin.sum_univ_four, a, b, c, d, add_assoc] using hsum
  have hCube : 16 * (C (P : ℚ) * X + C (Q : ℚ)) =
      s ^ 3 + 3 * s * (u ^ 2 + v ^ 2 + w ^ 2) + 6 * u * v * w := by
    rw [← hsum']
    dsimp [s, u, v, w]
    ring
  have hS : ∃ j : ℕ, 33 ≤ j ∧ (3 : ℕ) ^ 14 ∣ (s.coeff j).den :=
    h1 α P Q hval hsum hP
  have hDirections : ∃ j : ℕ, 53 ≤ j ∧
      ((3 : ℕ) ^ 23 ∣ (u.coeff j).den ∨
       (3 : ℕ) ^ 23 ∣ (v.coeff j).den ∨
       (3 : ℕ) ^ 23 ∣ (w.coeff j).den) := h2 α P Q hval hsum hP
  obtain ⟨j, hj, hDirection⟩ := hDirections
  rcases hDirection with hjU | hjV | hjW
  · exact cubic_obstruction h3 P Q s u v w hP hs hu hv hw hS ⟨j, hj, hjU⟩ hCube
  · apply cubic_obstruction h3 P Q s v u w hP hs hv hu hw hS ⟨j, hj, hjV⟩
    rw [hCube]
    ring
  · apply cubic_obstruction h3 P Q s w u v hP hs hw hu hv hS ⟨j, hj, hjW⟩
    rw [hCube]
    ring

end OMA.R_mo_446494_R1_H2_R1
