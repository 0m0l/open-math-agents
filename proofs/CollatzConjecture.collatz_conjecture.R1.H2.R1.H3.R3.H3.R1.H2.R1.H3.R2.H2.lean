import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2
import Mathlib

private def scaleC : ℕ := 10^60

-- Lower bound, scaled by 10^60, for (a/c)^i (b/d)^j.
-- Consume the two exponents in parallel so the intermediate ratios stay small.
private def floorC (a b c d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i = 0 ∧ j = 0 then scaleC else 0
  | n+1, i, j =>
    (floorC a b c d n (i/2) (j/2))^2 * (a^(i%2) * b^(j%2)) /
      (scaleC * (c^(i%2) * d^(j%2)))

private theorem splitC (a b i j : ℕ) :
    a^i * b^j = (a^(i/2) * b^(j/2))^2 * (a^(i%2) * b^(j%2)) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm (a ^ (i/2*2))]
  rw [← pow_add, ← pow_add, show i/2*2+i%2 = i by omega, show j/2*2+j%2 = j by omega]

private theorem validC (a b c d n i j : ℕ) :
    floorC a b c d n i j * (c^i * d^j) ≤ scaleC * (a^i * b^j) := by
  induction n generalizing i j with
  | zero =>
    rw [floorC]
    split
    · obtain ⟨rfl,rfl⟩ := ‹i = 0 ∧ j = 0›
      simp
    · simp
  | succ n ih =>
    rw [floorC, splitC c d i j, splitC a b i j]
    have h := Nat.pow_le_pow_left (ih (i/2) (j/2)) 2
    rw [mul_pow, mul_pow scaleC] at h
    apply Nat.le_of_mul_le_mul_right _ (show 0 < scaleC by decide)
    generalize floorC a b c d n (i/2) (j/2) = t at *
    calc
      _ = (t^2 * (a^(i%2) * b^(j%2)) / (scaleC * (c^(i%2) * d^(j%2))) *
          (scaleC * (c^(i%2) * d^(j%2)))) * (c^(i/2) * d^(j/2))^2 := by ac_rfl
      _ ≤ t^2 * (a^(i%2) * b^(j%2)) * (c^(i/2) * d^(j/2))^2 :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = t^2 * (c^(i/2) * d^(j/2))^2 * (a^(i%2) * b^(j%2)) := by ac_rfl
      _ ≤ _ := by
        apply le_trans (Nat.mul_le_mul_right _ h)
        rw [sq scaleC]
        exact le_of_eq (by ac_rfl)

private theorem compareC (a b c d i j : ℕ) (hc : 0 < c) (hd : 0 < d)
    (test : scaleC < floorC a b c d 38 i j) :
    c^i * d^j < a^i * b^j := by
  apply Nat.lt_of_mul_lt_mul_left
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right test
    (Nat.mul_pos (Nat.pow_pos hc) (Nat.pow_pos hd))) (validC a b c d 38 i j)

private theorem lowerC (O E i j : ℕ) (lo : 3^O < 2^E) (hi0 : i ≠ 0)
    (h : 1^i * 2^j < 3^i * 1^j) : j*O < i*E := by
  rw [one_pow, one_mul, one_pow, mul_one] at h
  have h₁ := Nat.pow_le_pow_left h.le O
  have h₂ := Nat.pow_lt_pow_left lo hi0
  rw [← pow_mul, ← pow_mul, Nat.mul_comm i O] at h₁
  rw [← pow_mul, ← pow_mul, Nat.mul_comm E i] at h₂
  exact lt_of_not_ge fun bad =>
    (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) bad)) (lt_of_le_of_lt h₁ h₂)

private theorem upperC (O E i j a b : ℕ) (hi : 2^E * a^O ≤ b^O) (ho : O ≠ 0)
    (h : b^i * 1^j < a^i * 2^j) : i*E < j*O := by
  rw [one_pow, mul_one, Nat.mul_comm (a^i)] at h
  have h₁ := Nat.pow_lt_pow_left h ho
  have h₂ := Nat.pow_le_pow_left hi i
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm i O] at h₁
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm E i] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h₂ h₁)
  exact lt_of_not_ge fun bad =>
    (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) bad)) h₃

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2.H2 := by
  intro O E lo hi
  have ho : O ≠ 0 := by
    intro hz
    subst O
    simp only [pow_zero, mul_one] at hi lo
    exact (not_lt_of_ge hi) lo
  constructor
  · exact lowerC O E 65470613321 103768467013 lo (by decide)
      (compareC 3 1 1 2 _ _ (by decide) (by decide) (by decide +kernel))
  · exact upperC O E 72057431991 114208327604 _ _ hi ho
      (compareC _ 2 _ 1 _ _ (by decide) (by decide) (by decide +kernel))
