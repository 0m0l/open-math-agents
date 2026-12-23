import OMAStatements.S_mo_314293

/-!
# Squared operator norms of nonnegative 3 by 3 matrices

Source: https://mathoverflow.net/questions/314293/legendres-three-square-theorem-and-squared-norm-of-integer-matrices
The rank-one and cyclic-column constructions are from Sébastien Palcoux's question.

The first remaining claim is the representability part of Legendre's three-square
theorem. The second asks for a balanced three-square representation of 2m, only
for m > 2543 congruent to 7 modulo 8 whose divisors are 1 or 7 modulo 8.
The smaller interval is checked with explicit pairs of matrix columns.
-/

namespace OMA.R_mo_314293_R1

open OMA.S_mo_314293
open Finset

private abbrev Vec := Fin 3 → ℕ

private def Represents (m : ℕ) : Prop :=
  ∃ A : Matrix (Fin 3) (Fin 3) ℕ, IsGreatest (sqNormValues A) (m : ℝ)

private def energy (A : Matrix (Fin 3) (Fin 3) ℕ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, (∑ j, (A i j : ℝ) * x j) ^ 2

private theorem attains {m : ℕ} {A : Matrix (Fin 3) (Fin 3) ℕ}
    (x : Fin 3 → ℝ) (hx : ∑ i, x i ^ 2 = 1) (he : energy A x = m)
    (hu : ∀ y : Fin 3 → ℝ, ∑ i, y i ^ 2 = 1 → energy A y ≤ m) : Represents m := by
  refine ⟨A, ⟨x, hx, he.symm⟩, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  exact hu y hy

private def sizeSq (v : Vec) : ℕ := ∑ i, v i ^ 2

private def gram (u v : Vec) : ℕ := ∑ i, u i * v i

private def outer (u v : Vec) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => u i * v j

private theorem energy_outer (u v : Vec) (x : Fin 3 → ℝ) :
    energy (outer u v) x = (sizeSq u : ℝ) * (∑ j, (v j : ℝ) * x j) ^ 2 := by
  simp only [energy, outer, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← mul_sum, mul_pow,
    ← sum_mul, sizeSq, Nat.cast_sum, Nat.cast_pow]

private theorem represents_outer (u v : Vec) : Represents (sizeSq u * sizeSq v) := by
  let Q : ℝ := sizeSq v
  have hQ : Q = ∑ j, (v j : ℝ) ^ 2 := by simp [Q, sizeSq]
  have hQnon : 0 ≤ Q := by dsimp [Q]; positivity
  have up : ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = 1 →
      energy (outer u v) x ≤ ((sizeSq u * sizeSq v : ℕ) : ℝ) := by
    intro x hx
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun j => (v j : ℝ)) x
    rw [hx, mul_one, ← hQ] at hc
    rw [energy_outer, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  by_cases zero : Q = 0
  · let x : Fin 3 → ℝ := ![1, 0, 0]
    have hx : ∑ i, x i ^ 2 = 1 := by simp [x, Fin.sum_univ_succ]
    have hC := up x hx
    have htarget : ((sizeSq u * sizeSq v : ℕ) : ℝ) = 0 := by
      rw [Nat.cast_mul, show (sizeSq v : ℝ) = 0 from zero, mul_zero]
    have hn : 0 ≤ energy (outer u v) x := sum_nonneg (fun _ _ => sq_nonneg _)
    exact attains x hx (le_antisymm hC (htarget ▸ hn)) up
  · have hQpos : 0 < Q := lt_of_le_of_ne hQnon (Ne.symm zero)
    let d := Real.sqrt Q
    have hd : 0 < d := Real.sqrt_pos.2 hQpos
    have hd2 : d ^ 2 = Q := Real.sq_sqrt hQnon
    let x : Fin 3 → ℝ := fun j => (v j : ℝ) / d
    have hx : ∑ i, x i ^ 2 = 1 := by
      simp only [x, div_pow, ← sum_div, ← hQ, hd2, div_self zero]
    have hdot : ∑ j, (v j : ℝ) * x j = Q / d := by
      simp only [x, ← mul_div_assoc, ← sum_div, ← pow_two, ← hQ]
    have hE : energy (outer u v) x = ((sizeSq u * sizeSq v : ℕ) : ℝ) := by
      rw [energy_outer, hdot, div_pow, hd2, Nat.cast_mul, ← show Q = (sizeSq v : ℝ) from rfl]
      congr 1
      rw [pow_two, mul_div_cancel_right₀ _ zero]
    exact attains x hx hE up

private theorem represents_square_sum (a b c : ℕ) : Represents (a ^ 2 + b ^ 2 + c ^ 2) := by
  simpa [sizeSq, Fin.sum_univ_succ, add_assoc] using represents_outer ![a, b, c] ![1, 0, 0]

private theorem represents_scale {m : ℕ} (h : Represents m) (d : ℕ) :
    Represents (d ^ 2 * m) := by
  obtain ⟨A, hA, hmax⟩ := h
  obtain ⟨x, hx, hE⟩ := hA
  let B : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of fun i j => d * A i j
  have he (y : Fin 3 → ℝ) : energy B y = (d : ℝ) ^ 2 * energy A y := by
    simp only [energy, B, Matrix.of_apply, Nat.cast_mul, mul_assoc, ← mul_sum, mul_pow, ← mul_sum]
  apply attains x hx
  · rw [he, ← show (m : ℝ) = energy A x from hE, Nat.cast_mul, Nat.cast_pow]
  · intro y hy
    have hmem : energy A y ∈ sqNormValues A := ⟨y, hy, rfl⟩
    rw [he, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (hmax hmem) (sq_nonneg _)

private def pairMatrix (u v : Vec) : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j => (![u i, v i, 0] : Vec) j

private theorem energy_pair (u v : Vec) (x : Fin 3 → ℝ) :
    energy (pairMatrix u v) x =
      (sizeSq u : ℝ) * x 0 ^ 2 + 2 * (gram u v : ℝ) * x 0 * x 1 +
        (sizeSq v : ℝ) * x 1 ^ 2 := by
  simp [energy, pairMatrix, sizeSq, gram, Fin.sum_univ_succ]
  ring

private def goodPair (m : ℕ) (u v : Vec) : Prop :=
  sizeSq u < m ∧ sizeSq v ≤ m ∧ (m - sizeSq u) * (m - sizeSq v) = gram u v ^ 2

private instance (m : ℕ) (u v : Vec) : Decidable (goodPair m u v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem represents_pair {m : ℕ} {u v : Vec} (h : goodPair m u v) : Represents m := by
  obtain ⟨ha, hb, hc⟩ := h
  let R : ℝ := (m : ℝ) - sizeSq u
  let D : ℝ := gram u v
  have hR : 0 < R := sub_pos.mpr (by exact_mod_cast ha)
  have hdet : R * ((m : ℝ) - sizeSq v) = D ^ 2 := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hc
    simpa only [R, D, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ha.le, Nat.cast_sub hb] using hh
  have eqn (x : Fin 3 → ℝ) :
      R * ((m : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - energy (pairMatrix u v) x) =
        (R * x 0 - D * x 1) ^ 2 := by
    rw [energy_pair]
    dsimp [R, D] at hdet ⊢
    linear_combination x 1 ^ 2 * hdet
  let denom := Real.sqrt (D ^ 2 + R ^ 2)
  have hdenarg : 0 < D ^ 2 + R ^ 2 := by positivity
  have hden : denom ≠ 0 := (Real.sqrt_pos.2 hdenarg).ne'
  have hden2 : denom ^ 2 = D ^ 2 + R ^ 2 := Real.sq_sqrt hdenarg.le
  let x : Fin 3 → ℝ := ![D / denom, R / denom, 0]
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = 1 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
    rw [← add_div, hden2, div_self hdenarg.ne']
  have hx : ∑ i, x i ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, x] using hx01
  have hz : R * x 0 - D * x 1 = 0 := by
    simp [x]
    ring
  have he := eqn x
  rw [hx01, mul_one, hz, zero_pow (by decide : 2 ≠ 0)] at he
  apply attains x hx (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hR.ne')).symm
  intro y hy
  have hxy : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    have hh : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hy
    linarith [sq_nonneg (y 2)]
  have hopen : 0 ≤ R * ((m : ℝ) * (y 0 ^ 2 + y 1 ^ 2) - energy (pairMatrix u v) y) :=
    (eqn y).symm ▸ sq_nonneg (R * y 0 - D * y 1)
  have bound := sub_nonneg.mp (nonneg_of_mul_nonneg_right hopen hR)
  exact bound.trans (by simpa using mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg m))

private theorem represents_cyclic {m a b c : ℕ}
    (h : (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 = 2 * m) : Represents m := by
  let u : Vec := ![a, b, c]
  let v : Vec := ![b, c, a]
  have hsize : sizeSq u = sizeSq v := by
    simp [u, v, sizeSq, Fin.sum_univ_succ]
    ring
  have hm : m = sizeSq u + gram u v := by
    simp [u, v, sizeSq, gram, Fin.sum_univ_succ]
    nlinarith
  by_cases hd : gram u v = 0
  · have he : m = a ^ 2 + b ^ 2 + c ^ 2 := by
      simpa [u, sizeSq, Fin.sum_univ_succ, hd, add_assoc] using hm
    rw [he]
    exact represents_square_sum a b c
  · apply represents_pair (u := u) (v := v)
    constructor
    · omega
    constructor
    · omega
    · have hu : m - sizeSq u = gram u v := by omega
      rw [← hsize, hu, pow_two]

/-- Checked column witnesses for m = 8i+7, 0 ≤ i < 318, in increasing i. -/
private def smallColumns : Array (Vec × Vec) := #[
  (![2, 1, 0], ![1, 0, 2]),
  (![0, 0, 3], ![1, 2, 2]),
  (![0, 1, 2], ![2, 4, 1]),
  (![5, 1, 0], ![1, 0, 5]),
  (![5, 2, 0], ![2, 0, 5]),
  (![5, 2, 1], ![2, 1, 5]),
  (![4, 3, 2], ![3, 2, 4]),
  (![6, 3, 0], ![3, 0, 6]),
  (![5, 4, 1], ![4, 1, 5]),
  (![7, 3, 0], ![3, 0, 7]),
  (![6, 4, 1], ![4, 1, 6]),
  (![8, 2, 1], ![2, 1, 8]),
  (![6, 5, 1], ![5, 1, 6]),
  (![10, 1, 0], ![1, 0, 10]),
  (![7, 4, 2], ![4, 2, 7]),
  (![7, 6, 0], ![6, 0, 7]),
  (![7, 4, 3], ![4, 3, 7]),
  (![8, 5, 1], ![5, 1, 8]),
  (![6, 5, 4], ![5, 4, 6]),
  (![8, 5, 2], ![5, 2, 8]),
  (![0, 1, 2], ![7, 10, 4]),
  (![7, 6, 3], ![6, 3, 7]),
  (![9, 5, 2], ![5, 2, 9]),
  (![10, 5, 1], ![5, 1, 10]),
  (![8, 6, 3], ![6, 3, 8]),
  (![10, 4, 3], ![4, 3, 10]),
  (![11, 4, 2], ![4, 2, 11]),
  (![8, 7, 3], ![7, 3, 8]),
  (![0, 5, 13], ![5, 7, 3]),
  (![0, 4, 5], ![10, 9, 6]),
  (![9, 6, 4], ![6, 4, 9]),
  (![9, 8, 2], ![8, 2, 9]),
  (![10, 8, 1], ![8, 1, 10]),
  (![9, 6, 5], ![6, 5, 9]),
  (![10, 7, 3], ![7, 3, 10]),
  (![11, 7, 2], ![7, 2, 11]),
  (![8, 7, 6], ![7, 6, 8]),
  (![10, 7, 4], ![7, 4, 10]),
  (![14, 5, 1], ![5, 1, 14]),
  (![12, 7, 2], ![7, 2, 12]),
  (![9, 8, 5], ![8, 5, 9]),
  (![11, 7, 4], ![7, 4, 11]),
  (![12, 7, 3], ![7, 3, 12]),
  (![15, 6, 0], ![6, 0, 15]),
  (![10, 8, 5], ![8, 5, 10]),
  (![12, 6, 5], ![6, 5, 12]),
  (![13, 6, 4], ![6, 4, 13]),
  (![13, 8, 2], ![8, 2, 13]),
  (![10, 9, 5], ![9, 5, 10]),
  (![13, 10, 0], ![10, 0, 13]),
  (![16, 5, 2], ![5, 2, 16]),
  (![13, 9, 2], ![9, 2, 13]),
  (![11, 8, 6], ![8, 6, 11]),
  (![11, 10, 4], ![10, 4, 11]),
  (![12, 10, 3], ![10, 3, 12]),
  (![12, 11, 2], ![11, 2, 12]),
  (![11, 8, 7], ![8, 7, 11]),
  (![12, 9, 5], ![9, 5, 12]),
  (![13, 9, 4], ![9, 4, 13]),
  (![0, 2, 5], ![21, 0, 6]),
  (![10, 9, 8], ![9, 8, 10]),
  (![12, 9, 6], ![9, 6, 12]),
  (![17, 5, 4], ![5, 4, 17]),
  (![14, 9, 4], ![9, 4, 14]),
  (![20, 3, 2], ![3, 2, 20]),
  (![11, 10, 7], ![10, 7, 11]),
  (![13, 9, 6], ![9, 6, 13]),
  (![14, 9, 5], ![9, 5, 14]),
  (![20, 5, 1], ![5, 1, 20]),
  (![15, 10, 3], ![10, 3, 15]),
  (![12, 10, 7], ![10, 7, 12]),
  (![14, 8, 7], ![8, 7, 14]),
  (![15, 8, 6], ![8, 6, 15]),
  (![15, 10, 4], ![10, 4, 15]),
  (![19, 7, 2], ![7, 2, 19]),
  (![12, 11, 7], ![11, 7, 12]),
  (![18, 7, 4], ![7, 4, 18]),
  (![0, 2, 13], ![6, 5, 20]),
  (![15, 11, 4], ![11, 4, 15]),
  (![15, 12, 3], ![12, 3, 15]),
  (![13, 10, 8], ![10, 8, 13]),
  (![13, 12, 6], ![12, 6, 13]),
  (![14, 12, 5], ![12, 5, 14]),
  (![14, 13, 4], ![13, 4, 14]),
  (![17, 13, 0], ![13, 0, 17]),
  (![13, 10, 9], ![10, 9, 13]),
  (![14, 11, 7], ![11, 7, 14]),
  (![15, 11, 6], ![11, 6, 15]),
  (![20, 6, 5], ![6, 5, 20]),
  (![17, 10, 5], ![10, 5, 17]),
  (![12, 11, 10], ![11, 10, 12]),
  (![14, 11, 8], ![11, 8, 14]),
  (![17, 13, 2], ![13, 2, 17]),
  (![16, 11, 6], ![11, 6, 16]),
  (![18, 13, 1], ![13, 1, 18]),
  (![0, 1, 17], ![11, 23, 8]),
  (![13, 12, 9], ![12, 9, 13]),
  (![15, 11, 8], ![11, 8, 15]),
  (![16, 11, 7], ![11, 7, 16]),
  (![19, 12, 2], ![12, 2, 19]),
  (![17, 12, 5], ![12, 5, 17]),
  (![17, 13, 4], ![13, 4, 17]),
  (![14, 12, 9], ![12, 9, 14]),
  (![16, 10, 9], ![10, 9, 16]),
  (![17, 10, 8], ![10, 8, 17]),
  (![17, 12, 6], ![12, 6, 17]),
  (![24, 6, 3], ![6, 3, 24]),
  (![17, 14, 4], ![14, 4, 17]),
  (![14, 13, 9], ![13, 9, 14]),
  (![23, 8, 3], ![8, 3, 23]),
  (![17, 16, 2], ![16, 2, 17]),
  (![17, 13, 6], ![13, 6, 17]),
  (![17, 14, 5], ![14, 5, 17]),
  (![20, 14, 1], ![14, 1, 20]),
  (![15, 12, 10], ![12, 10, 15]),
  (![15, 14, 8], ![14, 8, 15]),
  (![16, 14, 7], ![14, 7, 16]),
  (![16, 15, 6], ![15, 6, 16]),
  (![24, 10, 1], ![10, 1, 24]),
  (![20, 10, 7], ![10, 7, 20]),
  (![15, 12, 11], ![12, 11, 15]),
  (![16, 13, 9], ![13, 9, 16]),
  (![17, 13, 8], ![13, 8, 17]),
  (![25, 6, 5], ![6, 5, 25]),
  (![19, 12, 7], ![12, 7, 19]),
  (![17, 16, 5], ![16, 5, 17]),
  (![14, 13, 12], ![13, 12, 14]),
  (![16, 13, 10], ![13, 10, 16]),
  (![0, 1, 25], ![25, 20, 1]),
  (![18, 13, 8], ![13, 8, 18]),
  (![23, 14, 0], ![14, 0, 23]),
  (![23, 11, 4], ![11, 4, 23]),
  (![18, 16, 5], ![16, 5, 18]),
  (![15, 14, 11], ![14, 11, 15]),
  (![17, 13, 10], ![13, 10, 17]),
  (![18, 13, 9], ![13, 9, 18]),
  (![22, 13, 4], ![13, 4, 22]),
  (![19, 14, 7], ![14, 7, 19]),
  (![19, 15, 6], ![15, 6, 19]),
  (![18, 17, 5], ![17, 5, 18]),
  (![16, 14, 11], ![14, 11, 16]),
  (![18, 12, 11], ![12, 11, 18]),
  (![19, 12, 10], ![12, 10, 19]),
  (![19, 14, 8], ![14, 8, 19]),
  (![22, 15, 3], ![15, 3, 22]),
  (![19, 16, 6], ![16, 6, 19]),
  (![22, 11, 8], ![11, 8, 22]),
  (![16, 15, 11], ![15, 11, 16]),
  (![19, 18, 4], ![18, 4, 19]),
  (![25, 13, 2], ![13, 2, 25]),
  (![19, 15, 8], ![15, 8, 19]),
  (![19, 16, 7], ![16, 7, 19]),
  (![20, 19, 2], ![19, 2, 20]),
  (![24, 14, 3], ![14, 3, 24]),
  (![17, 14, 12], ![14, 12, 17]),
  (![17, 16, 10], ![16, 10, 17]),
  (![18, 16, 9], ![16, 9, 18]),
  (![18, 17, 8], ![17, 8, 18]),
  (![29, 10, 1], ![10, 1, 29]),
  (![22, 12, 9], ![12, 9, 22]),
  (![20, 17, 6], ![17, 6, 20]),
  (![17, 14, 13], ![14, 13, 17]),
  (![18, 15, 11], ![15, 11, 18]),
  (![19, 15, 10], ![15, 10, 19]),
  (![22, 17, 4], ![17, 4, 22]),
  (![21, 14, 9], ![14, 9, 21]),
  (![19, 18, 7], ![18, 7, 19]),
  (![23, 11, 10], ![11, 10, 23]),
  (![16, 15, 14], ![15, 14, 16]),
  (![18, 15, 12], ![15, 12, 18]),
  (![22, 17, 5], ![17, 5, 22]),
  (![20, 15, 10], ![15, 10, 20]),
  (![25, 13, 6], ![13, 6, 25]),
  (![25, 14, 5], ![14, 5, 25]),
  (![20, 18, 7], ![18, 7, 20]),
  (![22, 16, 7], ![16, 7, 22]),
  (![17, 16, 13], ![16, 13, 17]),
  (![19, 15, 12], ![15, 12, 19]),
  (![20, 15, 11], ![15, 11, 20]),
  (![0, 1, 13], ![15, 7, 32]),
  (![21, 16, 9], ![16, 9, 21]),
  (![21, 17, 8], ![17, 8, 21]),
  (![20, 19, 7], ![19, 7, 20]),
  (![24, 13, 9], ![13, 9, 24]),
  (![18, 16, 13], ![16, 13, 18]),
  (![20, 14, 13], ![14, 13, 20]),
  (![21, 14, 12], ![14, 12, 21]),
  (![21, 16, 10], ![16, 10, 21]),
  (![23, 19, 4], ![19, 4, 23]),
  (![21, 18, 8], ![18, 8, 21]),
  (![23, 20, 3], ![20, 3, 23]),
  (![28, 11, 7], ![11, 7, 28]),
  (![18, 17, 13], ![17, 13, 18]),
  (![29, 9, 8], ![9, 8, 29]),
  (![22, 20, 5], ![20, 5, 22]),
  (![21, 17, 10], ![17, 10, 21]),
  (![21, 18, 9], ![18, 9, 21]),
  (![26, 16, 5], ![16, 5, 26]),
  (![25, 21, 0], ![21, 0, 25]),
  (![22, 19, 7], ![19, 7, 22]),
  (![19, 16, 14], ![16, 14, 19]),
  (![19, 18, 12], ![18, 12, 19]),
  (![20, 18, 11], ![18, 11, 20]),
  (![20, 19, 10], ![19, 10, 20]),
  (![25, 18, 5], ![18, 5, 25]),
  (![24, 14, 11], ![14, 11, 24]),
  (![22, 19, 8], ![19, 8, 22]),
  (![23, 22, 3], ![22, 3, 23]),
  (![19, 16, 15], ![16, 15, 19]),
  (![20, 17, 13], ![17, 13, 20]),
  (![21, 17, 12], ![17, 12, 21]),
  (![27, 14, 8], ![14, 8, 27]),
  (![23, 16, 11], ![16, 11, 23]),
  (![21, 20, 9], ![20, 9, 21]),
  (![25, 13, 12], ![13, 12, 25]),
  (![23, 19, 8], ![19, 8, 23]),
  (![18, 17, 16], ![17, 16, 18]),
  (![20, 17, 14], ![17, 14, 20]),
  (![0, 1, 10], ![18, 20, 31]),
  (![22, 17, 12], ![17, 12, 22]),
  (![27, 16, 7], ![16, 7, 27]),
  (![25, 20, 5], ![20, 5, 25]),
  (![22, 20, 9], ![20, 9, 22]),
  (![24, 18, 9], ![18, 9, 24]),
  (![28, 17, 5], ![17, 5, 28]),
  (![19, 18, 15], ![18, 15, 19]),
  (![21, 17, 14], ![17, 14, 21]),
  (![22, 17, 13], ![17, 13, 22]),
  (![25, 20, 6], ![20, 6, 25]),
  (![23, 18, 11], ![18, 11, 23]),
  (![23, 19, 10], ![19, 10, 23]),
  (![22, 21, 9], ![21, 9, 22]),
  (![25, 22, 4], ![22, 4, 25]),
  (![29, 20, 1], ![20, 1, 29]),
  (![20, 18, 15], ![18, 15, 20]),
  (![22, 16, 15], ![16, 15, 22]),
  (![23, 16, 14], ![16, 14, 23]),
  (![23, 18, 12], ![18, 12, 23]),
  (![29, 14, 9], ![14, 9, 29]),
  (![23, 20, 10], ![20, 10, 23]),
  (![26, 15, 12], ![15, 12, 26]),
  (![28, 22, 1], ![22, 1, 28]),
  (![23, 22, 8], ![22, 8, 23]),
  (![20, 19, 15], ![19, 15, 20]),
  (![24, 22, 7], ![22, 7, 24]),
  (![26, 20, 7], ![20, 7, 26]),
  (![23, 19, 12], ![19, 12, 23]),
  (![23, 20, 11], ![20, 11, 23]),
  (![0, 2, 20], ![15, 37, 17]),
  (![30, 15, 8], ![15, 8, 30]),
  (![24, 21, 9], ![21, 9, 24]),
  (![26, 23, 4], ![23, 4, 26]),
  (![21, 18, 16], ![18, 16, 21]),
  (![21, 20, 14], ![20, 14, 21]),
  (![22, 20, 13], ![20, 13, 22]),
  (![22, 21, 12], ![21, 12, 22]),
  (![28, 19, 7], ![19, 7, 28]),
  (![26, 16, 13], ![16, 13, 26]),
  (![24, 21, 10], ![21, 10, 24]),
  (![34, 12, 7], ![12, 7, 34]),
  (![28, 14, 13], ![14, 13, 28]),
  (![21, 18, 17], ![18, 17, 21]),
  (![22, 19, 15], ![19, 15, 22]),
  (![23, 19, 14], ![19, 14, 23]),
  (![28, 23, 3], ![23, 3, 28]),
  (![25, 18, 13], ![18, 13, 25]),
  (![23, 22, 11], ![22, 11, 23]),
  (![27, 15, 14], ![15, 14, 27]),
  (![25, 21, 10], ![21, 10, 25]),
  (![28, 22, 5], ![22, 5, 28]),
  (![20, 19, 18], ![19, 18, 20]),
  (![22, 19, 16], ![19, 16, 22]),
  (![29, 17, 10], ![17, 10, 29]),
  (![24, 19, 14], ![19, 14, 24]),
  (![27, 22, 7], ![22, 7, 27]),
  (![31, 14, 11], ![14, 11, 31]),
  (![24, 22, 11], ![22, 11, 24]),
  (![26, 20, 11], ![20, 11, 26]),
  (![26, 25, 5], ![25, 5, 26]),
  (![27, 20, 10], ![20, 10, 27]),
  (![21, 20, 17], ![20, 17, 21]),
  (![23, 19, 16], ![19, 16, 23]),
  (![24, 19, 15], ![19, 15, 24]),
  (![29, 26, 0], ![26, 0, 29]),
  (![25, 20, 13], ![20, 13, 25]),
  (![25, 21, 12], ![21, 12, 25]),
  (![24, 23, 11], ![23, 11, 24]),
  (![28, 17, 13], ![17, 13, 28]),
  (![34, 21, 0], ![21, 0, 34]),
  (![29, 17, 12], ![17, 12, 29]),
  (![22, 20, 17], ![20, 17, 22]),
  (![24, 18, 17], ![18, 17, 24]),
  (![25, 18, 16], ![18, 16, 25]),
  (![25, 20, 14], ![20, 14, 25]),
  (![27, 24, 7], ![24, 7, 27]),
  (![25, 22, 12], ![22, 12, 25]),
  (![28, 17, 14], ![17, 14, 28]),
  (![28, 27, 2], ![27, 2, 28]),
  (![25, 24, 10], ![24, 10, 25]),
  (![28, 25, 5], ![25, 5, 28]),
  (![22, 21, 17], ![21, 17, 22]),
  (![28, 22, 9], ![22, 9, 28]),
  (![26, 25, 8], ![25, 8, 26]),
  (![25, 21, 14], ![21, 14, 25]),
  (![25, 22, 13], ![22, 13, 25]),
  (![32, 17, 10], ![17, 10, 32]),
  (![31, 24, 3], ![24, 3, 31]),
  (![26, 23, 11], ![23, 11, 26]),
  (![41, 10, 5], ![10, 5, 41]),
  (![27, 23, 10], ![23, 10, 27]),
  (![23, 20, 18], ![20, 18, 23]),
  (![23, 22, 16], ![22, 16, 23]),
  (![24, 22, 15], ![22, 15, 24]),
  (![24, 23, 14], ![23, 14, 24]),
  (![37, 17, 4], ![17, 4, 37]),
  (![27, 26, 7], ![26, 7, 27]),
  (![26, 23, 12], ![23, 12, 26]),
  (![0, 1, 38], ![42, 24, 9])
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem small_certificate :
    ∀ i : Fin 318, goodPair (8 * i.val + 7)
      (smallColumns.getD i.val (0, 0)).1 (smallColumns.getD i.val (0, 0)).2 := by
  decide

private theorem represents_small {m : ℕ} (hm : m % 8 = 7) (hM : m ≤ 2543) :
    Represents m := by
  let i : Fin 318 := ⟨m / 8, by omega⟩
  have h := small_certificate i
  have he : 8 * i.val + 7 = m := by dsimp [i]; omega
  rw [he] at h
  exact represents_pair h

private def LegendreException (m : ℕ) : Prop := ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)

private theorem odd_ordinary {m : ℕ} (ho : Odd m) (h7 : m % 8 ≠ 7) :
    ¬ LegendreException m := by
  rintro ⟨a, b, he⟩
  cases a with
  | zero =>
    simp at he
    omega
  | succ a =>
    apply ho.not_two_dvd_nat
    refine ⟨2 * (4 ^ a * (8 * b + 7)), ?_⟩
    rw [he, pow_succ]
    ring

/-- The representability direction of Legendre's three-square theorem. -/
def H1 : Prop :=
  ∀ m : ℕ, (¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)) →
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m

/-- The cyclic-column representation for the residual arithmetic family. -/
def H2 : Prop :=
  ∀ m : ℕ, 2543 < m → m % 8 = 7 → (∀ d : ℕ, d ∣ m → d % 8 = 1 ∨ d % 8 = 7) →
    ∃ x y z : ℕ, (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 = 2 * m

theorem main : H1 → H2 → type_of% @OMA.S_mo_314293.main := by
  intro h1 h2 m
  have ordinary {m : ℕ} (hm : ¬ LegendreException m) : Represents m := by
    obtain ⟨a, b, c, rfl⟩ := h1 m hm
    exact represents_square_sum a b c

  have odd_core {m : ℕ} (hm : m % 8 = 7) : Represents m := by
    by_cases hsmall : m ≤ 2543
    · exact represents_small hm hsmall
    by_cases hdiv : ∀ d : ℕ, d ∣ m → d % 8 = 1 ∨ d % 8 = 7
    · obtain ⟨a, b, c, habc⟩ := h2 m (by omega) hm hdiv
      exact represents_cyclic habc
    · obtain ⟨d, hbad⟩ := not_forall.mp hdiv
      obtain ⟨⟨e, he⟩, hres⟩ := Classical.not_imp.mp hbad
      have hd1 : d % 8 ≠ 1 := fun h => hres (Or.inl h)
      have hd7 : d % 8 ≠ 7 := fun h => hres (Or.inr h)
      have hodd : Odd (d * e) := Nat.odd_iff.mpr (by omega)
      obtain ⟨hdo, heo⟩ := Nat.odd_mul.mp hodd
      have hdom := Nat.odd_iff.mp hdo
      have heom := Nat.odd_iff.mp heo
      have hrs : d % 8 = 3 ∨ d % 8 = 5 := by omega
      have hmod : (d % 8 * (e % 8)) % 8 = 7 := by rw [← Nat.mul_mod, ← he, hm]
      have he7 : e % 8 ≠ 7 := by
        rcases hrs with h | h <;> rw [h] at hmod <;> omega
      obtain ⟨a, b, c, hD⟩ := h1 d (odd_ordinary hdo hd7)
      obtain ⟨x, y, z, hE⟩ := h1 e (odd_ordinary heo he7)
      rw [he, ← hD, ← hE]
      simpa [sizeSq, Fin.sum_univ_succ, add_assoc] using represents_outer ![a, b, c] ![x, y, z]
  change Represents m
  by_cases hm : LegendreException m
  · obtain ⟨a, b, rfl⟩ := hm
    have he : ((2 : ℕ) ^ a) ^ 2 = 4 ^ a := by
      rw [← pow_mul, mul_comm, pow_mul]
      rfl
    rw [← he]
    exact represents_scale (odd_core (m := 8 * b + 7) (by omega)) (2 ^ a)
  · exact ordinary hm

end OMA.R_mo_314293_R1