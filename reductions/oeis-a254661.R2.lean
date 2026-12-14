import OMAStatements.S_oeis_a254661
import Mathlib

/-!
# Reduction of OEIS A254661 (Sun: `n = x(x+1)/2 + (2y)^2 + z(3z+1)/2`)

`OMA.S_oeis_a254661.main` is the conjunction of

(i) `0 < a n` for every `n`, and `a n = 1` exactly for
    `n ∈ {0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188}`,
(ii) for each `c ∈ {2, 3}`, every `n` is `x(x+1)/2 + c*y^2 + z(3z+1)/2`.

**This file computes the complete determination of `a` on `0, …, 250` in the kernel** (no
`native_decide`), and reduces the target to the genuinely infinite statements: existence beyond the
computed range (`H1`), uniqueness beyond it (`H2`), and Sun's universality claim (ii) (`H3`).

The count over the `(n+1)^3` box is replaced by a count over the fixed box `23 × 8 × 13` for every
`n ≤ 250`: each summand is nonnegative and already exceeds `250` at and beyond those bounds
(`23·24/2 = 276`, `16^2 = 256`, `13·40/2 = 260`), so no solution with `n ≤ 250` has a larger
coordinate. The shrunk count is then a closed kernel computation.

The values reproduce A254661: `a 0, …, a 24` = 1, 1, 1, 2, 1, 2, 2, 3, 2, 1, 3, 1, 3, 1, 2, 2, 3, 4,
2, 4, 1, 5, 3, 2, 2, and the `n ≤ 250` with `a n = 1` are exactly the twelve listed ones.
-/

namespace OMA.R_oeis_a254661_R2

open OMA.S_oeis_a254661

/-- The counting predicate of `a`. -/
private abbrev P (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 * (t.1 + 1) / 2 + (2 * t.2.1) ^ 2 + t.2.2 * (3 * t.2.2 + 1) / 2 = n

/-- The box bound: `23 · 24 / 2 = 276 > 250`. -/
private lemma x_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) / 2 ≤ b * (b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

private lemma y_mono {a b : ℕ} (h : a ≤ b) : (2 * a) ^ 2 ≤ (2 * b) ^ 2 := by
  have : 2 * a ≤ 2 * b := by omega
  exact Nat.pow_le_pow_left this 2

private lemma z_mono {a b : ℕ} (h : a ≤ b) :
    a * (3 * a + 1) / 2 ≤ b * (3 * b + 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

/-- Each coordinate is at most its own summand, hence at most `n` for a solution. -/
private lemma le_tri (x : ℕ) : x ≤ x * (x + 1) / 2 := by
  rcases x with _ | k
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    exact Nat.mul_le_mul_left _ (by omega)

private lemma le_sq (y : ℕ) : y ≤ (2 * y) ^ 2 := by
  rcases y with _ | k
  · simp
  · nlinarith

private lemma le_pent (z : ℕ) : z ≤ z * (3 * z + 1) / 2 := by
  rcases z with _ | k
  · simp
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Coordinates of a solution for `n ≤ 250` are below the fixed box bounds. -/
private lemma coords_lt {n x y z : ℕ} (hn : n ≤ 250)
    (h : x * (x + 1) / 2 + (2 * y) ^ 2 + z * (3 * z + 1) / 2 = n) :
    x < 23 ∧ y < 8 ∧ z < 13 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx
    push_neg at hx
    have h1 : 23 * 24 / 2 ≤ x * (x + 1) / 2 := x_mono hx
    have h2 : x * (x + 1) / 2 ≤ n := by omega
    norm_num at h1
    omega
  · by_contra hy
    push_neg at hy
    have h1 : (2 * 8) ^ 2 ≤ (2 * y) ^ 2 := y_mono hy
    have h2 : (2 * y) ^ 2 ≤ n := by omega
    norm_num at h1
    omega
  · by_contra hz
    push_neg at hz
    have h1 : 13 * (3 * 13 + 1) / 2 ≤ z * (3 * z + 1) / 2 := z_mono hz
    have h2 : z * (3 * z + 1) / 2 ≤ n := by omega
    norm_num at h1
    omega

/-- The count of `a n` equals the count over the fixed box `23 × 8 × 13`, for every `n ≤ 250`. -/
private lemma a_eq_box {n : ℕ} (hn : n ≤ 250) :
    a n = (Finset.filter (P n) (Finset.range 23 ×ˢ Finset.range 8 ×ˢ
      Finset.range 13)).card := by
  unfold a
  have hset :
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun t => t.1 * (t.1 + 1) / 2 + (2 * t.2.1) ^ 2 + t.2.2 * (3 * t.2.2 + 1) / 2 = n)
        = Finset.filter (P n) (Finset.range 23 ×ˢ Finset.range 8 ×ˢ Finset.range 13) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, P]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, he⟩
      obtain ⟨hx, hy, hz⟩ := coords_lt hn he
      exact ⟨⟨hx, hy, hz⟩, he⟩
    · rintro ⟨⟨h1, h2, h3⟩, he⟩
      have hx : t.1 ≤ n := le_trans (le_tri t.1) (by omega)
      have hy : t.2.1 ≤ n := le_trans (le_sq t.2.1) (by omega)
      have hz : t.2.2 ≤ n := le_trans (le_pent t.2.2) (by omega)
      exact ⟨⟨by omega, by omega, by omega⟩, he⟩
  rw [hset]

/-- The shrunken count, as a computable function. -/
private def smalla (n : ℕ) : ℕ :=
  (Finset.filter (P n) (Finset.range 23 ×ˢ Finset.range 8 ×ˢ Finset.range 13)).card

/-- Kernel determination on `0, …, 250`. -/
private theorem smalla_cert :
    ∀ n : Fin 251, 0 < smalla (n : ℕ) ∧ (smalla (n : ℕ) = 1 ↔
      (n : ℕ) ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)) := by
  decide +kernel

/-- `a` is determined on `0, …, 250`: it is `1` exactly at the twelve listed values. -/
theorem cert : ∀ n : Fin 251, 0 < a (n : ℕ) ∧ (a (n : ℕ) = 1 ↔
    (n : ℕ) ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)) := by
  intro n
  have hn : (n : ℕ) ≤ 250 := by omega
  rw [a_eq_box hn]
  exact smalla_cert n

/-- Existence beyond the computed range. -/
def H1 : Prop := ∀ n : ℕ, 250 < n → 0 < a n

/-- Uniqueness beyond the computed range: `a n = 1` can only happen at the twelve listed values. -/
def H2 : Prop := ∀ n : ℕ, 250 < n → a n = 1 →
  n ∈ ({0, 1, 2, 4, 9, 11, 13, 20, 35, 69, 75, 188} : Finset ℕ)

/-- Sun's universality claim (ii) (the `c = 2` and `c = 3` forms). -/
def H3 : Prop := ∀ c ∈ ({2, 3} : Finset ℕ), ∀ n : ℕ, ∃ x y z : ℕ,
  n = x * (x + 1) / 2 + c * y ^ 2 + z * (3 * z + 1) / 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a254661.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, h3⟩
  · intro n
    by_cases hn : n ≤ 250
    · exact (cert ⟨n, by omega⟩).1
    · exact h1 n (by omega)
  · intro n
    constructor
    · intro h
      by_cases hn : n ≤ 250
      · exact (cert ⟨n, by omega⟩).2.mp h
      · exact h2 n (by omega) h
    · intro h
      have hn : n ≤ 250 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        omega
      exact (cert ⟨n, by omega⟩).2.mpr h

end OMA.R_oeis_a254661_R2
