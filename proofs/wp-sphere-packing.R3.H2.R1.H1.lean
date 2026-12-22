import OMAReductions.R_wp_sphere_packing_R3_H2_R1
import Mathlib

/-!
The points `√2 (c_a + 2 z)` are `√2 · D₅`, where `D₅ = {y ∈ ℤ⁵ : ∑ yᵢ even}` (the sixteen words are
exactly the even-weight `0/1` vectors). Put `u = x / √2` and round each coordinate, `rᵢ = round uᵢ`,
so `eᵢ = uᵢ - rᵢ` has `|eᵢ| ≤ 1/2`.
* If `∑ rᵢ` is even, `y = r` has `∑ (uᵢ - yᵢ)² ≤ 5/4`.
* Otherwise move the coordinate `m` with the largest `|eₘ| = t` to its other neighbour: the new
  error there is `1 - t`, the others are at most `t`, and `4t² + (1 - t)² ≤ 5/4` for `0 ≤ t ≤ 1/2`.
Finally `y = (y mod 2) + 2 ⌊y / 2⌋` with `y mod 2` one of the sixteen words (`lookup`), and
`dist x (√2 y)² = 2 ∑ (uᵢ - yᵢ)² ≤ 5/2`.
-/


namespace OMA.SpherePackD5Aux

open Finset

/-- The sixteen even-weight words of length five, in the order of the statement. -/
noncomputable def C5 : Fin 16 → Fin 5 → ℝ :=
    ![![0,0,0,0,0], ![1,1,0,0,0], ![1,0,1,0,0], ![1,0,0,1,0], ![1,0,0,0,1], ![0,1,1,0,0],
      ![0,1,0,1,0], ![0,1,0,0,1], ![0,0,1,1,0], ![0,0,1,0,1], ![0,0,0,1,1], ![1,1,1,1,0],
      ![1,1,1,0,1], ![1,1,0,1,1], ![1,0,1,1,1], ![0,1,1,1,1]]

/-- Every even-weight `0/1` vector of length five is one of the sixteen words. -/
theorem lookup (b : Fin 5 → ℤ) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (hev : (b 0 + b 1 + b 2 + b 3 + b 4) % 2 = 0) :
    ∃ a : Fin 16, ∀ i, C5 a i = (b i : ℝ) := by
  rcases hb 0 with h0 | h0 <;> rcases hb 1 with h1 | h1 <;> rcases hb 2 with h2 | h2 <;>
    rcases hb 3 with h3 | h3 <;> rcases hb 4 with h4 | h4 <;>
    rw [h0, h1, h2, h3, h4] at hev <;> norm_num at hev
  · exact ⟨0, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨10, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨9, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨8, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨7, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨6, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨5, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨15, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨4, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨2, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨14, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨1, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨13, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨12, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩
  · exact ⟨11, fun i => by fin_cases i <;> simp [C5, h0, h1, h2, h3, h4]⟩

/-- An integer vector with even coordinate sum and squared distance at most `5/4` from `x / √2`
gives a lattice point within `√(5/2)` of `x`. -/
theorem final (x : EuclideanSpace ℝ (Fin 5)) (y : Fin 5 → ℤ) (hpar : (∑ i, y i) % 2 = 0)
    (hd : ∑ i, (x i / Real.sqrt 2 - y i) ^ 2 ≤ 5 / 4) :
    ∃ a : Fin 16, ∃ z : Fin 5 → ℤ,
      dist x (WithLp.toLp 2 (fun i => Real.sqrt 2 * (C5 a i + 2 * (z i : ℝ)))) ≤
        Real.sqrt (5 / 2) := by
  have hb : ∀ i, y i % 2 = 0 ∨ y i % 2 = 1 := fun i => Int.emod_two_eq_zero_or_one (y i)
  have hev : (y 0 % 2 + y 1 % 2 + y 2 % 2 + y 3 % 2 + y 4 % 2) % 2 = 0 := by
    have h := Finset.sum_int_mod Finset.univ 2 y
    rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
    rw [Fin.sum_univ_five] at hpar
    omega
  obtain ⟨a, ha⟩ := lookup (fun i => y i % 2) hb hev
  refine ⟨a, fun i => y i / 2, ?_⟩
  have hpt : ∀ i, C5 a i + 2 * ((y i / 2 : ℤ) : ℝ) = (y i : ℝ) := by
    intro i
    rw [ha i]
    have h : y i % 2 + 2 * (y i / 2) = y i := by omega
    exact_mod_cast h
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  have hterm : ∀ i, dist (x i) ((WithLp.toLp 2 (fun i => Real.sqrt 2 *
      (C5 a i + 2 * ((y i / 2 : ℤ) : ℝ)))) i) ^ 2 = 2 * (x i / Real.sqrt 2 - y i) ^ 2 := by
    intro i
    simp only [Real.dist_eq, sq_abs]
    rw [hpt i]
    field_simp
    rw [hs2]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
  linarith

/-- The covering bound: rounding, then a parity fix at the worst coordinate. -/
theorem main_cov (x : EuclideanSpace ℝ (Fin 5)) :
    ∃ a : Fin 16, ∃ z : Fin 5 → ℤ,
      dist x (WithLp.toLp 2 (fun i => Real.sqrt 2 * (C5 a i + 2 * (z i : ℝ)))) ≤
        Real.sqrt (5 / 2) := by
  set u : Fin 5 → ℝ := fun i => x i / Real.sqrt 2 with hu
  set r : Fin 5 → ℤ := fun i => round (u i) with hr
  have he : ∀ i, |u i - r i| ≤ 1 / 2 := fun i => abs_sub_round (u i)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |u i - r i|)
    Finset.univ_nonempty
  by_cases hpar : (∑ i, r i) % 2 = 0
  · apply final x r hpar
    have hle : ∀ i, (x i / Real.sqrt 2 - (r i : ℝ)) ^ 2 ≤ 1 / 4 := by
      intro i
      have h1 := he i
      have h2 : (u i - r i) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : u i = x i / Real.sqrt 2 := rfl
      rw [← h3]
      linarith
    calc ∑ i, (x i / Real.sqrt 2 - (r i : ℝ)) ^ 2 ≤ ∑ _i : Fin 5, (1 / 4 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hle i)
      _ = 5 / 4 := by norm_num
  · set t : ℝ := |u m - r m| with ht
    set s : ℤ := if 0 ≤ u m - r m then 1 else -1 with hs
    set y : Fin 5 → ℤ := fun i => r i + if i = m then s else 0 with hy
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht1 : t ≤ 1 / 2 := he m
    apply final x y
    · have hsum : ∑ i, y i = ∑ i, r i + s := by
        simp [hy, Finset.sum_add_distrib]
      rw [hsum]
      have hs1 : s = 1 ∨ s = -1 := by
        rw [hs]
        split_ifs <;> simp
      omega
    · have hterm : ∀ i, (x i / Real.sqrt 2 - (y i : ℝ)) ^ 2 ≤
          t ^ 2 + (if i = m then (1 - t) ^ 2 - t ^ 2 else 0) := by
        intro i
        have hui : x i / Real.sqrt 2 = u i := rfl
        rw [hui]
        by_cases him : i = m
        · subst him
          simp only [hy, if_true]
          push_cast
          rw [hs]
          by_cases hpos : 0 ≤ u i - r i
          · rw [if_pos hpos]
            have : t = u i - r i := by rw [ht, abs_of_nonneg hpos]
            push_cast
            rw [this]
            nlinarith
          · rw [if_neg hpos]
            have : t = -(u i - r i) := by rw [ht, abs_of_neg (lt_of_not_ge hpos)]
            push_cast
            rw [this]
            nlinarith
        · simp only [hy, if_neg him]
          push_cast
          have h1 : |u i - r i| ≤ t := hm i (Finset.mem_univ _)
          have h2 : (u i - r i) ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith
      calc ∑ i, (x i / Real.sqrt 2 - (y i : ℝ)) ^ 2
          ≤ ∑ i, (t ^ 2 + (if i = m then (1 - t) ^ 2 - t ^ 2 else 0)) :=
            Finset.sum_le_sum (fun i _ => hterm i)
        _ = 5 * t ^ 2 + ((1 - t) ^ 2 - t ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
        _ ≤ 5 / 4 := by nlinarith

end OMA.SpherePackD5Aux

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H2_R1.H1 := by
  intro x _
  exact OMA.SpherePackD5Aux.main_cov x
