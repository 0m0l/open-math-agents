import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R2

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R2_H2_R1
open Filter Erdos270 Finset

/-- Freeze the order at f n in the tail and telescope the resulting
reciprocal products. The bound drops the extra divisor f n - 1. -/
def H1 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  ∀ᶠ n : ℕ in atTop,
    let t := ((n + f n).factorial : ℝ) * (series f - ∑ i ∈ range n, ((∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j) : ℝ)⁻¹)
    0 < t ∧ t ≤ ((n + 1).factorial : ℝ)

/-- For each fixed multiplier, infinitely often the finite prefix cannot
be completed to a multiple of the scale by a small positive integer. -/
def H2 : Prop := ∀ f : ℕ → ℕ, Monotone f → Tendsto f atTop atTop →
  (∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ((f n : ℝ)+1) * (Real.log ((n:ℝ)+1))^2 ≤ K * (4:ℝ)^(f n)) →
  ∀ d : ℕ, 0 < d → ∃ᶠ n : ℕ in atTop, ∀ c : ℤ, 0 < c →
    c ≤ (d : ℤ) * (n + 1).factorial →
    ¬ ((n + f n).factorial : ℤ) ∣ (d : ℤ) * (∑ i ∈ range n, (n + f n).factorial / (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j)) + c

lemma clearPrefix (f : ℕ → ℕ) (hm : Monotone f) (n : ℕ) :
    ((n + f n).factorial : ℝ) * (∑ i ∈ range n, ((∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j) : ℝ)⁻¹) = (∑ i ∈ range n, (n + f n).factorial / (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j)) := by
  rw [mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i + 1 ≤ n := mem_range.mp hi
  have hd : (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j) ∣ (n + f n).factorial := by
    rw [← prod_Ico_id_eq_factorial]
    apply prod_dvd_prod_of_subset
    intro j hj
    obtain ⟨h, h'⟩ := mem_Icc.mp hj
    have := hm hin
    exact mem_Ico.mpr (by omega)
  have hp : 0 < (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j) := Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos _)
  rw [← div_eq_mul_inv, Nat.cast_div hd (by positivity), Nat.cast_prod]

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R2.H2 := by
  rintro h1 h2 f hm ht hg ⟨q,hq⟩
  obtain ⟨n, hn, hb⟩ := ((h2 f hm ht hg q.den q.den_pos).and_eventually
    (h1 f hm ht)).exists
  let c : ℤ := ((n + f n).factorial : ℤ) * q.num - (q.den : ℤ) * (∑ i ∈ range n, (n + f n).factorial / (∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j))
  have he : (c : ℝ) = (q.den : ℝ) *
      (((n + f n).factorial : ℝ) * (series f - ∑ i ∈ range n, ((∏ j ∈ Icc (i + 2) (i + 1 + f (i + 1)), j) : ℝ)⁻¹)) := by
    rw [← hq, mul_sub ((n + f n).factorial : ℝ), clearPrefix f hm n, Rat.cast_def]
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    unfold c
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
    <;> ring
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  apply hn c
  · have h : 0 < (c : ℝ) := he.symm ▸ mul_pos hd hb.1
    exact_mod_cast h
  · have h := he.le.trans (mul_le_mul_of_nonneg_left hb.2 hd.le)
    exact_mod_cast h
  · exact ⟨q.num, by unfold c; ring⟩

end OMA.R_Erdos270_erdos_270_variants_monotone_R2_H2_R1
