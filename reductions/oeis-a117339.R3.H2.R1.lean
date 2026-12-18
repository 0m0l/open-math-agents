import OMAReductions.R_oeis_a117339_R3

-- Reduction oeis-a117339.R3.H2.R1 of step oeis-a117339.R3.H2
-- Credit: @fstyou

namespace OMA.R_oeis_a117339_R3_H2_R1

open OMA.S_oeis_a117339

/-- A polynomial lower bound for the logarithmic gap of weighted 5-smooth integers. -/
def H1 : Prop :=
  ∃ (K : ℝ) (degree : ℕ), 0 < K ∧ 0 < degree ∧
    ∀ {u v m n : ℕ},
      (0 < u ∧ ∀ p ∈ u.primeFactorsList, p ≤ 5) →
      (0 < v ∧ ∀ p ∈ v.primeFactorsList, p ≤ 5) →
      0 < m → 0 < n → m * u ≠ n * v →
      let x := m * u
      let y := n * v
      let A := Real.log (max 5 (m * n) : ℕ)
      let Z := Real.log (max x y : ℕ)
      (-K * A ^ degree * (1 + Real.log (max 1 Z))) ≤
        Real.log (Real.log (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)))

/-- A relative equality criterion gives a bound at odd sums of coprime orbits. -/
def H2 : Prop :=
  ∀ (K : ℝ) (degree : ℕ), 0 < K →
    (∀ {u v m n : ℕ} {C Q : ℝ},
      (0 < u ∧ ∀ p ∈ u.primeFactorsList, p ≤ 5) →
      (0 < v ∧ ∀ p ∈ v.primeFactorsList, p ≤ 5) →
      0 < m → 0 < n → 0 < C → 2 * C ≤ Q →
      (Nat.dist (m * u) (n * v) : ℝ) / (max (m * u) (n * v) : ℕ) ≤ C / Q →
      K * Real.log (max 5 (m * n) : ℕ) ^ degree *
        (1 + Real.log (max 1 (Real.log (max (m * u) (n * v) : ℕ)))) + Real.log (2 * C) < Real.log Q →
      m * u = n * v) →
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ∃ B, ∀ i : ℕ,
      let s := term a b i + term a b (i + 1)
      (¬ 2 ∣ s) → s ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a117339_R3.H2 := by
  let smooth (u : ℕ) : Prop := 0 < u ∧ ∀ p ∈ u.primeFactorsList, p ≤ 5
  let polynomialEstimate (K : ℝ) (degree : ℕ) : Prop :=
    ∀ {u v m n : ℕ},
      smooth u → smooth v → 0 < m → 0 < n → m * u ≠ n * v →
      let x := m * u
      let y := n * v
      let A := Real.log (max 5 (m * n) : ℕ)
      let Z := Real.log (max x y : ℕ)
      (-K * A ^ degree * (1 + Real.log (max 1 Z))) ≤
        Real.log (Real.log (((max x y : ℕ) : ℝ) / ((min x y : ℕ) : ℝ)))

  have log_ratio_le_two_relative {H L D : ℕ} (low : 0 < L) (diff : 0 < D)
      (sum : L + D = H) (half : 2 * D ≤ H) :
      0 < Real.log ((H : ℝ) / L) ∧ Real.log ((H : ℝ) / L) ≤ (2 * D : ℝ) / H := by
    have realSum : (L : ℝ) + D = H := by exact_mod_cast sum
    have realHalf : (2 : ℝ) * D ≤ H := by exact_mod_cast half
    have lowReal : (0 : ℝ) < L := by exact_mod_cast low
    have highReal : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    have diffReal : (0 : ℝ) < D := by exact_mod_cast diff
    have ratio : (1 : ℝ) < H / L := (one_lt_div lowReal).mpr (by linarith)
    refine ⟨Real.log_pos ratio, ?_⟩
    calc
      _ ≤ (H : ℝ) / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (D : ℝ) / L := by
        field_simp
        linarith
      _ ≤ _ := (div_le_div_iff₀ lowReal highReal).mpr (by nlinarith)

  /- A relative error bounded by `C / Q` forces equality when the logarithmic
  size of `Q` exceeds the cost of the coefficient heights. -/
  have equal_of_logarithmic_gap {u v m n : ℕ} {K C Q : ℝ} {degree : ℕ}
      (estimate : polynomialEstimate K degree)
      (us : smooth u) (vs : smooth v) (mp : 0 < m) (np : 0 < n) (Cp : 0 < C) (size : 2 * C ≤ Q)
      (close : (Nat.dist (m * u) (n * v) : ℝ) / (max (m * u) (n * v) : ℕ) ≤ C / Q)
      (gap : K * Real.log (max 5 (m * n) : ℕ) ^ degree *
        (1 + Real.log (max 1 (Real.log (max (m * u) (n * v) : ℕ)))) + Real.log (2 * C) < Real.log Q) :
      m * u = n * v := by
    by_contra unequal
    let x := m * u
    let y := n * v
    let H := max x y
    let L := min x y
    let D := Nat.dist x y
    have hQ : 0 < Q := (by linarith : 0 < 2 * C).trans_le size
    have hH : (0 : ℝ) < H := by
      exact_mod_cast (Nat.mul_pos mp us.1).trans_le (le_max_left x y)
    have low : 0 < L := lt_min (Nat.mul_pos mp us.1) (Nat.mul_pos np vs.1)
    have diff : 0 < D := Nat.dist_pos_of_ne unequal
    have sum : L + D = H := by
      rcases le_total x y with h | h
      · exact by simp [L, D, H, min_eq_left h, max_eq_right h, Nat.dist_eq_sub_of_le h, Nat.add_sub_of_le h]
      · exact by simp [L, D, H, min_eq_right h, max_eq_left h, Nat.dist_eq_sub_of_le_right h, Nat.add_sub_of_le h]
    have rel : (2 * D : ℝ) / H ≤ 2 * C / Q := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left close (by norm_num)
    have half : 2 * D ≤ H := by
      have h := rel.trans ((div_le_one₀ hQ).mpr size)
      exact_mod_cast (div_le_one₀ hH).mp h
    obtain ⟨positive, upper⟩ := log_ratio_le_two_relative low diff sum half
    have logUpper := Real.log_le_log positive (upper.trans rel)
    rw [Real.log_div (by positivity) hQ.ne'] at logUpper
    have logLower := estimate us vs mp np unequal
    change _ ≤ Real.log (Real.log ((H : ℝ) / L)) at logLower
    linarith only [logUpper, logLower, gap]

  intro lowerBound dynamics a b ha hb hc
  obtain ⟨K, degree, Kpos, _, estimate⟩ := lowerBound
  have align {u v m n : ℕ} {C Q : ℝ} (us : smooth u) (vs : smooth v)
      (mp : 0 < m) (np : 0 < n) (Cp : 0 < C) (size : 2 * C ≤ Q)
      (close : (Nat.dist (m * u) (n * v) : ℝ) / (max (m * u) (n * v) : ℕ) ≤ C / Q)
      (gap : K * Real.log (max 5 (m * n) : ℕ) ^ degree *
        (1 + Real.log (max 1 (Real.log (max (m * u) (n * v) : ℕ)))) + Real.log (2 * C) < Real.log Q) :
      m * u = n * v :=
    equal_of_logarithmic_gap (estimate := estimate) us vs mp np Cp size close gap
  obtain ⟨B, bound⟩ := dynamics K degree Kpos align a b ha hb hc
  exact ⟨B, fun i parity _ => bound i parity⟩

end OMA.R_oeis_a117339_R3_H2_R1
