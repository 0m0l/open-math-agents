import OMAStatements.S_mo_315708

/- Credit: @bigdegenenergy.
For degrees m, n and compositum degree N, the tower laws give lcm(m,n) ∣ N.
When gcd(m,n) ≤ 2, this gives a ratio of at least 1/2 without using the
coefficients or multiplicative independence. The remaining estimate asks
whether the extra factor N / lcm(m,n) offsets the large common degree factor.
-/

namespace OMA.R_mo_315708_R1

open OMA.S_mo_315708 (IsTernaryRoot)

/-- The low-gcd case holds for any two subfields of a common number field. -/
def H1 : Prop :=
  ∀ (A B C : IntermediateField ℚ ℂ), FiniteDimensional ℚ C → A ≤ C → B ≤ C →
    Nat.gcd (Module.finrank ℚ A) (Module.finrank ℚ B) ≤ 2 →
    Module.finrank ℚ A * Module.finrank ℚ B ≤ 2 * Module.finrank ℚ C

/-- For large gcd, the multiple of the lcm must grow at least linearly with the gcd. -/
def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (d : ℕ) (a b : ℂ),
    IsTernaryRoot d a → IsTernaryRoot d b → a ≠ 0 → b ≠ 0 →
    (∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) →
    let m := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set ℂ))
    let n := Module.finrank ℚ (IntermediateField.adjoin ℚ ({b} : Set ℂ))
    let N := Module.finrank ℚ (IntermediateField.adjoin ℚ ({a, b} : Set ℂ))
    2 < Nat.gcd m n → Nat.gcd m n ≤ K * (N / Nat.lcm m n)

lemma degree_lcm_dvd {A B C : IntermediateField ℚ ℂ}
    (hA : A ≤ C) (hB : B ≤ C) :
    Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) ∣ Module.finrank ℚ C :=
  Nat.lcm_dvd (IntermediateField.finrank_dvd_of_le_right hA)
    (IntermediateField.finrank_dvd_of_le_right hB)

/-- Tower law and the product formula for gcd and lcm prove the special case. -/
theorem low_gcd_bound : H1 := by
  intro A B C hC hA hB hg
  have hpos : 0 < Module.finrank ℚ C := Module.finrank_pos
  have hl := Nat.le_of_dvd hpos (degree_lcm_dvd hA hB)
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul hg hl

private lemma integral_of_ternaryRoot {d : ℕ} {z : ℂ} (hz : IsTernaryRoot d z) :
    IsIntegral ℚ z := by
  obtain ⟨f, hf, _, _, hev⟩ := hz
  apply IsAlgebraic.isIntegral
  refine ⟨f.map (algebraMap ℤ ℚ), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).2 hf
  · rw [Polynomial.aeval_map_algebraMap]
    exact hev

theorem main : H1 → H2 → type_of% @OMA.S_mo_315708.main := by
  intro hlow hhigh
  obtain ⟨K, hK, hhigh⟩ := hhigh
  refine ⟨1 / ((K : ℝ) + 2), by positivity, ?_⟩
  intro d a b ha hb ha0 hb0 hind
  let A := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  let B := IntermediateField.adjoin ℚ ({b} : Set ℂ)
  let C := IntermediateField.adjoin ℚ ({a, b} : Set ℂ)
  let m := Module.finrank ℚ A
  let n := Module.finrank ℚ B
  let N := Module.finrank ℚ C
  have hA : A ≤ C := by
    apply IntermediateField.adjoin.mono
    simp
  have hB : B ≤ C := by
    apply IntermediateField.adjoin.mono
    simp
  have hC : FiniteDimensional ℚ C :=
    IntermediateField.finiteDimensional_adjoin_pair
      (integral_of_ternaryRoot ha) (integral_of_ternaryRoot hb)
  have hprod : m * n ≤ (K + 2) * N := by
    by_cases hg : Nat.gcd m n ≤ 2
    · exact (hlow A B C hC hA hB hg).trans (Nat.mul_le_mul_right N (by omega))
    · have hlarge : Nat.gcd m n ≤ K * (N / Nat.lcm m n) :=
        hhigh d a b ha hb ha0 hb0 hind (Nat.lt_of_not_ge hg)
      calc
        m * n = Nat.gcd m n * Nat.lcm m n := (Nat.gcd_mul_lcm m n).symm
        _ ≤ (K * (N / Nat.lcm m n)) * Nat.lcm m n := Nat.mul_le_mul_right _ hlarge
        _ = K * N := by rw [Nat.mul_assoc, Nat.div_mul_cancel (degree_lcm_dvd hA hB)]
        _ ≤ (K + 2) * N := Nat.mul_le_mul_right N (by omega)
  have hreal : (m : ℝ) * (n : ℝ) ≤ ((K : ℝ) + 2) * (N : ℝ) := by
    exact_mod_cast hprod
  change 1 / ((K : ℝ) + 2) * (m : ℝ) * (n : ℝ) ≤ (N : ℝ)
  rwa [one_div, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm (N : ℝ)]

end OMA.R_mo_315708_R1
