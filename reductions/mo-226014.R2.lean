import OMAStatements.S_mo_226014

/-!
Credit: @bigdegenenergy.

For real `z` outside `[-1/2, 1/2]`, the logarithm in `arcCoth (2 * z)` has
positive real argument. Each summand is real and at least one. This gives a
linear lower bound, leaving only the complementary admissible parameters.
-/

namespace OMA.R_mo_226014_R2

open Filter OMA.S_mo_226014
open scoped Topology

/-- On the exterior real rays the sum has a pointwise linear lower bound. -/
def H1 : Prop :=
  ∀ z : ℂ, z.im = 0 → (1 / 2 : ℝ) < |z.re| →
    ∀ n : ℕ, (n : ℝ) ≤ (coshSum z n).re

/-- The remaining admissible parameters are nonreal or have small real part. -/
def H2 : Prop :=
  ∀ z : ℂ, z.re ≠ 0 → 2 * z ≠ 1 → 2 * z ≠ -1 →
    (z.im ≠ 0 ∨ |z.re| ≤ (1 / 2 : ℝ)) →
    ¬ ∃ L : ℂ, Tendsto (coshSum z) atTop (𝓝 L)

lemma real_linear_bound : H1 := by
  intro z hi hr n
  have hz : (z.re : ℂ) = z := by
    simpa [hi] using Complex.re_add_im z
  have hq : 0 ≤ (2 * z.re + 1) / (2 * z.re - 1) := by
    rcases lt_abs.mp hr with h | h
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have hqcast : (((2 * z.re + 1) / (2 * z.re - 1) : ℝ) : ℂ) =
      (2 * z + 1) / (2 * z - 1) := by
    push_cast
    rw [hz]
  have ha : arcCoth (2 * z) =
      ((Real.log ((2 * z.re + 1) / (2 * z.re - 1)) / 2 : ℝ) : ℂ) := by
    rw [arcCoth, ← hqcast, ← Complex.ofReal_log hq, Complex.ofReal_div] <;> norm_num
  rw [coshSum, Complex.re_sum]
  calc
    (n : ℝ) = ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
      simp [Nat.card_Icc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hhi
      have hs : 1 ≤ Real.sqrt ((n : ℝ) / j) :=
        Real.one_le_sqrt.mpr ((one_le_div hjpos).mpr hjn)
      rw [ha, ← hz, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_cosh, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact one_le_mul_of_one_le_of_one_le hs (Real.one_le_cosh _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_226014.main := by
  intro h₁ h₂ z hre hp hm
  by_cases hi : z.im = 0
  · by_cases hr : (1 / 2 : ℝ) < |z.re|
    · rintro ⟨L, hL⟩
      have hg : Tendsto (fun n => (coshSum z n).re) atTop atTop :=
        tendsto_atTop_mono (h₁ z hi hr) tendsto_natCast_atTop_atTop
      exact not_tendsto_atTop_of_tendsto_nhds
        (Complex.continuous_re.continuousAt.tendsto.comp hL) hg
    · exact h₂ z hre hp hm (Or.inr (le_of_not_gt hr))
  · exact h₂ z hre hp hm (Or.inl hi)

end OMA.R_mo_226014_R2
