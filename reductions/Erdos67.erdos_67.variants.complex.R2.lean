import FormalConjectures.ErdosProblems.«67»

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos67_erdos_67_variants_complex_R2

open Filter
open scoped BigOperators Topology

/-- A convergent positive dilation gives linear growth on a single progression. -/
def H1 : Prop :=
  ∀ (f : ℕ → Metric.sphere (0 : ℂ) 1) (q : ℕ) (z : Metric.sphere (0 : ℂ) 1),
    1 ≤ q → Tendsto (fun n : ℕ => (f (q * n)).1) atTop (𝓝 z.1) →
    ∃ d : ℕ, 1 ≤ d ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) / 2 ≤ ‖∑ k ∈ Finset.Icc 1 m, (f (k * d)).1‖

/-- The remaining assertion, in contrapositive form: a uniform bound on all
homogeneous progression sums forces some positive dilation to converge. -/
def H2 : Prop :=
  ∀ (f : ℕ → Metric.sphere (0 : ℂ) 1) (C : ℝ), 0 < C →
    (∀ d m : ℕ, 1 ≤ d → 1 ≤ m → ‖∑ k ∈ Finset.Icc 1 m, (f (k * d)).1‖ ≤ C) →
    ∃ q : ℕ, 1 ≤ q ∧ ∃ z : Metric.sphere (0 : ℂ) 1,
      Tendsto (fun n : ℕ => (f (q * n)).1) atTop (𝓝 z.1)

lemma convergent_dilation : H1 := by
  intro f q z hq hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  let d := q * max 1 N
  have hd : 1 ≤ d := Nat.mul_le_mul hq (le_max_left 1 N)
  refine ⟨d, hd, ?_⟩
  intro m _
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 m) : ‖(f (k * d)).1 - z.1‖ ≤ 1 / 2 := by
    have hk₁ : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmul : max 1 N ≤ k * max 1 N := by
      simpa only [one_mul] using Nat.mul_le_mul_right (max 1 N) hk₁
    have hindex : k * d = q * (k * max 1 N) := by
      dsimp [d]
      ac_rfl
    rw [hindex, ← dist_eq_norm]
    exact (hN _ ((le_max_right 1 N).trans hmul)).le
  have hcard : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
  have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  -- Compare the progression sum to a sum of m copies of the limit.
  have hconst : ‖∑ _k ∈ Finset.Icc 1 m, z.1‖ = (m : ℝ) := by
    simp [Finset.sum_const, hcard, RCLike.norm_nsmul (K := ℝ), hz, nsmul_eq_mul]
  have herr : ‖∑ k ∈ Finset.Icc 1 m, ((f (k * d)).1 - z.1)‖ ≤ (m : ℝ) / 2 := by
    calc
      _ ≤ ∑ _k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) := norm_sum_le_of_le _ hterm
      _ = (m : ℝ) / 2 := by simp [Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [Finset.sum_sub_distrib] at herr
  have htriangle := norm_le_norm_add_norm_sub
    (∑ k ∈ Finset.Icc 1 m, (f (k * d)).1) (∑ _k ∈ Finset.Icc 1 m, z.1)
  rw [hconst] at htriangle
  linarith

theorem main : H1 → H2 → type_of% @Erdos67.erdos_67.variants.complex := by
  intro h₁ h₂ f C hC
  -- Failure at C gives a uniform bound, so H2 supplies a convergent dilation.
  by_contra h
  have hb (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) :
      ‖∑ k ∈ Finset.Icc 1 m, (f (k * d)).1‖ ≤ C :=
    le_of_not_gt fun hgt => h ⟨d, hd, m, hm, hgt⟩
  obtain ⟨q, hq, z, hlim⟩ := h₂ f C hC hb
  obtain ⟨d, hd, hlinear⟩ := h₁ f q z hq hlim
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C)
  have hm₀ : (0 : ℝ) < (m : ℝ) := by linarith
  have hm₁ : 1 ≤ m := by exact_mod_cast hm₀
  have hlo := hlinear m hm₁
  have hhi := hb d m hd hm₁
  linarith

end OMA.R_Erdos67_erdos_67_variants_complex_R2
