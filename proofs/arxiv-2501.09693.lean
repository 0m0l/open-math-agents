import OMAStatements.S_arxiv_2501_09693
import Mathlib

open Filter Topology Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_09693.main := by
  intro α ℓ hα hℓ μ hμ0 hμ β hβ
  have hsh : ∀ n, Summable (fun j => μ (n + j)) := by
    intro n
    have := (summable_nat_add_iff n).mpr hμ
    simpa [add_comm] using this
  have hrec : ∀ n, β n = μ n + β (n + 1) := by
    intro n
    rw [hβ, hβ, (hsh n).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    exact tsum_congr (fun j => by rw [show n + (j + 1) = n + 1 + j by ring])
  have hβ0 : ∀ n, 0 ≤ β n := fun n => by rw [hβ]; exact tsum_nonneg (fun j => hμ0 _)
  have hβanti : ∀ n, β (n + 1) ≤ β n := fun n => by rw [hrec n]; linarith [hμ0 n]
  have hβle : ∀ n, β n ≤ β 0 := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ n ih => exact (hβanti n).trans ih
  have hd0 : ∀ n, 0 ≤ α (n + 1) - α n := fun n => by linarith [hα (Nat.le_succ n)]
  have hterm0 : ∀ n, 0 ≤ (α (n + 1) - α n) * β (n + 1) := fun n => mul_nonneg (hd0 n) (hβ0 _)
  have htel : ∀ N, ∑ k ∈ range N, (α (k + 1) - α k) = α N - α 0 := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have hsum : Summable (fun n => (α (n + 1) - α n) * β (n + 1)) := by
    refine summable_of_sum_range_le hterm0 (c := (ℓ - α 0) * β 0) (fun N => ?_)
    calc ∑ k ∈ range N, (α (k + 1) - α k) * β (k + 1)
        ≤ ∑ k ∈ range N, (α (k + 1) - α k) * β 0 :=
          sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hβle _) (hd0 k))
      _ = (α N - α 0) * β 0 := by rw [← sum_mul, htel]
      _ ≤ (ℓ - α 0) * β 0 := mul_le_mul_of_nonneg_right (by linarith [hℓ N]) (hβ0 0)
  refine ⟨hsum, ?_⟩
  have hP : ∀ N, ∑ n ∈ range N, μ n * α n =
      α 0 * β 0 - α N * β N + ∑ k ∈ range N, (α (k + 1) - α k) * β (k + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ih, hrec N]; ring
  have hαb : ∀ n, |α n| ≤ |α 0| + |ℓ| := by
    intro n
    have h1 : α 0 ≤ α n := hα (Nat.zero_le n)
    have h2 := hℓ n
    rw [abs_le]; constructor <;>
      linarith [abs_nonneg (α 0), abs_nonneg ℓ, neg_abs_le (α 0), le_abs_self ℓ, le_abs_self (α 0)]
  have hμα : Summable (fun n => μ n * α n) := by
    refine Summable.of_norm_bounded (g := fun n => (|α 0| + |ℓ|) * μ n) (hμ.mul_left _) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ0 n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hαb n) (hμ0 n)
  have hβlim : Tendsto β atTop (𝓝 0) := by
    have := tendsto_sum_nat_add μ
    refine this.congr (fun n => ?_)
    rw [hβ]; exact tsum_congr (fun j => by rw [add_comm])
  have hαβ : Tendsto (fun N => α N * β N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N => (|α 0| + |ℓ|) * β N) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ0 N)]
      exact mul_le_mul_of_nonneg_right (hαb N) (hβ0 N)
    · simpa using hβlim.const_mul (|α 0| + |ℓ|)
  have h1 := hμα.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N => α 0 * β 0 - α N * β N +
      ∑ k ∈ range N, (α (k + 1) - α k) * β (k + 1)) atTop
      (𝓝 (α 0 * β 0 - 0 + ∑' n, (α (n + 1) - α n) * β (n + 1))) :=
    (tendsto_const_nhds.sub hαβ).add hsum.hasSum.tendsto_sum_nat
  have h3 := tendsto_nhds_unique h1 (h2.congr (fun N => (hP N).symm))
  linarith
