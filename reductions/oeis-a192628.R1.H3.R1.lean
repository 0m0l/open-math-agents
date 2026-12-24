import OMAReductions.R_oeis_a192628_R1
import Mathlib

-- Credit: @Zihanbubu
/-!
The series in both steps is the triangular series quotient from
J. Cooper and A. Riasanovsky, J. Integer Sequences 16 (2013), 13.1.8,
Definition 24 and Theorem 25. The first step asks for that extraction
over F₂. The second concerns only local sums of the triangular quotient,
including a possibly incomplete last block. No pointwise bound on
every block, independence assumption or prescribed rate is required.
-/
namespace OMA.R_oeis_a192628_R1_H3_R1
open Filter Finset OMA.S_oeis_a192628
open scoped Classical Topology

/-- Extract the progression using the triangular series, with the
even triangular exponents halved in the denominator. -/
def H1 : Prop :=
  let T : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = k then 1 else 0) ^ 4 *
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = 2*k then 1 else 0)⁻¹
  ∀ k : ℕ, 16*k+7 ∈ S ↔ PowerSeries.coeff k T ≠ 0

/-- The signs have arbitrarily small mean squared block bias at
suitable fixed scales, uniformly for sufficiently long prefixes. -/
def H2 : Prop :=
  let T : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = k then 1 else 0) ^ 4 *
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = 2*k then 1 else 0)⁻¹
  let f : ℕ → ℝ := fun k => if PowerSeries.coeff k T ≠ 0 then 1 else -1
  ∀ d : ℝ, 0 < d → ∃ L : ℕ, 0 < L ∧ ∀ᶠ M : ℕ in atTop,
    (∑ q ∈ range (M/L+1), (∑ k ∈ range M, if k/L = q then f k else 0)^2) ≤
      d * M * L

lemma block_bound (f : ℕ → ℝ) (M L : ℕ) {d : ℝ}
    (hd : 0 < d) (_hL : 0 < L) (hm : L ≤ M)
    (h : (∑ q ∈ range (M/L+1), (∑ k ∈ range M, if k/L = q then f k else 0)^2) ≤
      d * M * L) :
    (∑ k ∈ range M, f k)^2 ≤ 2*d*(M : ℝ)^2 := by
  let B := fun q : ℕ => ∑ k ∈ range M, if k/L = q then f k else 0
  have hb : (∑ q ∈ range (M/L+1), B q) = ∑ k ∈ range M, f k := by
    unfold B
    rw [Finset.sum_comm]
    refine sum_congr rfl ?_
    intro k hk
    have hq : k / L < M / L + 1 := Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hk).le)
    simp [Finset.sum_ite_eq, hq]
  have card : ((M / L + 1 : ℕ) : ℝ) * L ≤ 2 * (M : ℝ) := by
    have h' : (M / L + 1)*L ≤ 2*M := by
      rw [Nat.add_mul, one_mul]
      have := Nat.div_mul_le_self M L
      omega
    exact_mod_cast h'
  rw [← hb]
  calc
    _ ≤ ((range (M/L+1)).card : ℝ) * ∑ q ∈ range (M/L+1), B q ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ ((M / L + 1 : ℕ) : ℝ) * (d * M * L) := by
      rw [card_range]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right card (show 0 ≤ d * (M:ℝ) by positivity)]

lemma translate_count (U : Set ℕ) (N : ℕ) :
    Set.ncard {k : ℕ | k < N ∧ k ∈ U ∧ k % 16 = 7} =
      ((range ((N+8)/16)).filter (fun k => 16*k+7 ∈ U)).card := by
  let A := (range ((N+8)/16)).filter (fun k => 16*k+7 ∈ U)
  have e : {k : ℕ | k < N ∧ k ∈ U ∧ k % 16 = 7} =
      (fun k : ℕ => 16*k+7) '' (↑A : Set ℕ) := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_image, mem_coe, mem_filter, mem_range]
    constructor
    · rintro ⟨h, hx, hv⟩
      have ex : 16*(x/16)+7 = x := by omega
      exact ⟨x/16, ⟨by omega, by rw [ex]; exact hx⟩, ex⟩
    · rintro ⟨k, ⟨hk, hu⟩, rfl⟩
      exact ⟨by omega, hu, by omega⟩
  rw [e, Set.ncard_image_of_injective _ (by intro a b; dsimp; omega), Set.ncard_coe_finset]

lemma signs (U : Set ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k = if 16*k+7 ∈ U then 1 else -1) (N : ℕ) :
    (∑ k ∈ range ((N+8)/16), f k) =
      2 * (Set.ncard {k : ℕ | k < N ∧ k ∈ U ∧ k % 16 = 7} : ℝ) - ((N+8)/16 : ℕ) := by
  have e (k : ℕ) : f k = 2 * (if 16*k+7 ∈ U then (1:ℝ) else 0) - 1 := by
    rw [hf]; split <;> norm_num
  simp_rw [e]
  rw [sum_sub_distrib, ← mul_sum, translate_count]
  simp [Finset.sum_boole]

lemma to_density (U : Set ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f k = if 16*k+7 ∈ U then 1 else -1)
    (h : ∀ d : ℝ, 0 < d → ∃ L : ℕ, 0 < L ∧ ∀ᶠ M : ℕ in atTop,
      (∑ q ∈ range (M/L+1), (∑ k ∈ range M, if k/L = q then f k else 0)^2) ≤
        d * M * L) :
    Tendsto (fun N : ℕ => (Set.ncard {k : ℕ | k < N ∧ k ∈ U ∧ k % 16 = 7} : ℝ) / N)
      atTop (𝓝 (1/32)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨L,hL,w⟩ := h (ε^2/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.1 w
  filter_upwards [eventually_ge_atTop (16*(K+L+1)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/ε))] with N hN hn
  let M := (N+8)/16
  have hm : L ≤ M := by unfold M; omega
  have hmk : K ≤ M := by unfold M; omega
  have est := block_bound f M L (by positivity) hL hm (hK M hmk)
  have bd : |∑ k ∈ range M, f k| ≤ ε * M := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
    exact est.trans_eq (by ring)
  have sl : (M:ℝ) ≤ N := by exact_mod_cast (show M ≤ N by unfold M; omega)
  have up : 16 * (M:ℝ) ≤ (N:ℝ) + 8 := by
    exact_mod_cast (show 16*M ≤ N+8 by unfold M; omega)
  have lo : (N:ℝ) ≤ 16 * (M:ℝ) + 7 := by
    exact_mod_cast (show N ≤ 16*M+7 by unfold M; omega)
  have ne : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have large : (1:ℝ) < ε * N := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  have hh := abs_le.mp (bd.trans (mul_le_mul_of_nonneg_left sl hε.le))
  dsimp only [M] at hh
  rw [signs U f hf N] at hh
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ ne]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ne]
    linarith

theorem main : H1 → H2 → OMA.R_oeis_a192628_R1.H3 := by
  intro a b
  let T : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = k then 1 else 0) ^ 4 *
    (PowerSeries.mk fun k => if ∃ m : ℕ, m*(m+1)/2 = 2*k then 1 else 0)⁻¹
  let f : ℕ → ℝ := fun k => if PowerSeries.coeff k T ≠ 0 then 1 else -1
  have ha : ∀ k : ℕ, 16*k+7 ∈ S ↔ PowerSeries.coeff k T ≠ 0 := a
  refine to_density S f ?_ b
  intro k
  simp only [ha k, f]

end OMA.R_oeis_a192628_R1_H3_R1
