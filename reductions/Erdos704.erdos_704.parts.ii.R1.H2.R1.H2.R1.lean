import OMAReductions.R_Erdos704_erdos_704_parts_ii_R1_H2_R1
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1

open Filter
open scoped Topology

/-- Round the side length up to a multiple of k. The relative rounding cost vanishes. -/
private theorem upper (colors : ℕ → ℝ) (h : (∀ i : ℕ, 1 ≤ colors i) ∧ Monotone colors) (k : ℕ) (hk : 0 < k) (ε : ℝ) (he : 0 < ε)
    (hb : ∀ᶠ q : ℕ in atTop,
      colors (q * k) ≤ (colors k * Real.exp (ε * (k : ℝ) ^ 2)) ^ (q ^ 2))
    (b : ℝ) (hlt : Real.log (colors k) / (k : ℝ) ^ 2 + ε < b) :
    ∀ᶠ n : ℕ in atTop, Real.log (colors n) / (n : ℝ) ^ 2 < b := by
  let rate (i : ℕ) := Real.log (colors i) / (i : ℝ) ^ 2
  have hp (i : ℕ) : 0 < colors i := lt_of_lt_of_le zero_lt_one (h.1 i)
  have ht : Tendsto (fun n : ℕ => (1 + (k : ℝ) / n) ^ 2 * (rate k + ε))
      atTop (𝓝 (rate k + ε)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))).pow 2).mul_const (rate k + ε)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 hb
  filter_upwards [ht.eventually (gt_mem_nhds hlt), eventually_ge_atTop (Q * k),
    eventually_ge_atTop 1] with n hn hnQ hn1
  let q := n / k + 1
  have hq : Q ≤ q := le_trans ((Nat.le_div_iff_mul_le hk).2 hnQ) (Nat.le_succ _)
  have hlo : n ≤ q * k := by
    dsimp [q]
    rw [Nat.add_mul, one_mul]
    have hmod := Nat.mod_lt n hk
    have := Nat.mod_add_div n k
    rw [Nat.mul_comm k] at this
    omega
  have hhi : (q : ℝ) * k ≤ (n : ℝ) + k := by
    exact_mod_cast (show q * k ≤ n + k by
      simp only [q, Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n k) k)
  have hl := Real.log_le_log (hp n) ((h.2 hlo).trans (hQ q hq))
  rw [Real.log_pow, Real.log_mul (hp k).ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  push_cast at hl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 ≤ rate k + ε := add_nonneg
    (div_nonneg (Real.log_nonneg (h.1 k)) (sq_nonneg _)) he.le
  apply lt_of_le_of_lt _ hn
  calc
    rate n ≤ (q : ℝ) ^ 2 * (Real.log (colors k) + ε * (k : ℝ) ^ 2) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = ((q : ℝ) * k / n) ^ 2 * (rate k + ε) := by
      unfold rate
      field_simp
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hr
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ hn0, add_mul, one_mul, div_mul_cancel₀ _ hn0.ne']
      exact hhi

/-- Finiteness and monotonicity on squares, obtainable by grid coloring and zero padding. -/
def H1 : Prop :=
  let colors := fun k : ℕ => ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)
  (∀ k : ℕ, 1 ≤ colors k) ∧ Monotone colors

/-- For large blocks of dimension k², color q² copies together with arbitrarily
small exponential overhead per dimension. Only sufficiently large q are needed. -/
def H2 : Prop :=
  let colors := fun k : ℕ => ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ q : ℕ in atTop,
    colors (q * k) ≤ (colors k * Real.exp (ε * (k : ℝ) ^ 2)) ^ (q ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1.H2 := by
  intro h ha
  let colors := fun k : ℕ => ((Erdos704.unitDistanceGraph (k ^ 2)).chromaticNumber.toNat : ℝ)
  let rate (i : ℕ) := Real.log (colors i) / (i : ℝ) ^ 2
  change (∀ i : ℕ, 1 ≤ colors i) ∧ Monotone colors at h
  have hl : atTop.IsBoundedUnder (· ≥ ·) rate := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards with k
    exact div_nonneg (Real.log_nonneg (h.1 k)) (sq_nonneg (k : ℝ))
  have hu : atTop.IsCoboundedUnder (· ≥ ·) rate := by
    obtain ⟨k, hb, hk⟩ := ((ha 1 one_pos).and (eventually_gt_atTop 0)).exists
    exact isCoboundedUnder_ge_of_eventually_le atTop
      ((upper colors h k hk 1 one_pos hb (rate k + 1 + 1) (by linarith)).mono fun _ hx => hx.le)
  let a := liminf rate atTop
  refine ⟨a, show Tendsto rate atTop (𝓝 a) from tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    exact eventually_lt_of_lt_liminf hb hl
  · intro b hb
    let ε := (b - a) / 2
    have he : 0 < ε := by unfold ε; linarith
    have hf : ∃ᶠ k in atTop, rate k < a + ε :=
      frequently_lt_of_liminf_lt hu (lt_add_of_pos_right a he)
    obtain ⟨k, hk, hblock, hk0⟩ :=
      (hf.and_eventually ((ha ε he).and (eventually_gt_atTop 0))).exists
    exact upper colors h k hk0 ε he hblock b (by unfold ε at *; linarith)

end OMA.R_Erdos704_erdos_704_parts_ii_R1_H2_R1_H2_R1
