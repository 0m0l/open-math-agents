import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2

/-!
# Uniform block bounds imply decay of growing prefix averages
Credit: @Oceanswave

Fix the block length after choosing the desired error. Each complete block
then contributes at most that error per term. The incomplete final block
costs less than one block length, independently of the prefix length.
-/

namespace OMA.BlockAverage
open Finset Filter
open scoped Topology

lemma tiled (f : ℕ → ℝ) (m N : ℕ) (e : ℝ)
    (block : ∀ b, b + m ≤ N → (∑ i ∈ range m, f (b+i)) ≤ (m:ℝ)*e) :
    ∀ q : ℕ, q*m ≤ N → (∑ i ∈ range (q*m), f i) ≤ (q*m:ℕ)*e := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul]
    intro h
    rw [sum_range_add,Nat.cast_add,add_mul]
    exact add_le_add (ih (by omega)) (block _ h)

lemma sum_initial_segment (f : ℕ → ℝ) (m h N : ℕ) (hm : 0 < m) (hh : h ≤ N) {e : ℝ} (he : 0 ≤ e)
    (one : ∀ i, f i ≤ 1)
    (block : ∀ b, b + m ≤ N → (∑ i ∈ range m, f (b+i)) ≤ (m:ℝ)*e) :
    (∑ i ∈ range h, f i) ≤ (h:ℝ)*e + m := by
  have partition : h / m * m + h % m = h := by
    rw [Nat.mul_comm, Nat.add_comm,Nat.mod_add_div]
  have full : h / m * m ≤ h := by omega
  have tail : (∑ i ∈ range (h%m), f (h/m*m+i)) ≤ (h%m:ℕ) := by
    simpa using sum_le_sum (s := range (h%m)) (fun i _ => one (h/m*m+i))
  conv_lhs => rw [← partition,sum_range_add]
  apply add_le_add
  · exact (tiled f m N e block _ (full.trans hh)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr full) he)
  · exact tail.trans (Nat.cast_le.mpr (Nat.le_of_lt (Nat.mod_lt _ hm)))

end OMA.BlockAverage

open Finset Filter
open scoped Topology

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H3 := by
  intro f H hgrows hN hbound hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have half : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := hb (ε/2) half
  let m := max M 1
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  obtain ⟨K,hK⟩ := exists_nat_gt ((m:ℝ)/(ε/2))
  filter_upwards [hM,hN,eventually_ge_atTop (m*m), hgrows.eventually_ge_atTop (max K 1)]
    with N good hn hs large
  have hp : 0 < H N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K 1).trans large)
  have hpR : 0 < (H N : ℝ) := by exact_mod_cast hp
  have hK' : (K:ℝ) ≤ H N := by exact_mod_cast (le_max_left K 1).trans large
  have small := (div_lt_iff₀ half).mp (hK.trans_le hK')
  have bound := OMA.BlockAverage.sum_initial_segment (f N) m (H N) N hm hn half.le
    (fun i => (hbound N i).2) (good m (le_max_left _ _) hs)
  have pos : 0 ≤ (∑ i ∈ range (H N), f N i) / (H N : ℝ) :=
    div_nonneg (sum_nonneg (fun i _ => (hbound N i).1)) hpR.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos,div_lt_iff₀ hpR]
  linarith
