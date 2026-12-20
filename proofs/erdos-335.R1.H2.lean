import OMAReductions.R_erdos_335_R1

-- Problem: Erdős Problem 335, an instance with residue classes mod 5
-- Upstream: formal-conjectures statements/erdos-335.lean (declaration OMA.S_erdos_335.main)
-- Credit: @yhay81
-- A set {k : P (k % 5)} has density #{r < 5 : P r} / 5 (the count over [0, 5q + s) is
-- q #{r < 5 : P r} + O(1)); and A + B = {n : n % 5 ∈ {0, 1, 2, 3}}.

open Filter Topology Finset

namespace OMA.P335

open OMA.S_erdos_335

section

variable (P : ℕ → Prop) [DecidablePred P]

/-- The indicator of `P (k % 5)`. -/
def f (k : ℕ) : ℕ := if P (k % 5) then 1 else 0

/-- The count over `[0, n)`. -/
def cnt (n : ℕ) : ℕ := ∑ k ∈ range n, f P k

theorem f_periodic (q j : ℕ) : f P (5 * q + j) = f P j := by
  unfold f; rw [Nat.mul_add_mod]

theorem cnt_add (q s : ℕ) : cnt P (5 * q + s) = cnt P (5 * q) + cnt P s := by
  unfold cnt
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => f_periodic P q j

theorem cnt_mul (q : ℕ) : cnt P (5 * q) = q * cnt P 5 := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    rw [show 5 * (q + 1) = 5 * q + 5 by ring, cnt_add, ih]
    ring

theorem cnt_le (n : ℕ) : cnt P n ≤ n := by
  unfold cnt
  calc ∑ k ∈ range n, f P k ≤ ∑ _k ∈ range n, 1 :=
        Finset.sum_le_sum fun k _ => by unfold f; split_ifs <;> simp
    _ = n := by simp

theorem ncard_eq (n : ℕ) : ({k | P (k % 5)} ∩ Set.Iio n).ncard = cnt P n := by
  have : ({k | P (k % 5)} ∩ Set.Iio n) = ↑((range n).filter fun k => P (k % 5)) := by
    ext k; simp [and_comm]
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  rfl

theorem density (K : ℕ) (hK : cnt P 5 = K) :
    HasDensity {k | P (k % 5)} ((K : ℝ) / 5) := by
  have hK5 : K ≤ 5 := hK ▸ cnt_le P 5
  unfold HasDensity
  simp_rw [ncard_eq]
  have lo : Tendsto (fun n : ℕ => (K : ℝ) / 5 - 4 / n) atTop (𝓝 ((K : ℝ) / 5)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  have hi : Tendsto (fun n : ℕ => (K : ℝ) / 5 + 4 / n) atTop (𝓝 ((K : ℝ) / 5)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hdec : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
    have hs : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hc : cnt P n = n / 5 * K + cnt P (n % 5) := by
      conv_lhs => rw [hdec]
      rw [cnt_add, cnt_mul, hK]
    have hcs : cnt P (n % 5) ≤ 4 := by have := cnt_le P (n % 5); omega
    have hcR : (cnt P n : ℝ) = ((n / 5 : ℕ) : ℝ) * K + (cnt P (n % 5) : ℝ) := by
      rw [hc]; push_cast; ring
    have hnR : (n : ℝ) = 5 * ((n / 5 : ℕ) : ℝ) + ((n % 5 : ℕ) : ℝ) := by
      conv_lhs => rw [hdec]
      push_cast; ring
    have hsR : ((n % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : n % 5 ≤ 4)
    have hcsR : (cnt P (n % 5) : ℝ) ≤ 4 := by exact_mod_cast hcs
    have hK5R : (K : ℝ) ≤ 5 := by exact_mod_cast hK5
    have h0 : (0 : ℝ) ≤ ((n % 5 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (cnt P (n % 5) : ℝ) := Nat.cast_nonneg _
  · show (K : ℝ) / 5 - 4 / n ≤ (cnt P n : ℝ) / n
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ (4 : ℝ) hn'.ne', hcR]
    rw [hnR]
    nlinarith
  · show (cnt P n : ℝ) / n ≤ (K : ℝ) / 5 + 4 / n
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ (4 : ℝ) hn'.ne', hcR]
    rw [hnR]
    nlinarith

end

theorem sumset_eq :
    Set.image2 (· + ·) A B = {k | k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3} := by
  ext n
  simp only [Set.mem_image2, A, B, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    omega
  · intro h
    rcases h with h | h | h | h
    · exact ⟨0, by omega, n, by omega, by omega⟩
    · exact ⟨1, by omega, n - 1, by omega, by omega⟩
    · exact ⟨0, by omega, n, by omega, by omega⟩
    · exact ⟨1, by omega, n - 1, by omega, by omega⟩

end OMA.P335

open OMA.S_erdos_335 OMA.P335 in
theorem vend_root_main : type_of% @OMA.S_erdos_335.main := by
  refine ⟨?_, ?_, ?_⟩
  · have := density (fun r => r = 0 ∨ r = 1) 2 (by decide)
    norm_num at this
    exact this
  · have := density (fun r => r = 0 ∨ r = 2) 2 (by decide)
    norm_num at this
    exact this
  · rw [sumset_eq]
    have := density (fun r => r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) 4 (by decide)
    norm_num at this ⊢
    exact this

-- Step H2 of the merged reduction reductions/erdos-335.R1.lean: conjunct 2 of 3 of the
-- root statement; the vendored root above proves the whole conjunction.
theorem OMA.solution : OMA.R_erdos_335_R1.H2 := by
  unfold OMA.R_erdos_335_R1.H2
  exact vend_root_main.2.1
