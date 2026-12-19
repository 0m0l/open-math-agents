import FormalConjectures.ErdosProblems.«882»

/-!
# Erdős Problem 882
Upper estimate: the nonempty subset sums of a maximal antichain are distinct and at most `k n`,
so `2^k ≤ k n + 2`. Lower estimate: the shifted binary construction `(m+1) 2^m + 2^i`
(Csaba Sándor, as reported by Paul Erdős, 1998), with a popcount argument.
Reused from the incumbent proof: the subset-sum injectivity count, the shifted binary
construction and its block/carry analysis, the popcount `wt` via `bitIndices` with its
parity-induction subadditivity and `wt ((k+2) u) ≤ (k+1) wt u`, and squeezing the ratio
with `log x = o(x)`. New here: one bound for the `sSup` set, Mathlib's `subset_map_iff`,
`geomSum_injective`, nlinarith for the block separation, and a single symmetric error term.
-/

open Finset Filter Real Erdos882 Topology

namespace OMA

private def wt (n : ℕ) : ℕ := n.bitIndices.length

private theorem wt_add : ∀ N a b, a + b ≤ N → wt (a + b) ≤ wt a + wt b
  | 0, a, b, h => by simp [show a = 0 by omega, show b = 0 by omega, wt]
  | N+1, a, b, h => by
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' b <;>
      have := wt_add N x y (by omega)
    · rw [← mul_add]; simpa [wt] using this
    · rw [show 2*x+(2*y+1) = 2*(x+y)+1 by ring]; simp [wt] at *; omega
    · rw [show 2*x+1+2*y = 2*(x+y)+1 by ring]; simp [wt] at *; omega
    · have := wt_add N (x+y) 1 (by omega)
      rw [show 2*x+1+(2*y+1) = 2*(x+y+1) by ring]; simp [wt] at *; omega

private theorem wt_mul (u : ℕ) : ∀ k, wt ((k+2)*u) ≤ (k+1)*wt u
  | 0 => by simp [wt]
  | k+1 => by
    have := wt_add _ ((k+2)*u) u le_rfl
    rw [show (k+1+2)*u = (k+2)*u + u by ring]; nlinarith [wt_mul u k]

private theorem wt_sum (S : Finset ℕ) : wt (∑ i ∈ S, 2^i) = S.card := by
  rw [wt, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup, toFinset_bitIndices_sum_two_pow]

private theorem key {m q : ℕ} {S T : Finset ℕ} (hS : S ⊆ range m) (hT : T ⊆ range m)
    (hs : S.Nonempty) (ht : T.Nonempty) (hne : S ≠ T)
    (h : ∑ i ∈ T, ((m+1)*2^m + 2^i) = (∑ i ∈ S, ((m+1)*2^m + 2^i)) * q) : False := by
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  have hx := Nat.geomSum_lt le_rfl fun i hi => mem_range.1 (hS hi)
  have hy := Nat.geomSum_lt le_rfl fun i hi => mem_range.1 (hT hi)
  have ha := card_pos.2 hs
  have hb := card_pos.2 ht
  have hbm : T.card ≤ m := by simpa using card_le_card hT
  have hP := Nat.le_mul_of_pos_left (2^m) m.succ_pos
  obtain ⟨hbq, hyq⟩ : T.card = S.card * q ∧ ∑ i ∈ T, 2^i = (∑ i ∈ S, 2^i) * q := by
    generalize ∑ i ∈ S, 2^i = x at *
    generalize ∑ i ∈ T, 2^i = y at *
    generalize hB : (m+1)*2^m = B at *
    have hJ : B ≤ S.card * B + x := by nlinarith [Nat.mul_le_mul_right B ha]
    have hqm : q ≤ m := by
      by_contra! hc
      nlinarith [Nat.mul_le_mul_left B hc, Nat.mul_le_mul_right B hbm, Nat.mul_le_mul_right q hJ]
    have hxq : x * q < B := by nlinarith [Nat.mul_le_mul hx.le hqm]
    have hbq : T.card = S.card * q := by
      by_contra hc
      rcases Nat.lt_or_gt_of_ne hc with hc | hc <;> nlinarith [Nat.mul_le_mul_right B hc]
    exact ⟨hbq, by rw [hbq] at h; linarith⟩
  rcases q with _ | _ | k
  · omega
  · exact hne (geomSum_injective le_rfl (by simpa using hyq.symm))
  · have := wt_mul (∑ i ∈ S, 2^i) k
    rw [show (k+2)*∑ i ∈ S, 2^i = ∑ i ∈ T, 2^i by linarith, wt_sum, wt_sum] at this
    nlinarith

private theorem bdd (n : ℕ) : BddAbove {k | ∃ A ⊆ Icc 1 n, IsSubsetSumAntichain A ∧ A.card = k} :=
  ⟨n, by rintro _ ⟨A, h, -, rfl⟩; simpa using card_le_card h⟩

private theorem lower (m n : ℕ) (hn : (m+2)*2^m ≤ n) : m ≤ maxAntichainCard n := by
  refine (le_csSup (bdd n) ⟨(range m).map ⟨fun i => (m+1)*2^m + 2^i,
    fun i j h => Nat.pow_right_injective le_rfl (Nat.add_left_cancel h)⟩, ?_, ?_, rfl⟩).trans'
    (by simp)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.1 ha
    have := Nat.pow_le_pow_right two_pos (mem_range.1 hi).le
    show (m+1)*2^m + 2^i ∈ _
    rw [mem_Icc]
    constructor <;> nlinarith [Nat.one_le_two_pow (n := i)]
  · rintro U hU V hV hu hv hne ⟨q, hq⟩
    obtain ⟨S, hS, rfl⟩ := subset_map_iff.1 hU
    obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 hV
    simp only [sum_map, map_nonempty, ne_eq, Finset.map_inj] at *
    exact key hS hT hu hv hne hq

private theorem upper (n : ℕ) : 2 ^ maxAntichainCard n ≤ maxAntichainCard n * n + 2 := by
  obtain ⟨A, hA, hanti, hk⟩ : maxAntichainCard n ∈ _ :=
    Nat.sSup_mem ⟨0, ∅, empty_subset _, by simp [IsSubsetSumAntichain], rfl⟩ (bdd n)
  have := card_le_card_of_injOn (fun S => ∑ a ∈ S, a) (s := A.powerset.erase ∅)
    (t := range (A.card * n + 1)) ?_ ?_
  · rw [card_erase_of_mem (empty_mem_powerset A), card_powerset, card_range] at this
    rw [← hk]; omega
  · intro S hS
    rw [mem_coe, mem_erase, mem_powerset] at hS
    exact mem_range.2 (Nat.lt_succ_of_le ((sum_le_card_nsmul S _ n fun a ha =>
      (mem_Icc.1 (hA (hS.2 ha))).2).trans (Nat.mul_le_mul_right n (card_le_card hS.2))))
  · intro S hS T hT h
    rw [mem_coe, mem_erase, mem_powerset, ← nonempty_iff_ne_empty] at hS hT
    by_contra hne
    exact hanti S hS.2 T hT.2 hS.1 hT.1 hne (dvd_of_eq h)

end OMA

open OMA in
/-- The maximum subset-sum antichain size is asymptotic to the binary logarithm. -/
theorem OMA.solution : type_of% @Erdos882.erdos_882 := by
  have hK : Tendsto maxAntichainCard atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop _).mono (lower m)
  have hL := log_pos one_lt_two
  have h0 : Tendsto (fun n => 2 * log (maxAntichainCard n) / (log 2 * maxAntichainCard n))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using ((tendsto_pow_log_div_mul_add_atTop (log 2) 0 1 hL.ne').comp
      (tendsto_natCast_atTop_atTop.comp hK)).const_mul 2
  suffices h : Tendsto (fun n : ℕ => logb 2 n / maxAntichainCard n) atTop (𝓝 1) by
    simpa using h.inv₀ one_ne_zero
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ h0)
  filter_upwards [eventually_ge_atTop 1, tendsto_atTop.1 hK 4] with n hn hk
  have h1 := upper n
  have h2 := fun m => lower m n
  generalize maxAntichainCard n = k at *
  have h3 : n ≤ k^2*2^k := by
    by_contra! h
    have := h2 (k+1) (by
      rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (2^k) (show 2*k+6 ≤ k^2 by nlinarith)])
    omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp := mul_pos hL hk0
  have l1 := log_le_log (by positivity) (show (2:ℝ)^k ≤ k^2 * n by
    exact_mod_cast h1.trans (by nlinarith [Nat.mul_le_mul_right (k*n) hk]))
  have l2 := log_le_log hn0 (show (n:ℝ) ≤ k^2 * 2^k by exact_mod_cast h3)
  rw [log_mul (pow_pos hk0 2).ne' hn0.ne', log_pow, log_pow] at l1
  rw [log_mul (pow_pos hk0 2).ne' (by positivity), log_pow, log_pow] at l2
  push_cast at l1 l2
  rw [logb, div_div, div_sub_one hp.ne', Real.norm_eq_abs, abs_div, abs_of_pos hp]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩
