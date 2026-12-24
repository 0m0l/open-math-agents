import FormalConjectures.ErdosProblems.«243»

/-!
# Erdős–Straus / Badea rigidity reduction for Erdős Problem 243

We reduce `Erdos243.erdos_243` to two hypotheses:

* `H1` (eventual Sylvester lower bound): any strictly increasing sequence `a : ℕ → ℕ` with
  `a n / a (n - 1) ^ 2 → 1` and rational reciprocal sum eventually satisfies
  `a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n`.
* `H2` (telescoping tail bound): whenever `a k ≥ 2` and `a k ^ 2 - a k + 1 ≤ a (k + 1)`
  for all `k ≥ N`, the rational tail `∑' k, 1 / a (n + k)` is at most `1 / (a n - 1)`.

Inside `main`, we prove the Erdős–Straus (1964) / Badea (1987) integer-denominator descent:
clearing the denominator of the rational sum `s = ∑' k, 1 / a k` together with the prefix
product `∏ k ∈ Ico 1 n, a k` (handling `a 0 = 0` via `if a 0 = 0 then 1 else a 0`) produces
a positive integer sequence `t n` that is antitone for `n ≥ N` by `H2`, hence eventually
constant. Stationarity forces `R n = 1 / (a n - 1)` for all large `n`, and subtracting
consecutive tails yields `a (n + 1) = a n ^ 2 - a n + 1`.
-/

namespace OMA.R_Erdos243_erdos_243_R3

open Filter Finset
open scoped Topology

private lemma eventually_const_of_antitone_nat (m : ℕ → ℕ) (N : ℕ)
    (h : ∀ n ≥ N, m (n + 1) ≤ m n) : ∃ N₁ ≥ N, ∀ n ≥ N₁, m n = m N₁ := by
  have hle : ∀ {k n : ℕ}, N ≤ k → k ≤ n → m n ≤ m k := by
    intro k n hk hkn
    induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hkn ih => exact (h n (hk.trans hkn)).trans ih
  have haux : ∀ B : ℕ, ∀ K ≥ N, m K ≤ B → ∃ N₁ ≥ K, ∀ n ≥ N₁, m n = m N₁ := by
    intro B
    induction B with
    | zero =>
      intro K hK hmK
      refine ⟨K, le_rfl, fun n hn => ?_⟩
      have := hle hK hn
      omega
    | succ B ih =>
      intro K hK hmK
      by_cases hconst : ∀ n ≥ K, m n = m K
      · exact ⟨K, le_rfl, hconst⟩
      · push Not at hconst
        obtain ⟨n, hn, hne⟩ := hconst
        have hlt : m n < m K := lt_of_le_of_ne (hle hK hn) hne
        obtain ⟨N₁, hN₁, hfin⟩ := ih n (hK.trans hn) (by omega)
        exact ⟨N₁, hn.trans hN₁, hfin⟩
  exact haux (m N) N le_rfl le_rfl

private lemma rat_tail_pos {a : ℕ → ℕ} (ha₀ : StrictMono a)
    (ha₂ : Summable (fun n ↦ (1 : ℚ) / (a n : ℚ))) (n : ℕ) (hn : 1 ≤ n) :
    0 < ∑' k, (1 : ℚ) / (a (n + k) : ℚ) := by
  have hshift : Summable (fun k ↦ (1 : ℚ) / (a (n + k) : ℚ)) := by
    have := (summable_nat_add_iff n).mpr ha₂
    simpa [Nat.add_comm] using this
  have hpos_term : ∀ k : ℕ, 0 < (1 : ℚ) / (a (n + k) : ℚ) := by
    intro k
    have hak : 1 ≤ a (n + k) := le_trans hn ((Nat.le_add_right n k).trans (ha₀.id_le (n + k)))
    have hq : (0 : ℚ) < (a (n + k) : ℚ) := by exact_mod_cast (show 0 < a (n + k) by omega)
    exact div_pos one_pos hq
  have hle : (1 : ℚ) / (a (n + 0) : ℚ) ≤ ∑' k, (1 : ℚ) / (a (n + k) : ℚ) := by
    apply ge_of_tendsto hshift.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact Finset.single_le_sum (fun k _ => (hpos_term k).le) (Finset.mem_range.mpr hm)
  exact lt_of_lt_of_le (hpos_term 0) hle

private lemma rat_tail_eq_sub {a : ℕ → ℕ}
    (ha₂ : Summable (fun n ↦ (1 : ℚ) / (a n : ℚ))) (n : ℕ) :
    (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) =
      (∑' k, (1 : ℚ) / (a k : ℚ)) - ∑ k ∈ Finset.range n, (1 : ℚ) / (a k : ℚ) := by
  have hsum : HasSum (fun k ↦ (1 : ℚ) / (a (n + k) : ℚ))
      ((∑' k, (1 : ℚ) / (a k : ℚ)) - ∑ k ∈ Finset.range n, (1 : ℚ) / (a k : ℚ)) := by
    have := (hasSum_nat_add_iff' n).mpr ha₂.hasSum
    simpa [Nat.add_comm] using this
  exact hsum.tsum_eq

private lemma cleared_tail_is_pos_nat {a : ℕ → ℕ} (ha₀ : StrictMono a)
    (ha₂ : Summable (fun n ↦ (1 : ℚ) / (a n : ℚ))) (n : ℕ) (hn : 1 ≤ n) :
    let s : ℚ := ∑' k, (1 : ℚ) / (a k : ℚ)
    let q₀ : ℕ := s.den * (if a 0 = 0 then 1 else a 0)
    let P : ℕ := ∏ k ∈ Finset.Ico 1 n, a k
    ∃ m : ℕ, 0 < m ∧ (m : ℚ) = (q₀ * P : ℚ) * (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) := by
  intro s q₀ P
  have hP_pos : 0 < P := by
    apply Finset.prod_pos
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkle : k ≤ a k := ha₀.id_le k
    omega
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    split_ifs with h0
    · simpa using s.den_pos
    · exact Nat.mul_pos s.den_pos (Nat.pos_of_ne_zero h0)
  have hR_pos : 0 < ∑' k, (1 : ℚ) / (a (n + k) : ℚ) := rat_tail_pos ha₀ ha₂ n hn
  have hR_eq : (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) =
      s - ∑ k ∈ Finset.range n, (1 : ℚ) / (a k : ℚ) := rat_tail_eq_sub ha₂ n
  have hsplit : ∑ k ∈ Finset.range n, (1 : ℚ) / (a k : ℚ) =
      (1 : ℚ) / (a 0 : ℚ) + ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (a k : ℚ) := by
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 n) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Ico]
      omega
    have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 n = Finset.range n := by
      ext k
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  have hs_int : ∃ z : ℤ, (z : ℚ) = (q₀ * P : ℚ) * s := by
    refine ⟨s.num * (((if a 0 = 0 then 1 else a 0) * P : ℕ) : ℤ), ?_⟩
    have hden : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s.den_pos)
    have hnd : (s.num : ℚ) = s * (s.den : ℚ) := by
      have := Rat.num_div_den s
      field_simp [hden] at this ⊢
      linarith
    dsimp [q₀]
    push_cast
    rw [hnd]
    ring
  have h0_int : ∃ z : ℤ, (z : ℚ) = (q₀ * P : ℚ) * ((1 : ℚ) / (a 0 : ℚ)) := by
    by_cases h0 : a 0 = 0
    · refine ⟨0, ?_⟩
      simp [h0]
    · refine ⟨((s.den * P : ℕ) : ℤ), ?_⟩
      have ha0 : (a 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      dsimp [q₀]
      rw [if_neg h0]
      push_cast
      field_simp [ha0]
  have hsum_int : ∃ z : ℤ, (z : ℚ) = (q₀ * P : ℚ) * ∑ k ∈ Finset.Ico 1 n, (1 : ℚ) / (a k : ℚ) := by
    refine ⟨∑ k ∈ Finset.Ico 1 n, ((q₀ * (P / a k) : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Int.cast_natCast, Nat.cast_mul]
    have hdvd : a k ∣ P := Finset.dvd_prod_of_mem a hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkle : k ≤ a k := ha₀.id_le k
    have hak_pos : 0 < a k := by omega
    have hak_ne : (a k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hak_pos)
    have hmul : a k * (P / a k) = P := Nat.mul_div_cancel' hdvd
    have hmulq : (a k : ℚ) * ((P / a k : ℕ) : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    field_simp [hak_ne]
    rw [← hmulq]
    ring
  obtain ⟨zs, hzs⟩ := hs_int
  obtain ⟨z0, hz0⟩ := h0_int
  obtain ⟨zI, hzI⟩ := hsum_int
  have hval : ((zs - z0 - zI : ℤ) : ℚ) =
      (q₀ * P : ℚ) * (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) := by
    rw [hR_eq, hsplit, mul_sub, mul_add]
    push_cast
    rw [hzs, hz0, hzI]
    ring
  have hpos_prod : (0 : ℚ) < (q₀ * P : ℚ) * (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) := by
    have hqp : (0 : ℚ) < (q₀ * P : ℚ) := by exact_mod_cast Nat.mul_pos hq₀_pos hP_pos
    exact mul_pos hqp hR_pos
  have hz_pos : (0 : ℤ) < zs - z0 - zI := by
    have : ((0 : ℤ) : ℚ) < ((zs - z0 - zI : ℤ) : ℚ) := by simpa [hval] using hpos_prod
    exact_mod_cast this
  refine ⟨(zs - z0 - zI).toNat, ?_, ?_⟩
  · omega
  · rw [← hval]
    have htoNat : (((zs - z0 - zI).toNat : ℕ) : ℤ) = zs - z0 - zI :=
      Int.toNat_of_nonneg hz_pos.le
    exact_mod_cast htoNat

/-- Eventual Sylvester lower bound for rational reciprocal sums with `a n / a (n - 1) ^ 2 → 1`. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), StrictMono a →
    Filter.Tendsto (fun n ↦ (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) →
    Summable (fun n ↦ (1 : ℚ) / (a n : ℚ)) →
    ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n

/-- Telescoping tail bound for sequences eventually satisfying the Sylvester lower bound. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (N : ℕ), StrictMono a →
    Summable (fun n ↦ (1 : ℚ) / (a n : ℚ)) →
    (∀ k ≥ N, 2 ≤ a k ∧ a k ^ 2 - a k + 1 ≤ a (k + 1)) →
    ∀ n ≥ N, (∑' k, (1 : ℚ) / (a (n + k) : ℚ)) ≤ (1 : ℚ) / ((a n : ℚ) - 1)

theorem main : H1 → H2 → type_of% @Erdos243.erdos_243 := by
  intro h1 h2 a ha₀ ha₁ ha₂
  have hineq := h1 a ha₀ ha₁ ha₂
  rw [Filter.eventually_atTop] at hineq
  obtain ⟨N₀, hN₀⟩ := hineq
  let N : ℕ := max N₀ 2
  have hN : ∀ k ≥ N, 2 ≤ a k ∧ a k ^ 2 - a k + 1 ≤ a (k + 1) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans (le_max_right N₀ 2) hk
    have hkN0 : N₀ ≤ k + 1 := by omega
    refine ⟨le_trans hk2 (ha₀.id_le k), ?_⟩
    simpa using hN₀ (k + 1) hkN0
  have htail := h2 a N ha₀ ha₂ hN
  let s : ℚ := ∑' k, (1 : ℚ) / (a k : ℚ)
  let q₀ : ℕ := s.den * (if a 0 = 0 then 1 else a 0)
  let P : ℕ → ℕ := fun n => ∏ k ∈ Finset.Ico 1 n, a k
  let R : ℕ → ℚ := fun n => ∑' k, (1 : ℚ) / (a (n + k) : ℚ)
  have hq₀_pos : 0 < q₀ := by
    dsimp [q₀]
    split_ifs with h0
    · simpa using s.den_pos
    · exact Nat.mul_pos s.den_pos (Nat.pos_of_ne_zero h0)
  have hP_pos : ∀ n, 0 < P n := by
    intro n
    apply Finset.prod_pos
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkle : k ≤ a k := ha₀.id_le k
    omega
  have hR_step : ∀ n, R n = (1 : ℚ) / (a n : ℚ) + R (n + 1) := by
    intro n
    dsimp [R]
    rw [rat_tail_eq_sub ha₂ n, rat_tail_eq_sub ha₂ (n + 1), Finset.sum_range_succ]
    ring
  have hex : ∀ n : ℕ, ∃ m : ℕ, (1 ≤ n → 0 < m ∧ (m : ℚ) = (q₀ * P n : ℚ) * R n) := by
    intro n
    by_cases hn : 1 ≤ n
    · obtain ⟨m, hmpos, hmeq⟩ := cleared_tail_is_pos_nat ha₀ ha₂ n hn
      exact ⟨m, fun _ => ⟨hmpos, hmeq⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose m hm using hex
  have hdiff : ∀ n ≥ N,
      (m (n + 1) : ℚ) - (m n : ℚ) = (q₀ * P n : ℚ) * (((a n : ℚ) - 1) * R n - 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn2 : 1 ≤ n + 1 := by omega
    rw [(hm (n + 1) hn2).2, (hm n hn1).2]
    have hP_succ : P (n + 1) = P n * a n := by
      dsimp [P]
      rw [Finset.prod_Ico_succ_top hn1]
    have han_ne : (a n : ℚ) ≠ 0 := by
      have := (hN n hn).1
      exact Nat.cast_ne_zero.mpr (by omega)
    have hR1 : R (n + 1) = R n - (1 : ℚ) / (a n : ℚ) := by
      linarith [hR_step n]
    rw [hP_succ, hR1]
    push_cast
    field_simp [han_ne]
    ring
  have hantitone : ∀ n ≥ N, m (n + 1) ≤ m n := by
    intro n hn
    have hRn : R n ≤ (1 : ℚ) / ((a n : ℚ) - 1) := htail n hn
    have han2 : 2 ≤ a n := (hN n hn).1
    have hsub_pos : (0 : ℚ) < (a n : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast han2
      linarith
    have hprod_le : ((a n : ℚ) - 1) * R n ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hRn hsub_pos.le
      rwa [mul_div_cancel₀ _ hsub_pos.ne'] at this
    have hqp_nonneg : (0 : ℚ) ≤ (q₀ * P n : ℚ) := by positivity
    have hle_q : (m (n + 1) : ℚ) - (m n : ℚ) ≤ 0 := by
      rw [hdiff n hn]
      exact mul_nonpos_of_nonneg_of_nonpos hqp_nonneg (by linarith)
    have hmn_q : (m (n + 1) : ℚ) ≤ (m n : ℚ) := by linarith
    exact_mod_cast hmn_q
  obtain ⟨N₁, hN₁, hconst⟩ := eventually_const_of_antitone_nat m N hantitone
  have hReq : ∀ n ≥ N₁, R n = (1 : ℚ) / ((a n : ℚ) - 1) := by
    intro n hn
    have hnN : N ≤ n := hN₁.trans hn
    have heq_m : m (n + 1) = m n := by
      rw [hconst (n + 1) (by omega), hconst n hn]
    have hzero : (q₀ * P n : ℚ) * (((a n : ℚ) - 1) * R n - 1) = 0 := by
      rw [← hdiff n hnN, heq_m, sub_self]
    have hqp_ne : (q₀ * P n : ℚ) ≠ 0 := by
      have : 0 < q₀ * P n := Nat.mul_pos hq₀_pos (hP_pos n)
      exact_mod_cast Nat.ne_of_gt this
    have h1eq : ((a n : ℚ) - 1) * R n = 1 := by
      have := (mul_eq_zero.mp hzero).resolve_left hqp_ne
      linarith
    have han2 : 2 ≤ a n := (hN n hnN).1
    have hsub_ne : (a n : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast han2
      linarith
    rw [eq_div_iff hsub_ne, mul_comm]
    exact h1eq
  rw [Filter.eventually_atTop]
  refine ⟨N₁ + 1, fun k hk => ?_⟩
  let n := k - 1
  have hn : N₁ ≤ n := by omega
  have hk_eq : k = n + 1 := by omega
  have hstep := hR_step n
  rw [hReq n hn, hReq (n + 1) (by omega)] at hstep
  have han2 : 2 ≤ a n := (hN n (hN₁.trans hn)).1
  have han1_2 : 2 ≤ a (n + 1) := (hN (n + 1) (by omega)).1
  have han_ne : (a n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub_ne : (a n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (a n : ℚ) := by exact_mod_cast han2
    linarith
  have hsub1_ne : (a (n + 1) : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (a (n + 1) : ℚ) := by exact_mod_cast han1_2
    linarith
  have hq_rec : (a (n + 1) : ℚ) = (a n : ℚ) ^ 2 - (a n : ℚ) + 1 := by
    field_simp [han_ne, hsub_ne, hsub1_ne] at hstep
    linarith
  have hle_sq : a n ≤ a n ^ 2 := by nlinarith
  have hnat_rec : a (n + 1) = a n ^ 2 - a n + 1 := by
    have hcast : ((a (n + 1) : ℕ) : ℚ) = ((a n ^ 2 - a n + 1 : ℕ) : ℚ) := by
      rw [hq_rec, Nat.cast_add, Nat.cast_sub hle_sq, Nat.cast_pow, Nat.cast_one]
    exact Nat.cast_injective hcast
  rw [hk_eq]
  simpa [n] using hnat_rec

end OMA.R_Erdos243_erdos_243_R3
