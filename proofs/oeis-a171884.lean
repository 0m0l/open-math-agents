import OMAStatements.S_oeis_a171884

/-!
The block formulas are due to Jianing Song (OEIS A171884, 2022), following
Paul Raff's observed gaps. The first formal disproof, PR #66580, also
established the greedy characterization. Here we count the values directly
on the alternating empty and full intervals between consecutive scales.
This gives the exact count at every cutoff and all subsequential limits
of its ratio to the cutoff. See https://oeis.org/A171884 and
https://github.com/lefttosolve2/open-math-agents/pull/66580.
-/

namespace A171884Intervals
open OMA.S_oeis_a171884 Finset Filter

private theorem pow_pos_nat (k : ℕ) : 0 < (3 : ℕ) ^ k := by positivity

private theorem log_block {k n : ℕ} (hl : 2 * 3 ^ k < n) (hu : n ≤ 6 * 3 ^ k) :
    Nat.log 3 ((n - 1) / 2) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

private theorem a_low {k r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 2 * 3 ^ k) :
    a (2 * 3 ^ k + 2 * r - 1) = 5 * 3 ^ k - 1 - r := by
  have ht := pow_pos_nat k
  unfold a
  rw [if_neg (by omega), log_block (k := k) (by omega) (by omega)]
  dsimp only
  have hj : (2 * 3 ^ k + 2 * r - 1 - 2 * 3 ^ k) = 2 * r - 1 := by omega
  rw [hj, if_pos (by omega), show (2 * r - 1 + 1) / 2 = r by omega]

private theorem a_high {k r : ℕ} (hr : 1 ≤ r) (hu : r ≤ 2 * 3 ^ k) :
    a (2 * 3 ^ k + 2 * r) = 7 * 3 ^ k - 2 + r := by
  have ht := pow_pos_nat k
  unfold a
  rw [if_neg (by omega), log_block (k := k) (by omega) (by omega)]
  dsimp only
  have hj : (2 * 3 ^ k + 2 * r - 2 * 3 ^ k) = 2 * r := by omega
  rw [hj, if_neg (by omega), show (2 * r) / 2 = r by omega]

private theorem index_cases (n : ℕ) (hn : 3 ≤ n) :
    ∃ k r : ℕ, 1 ≤ r ∧ r ≤ 2 * 3 ^ k ∧
      (n = 2 * 3 ^ k + 2 * r - 1 ∨ n = 2 * 3 ^ k + 2 * r) := by
  let q := (n - 1) / 2
  let k := Nat.log 3 q
  have hq : q ≠ 0 := by dsimp [q]; omega
  have hlo : 3 ^ k ≤ q := Nat.pow_log_le_self 3 hq
  have hhi : q < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) q
  rw [pow_succ] at hhi
  have hqdef : q = (n - 1) / 2 := rfl
  refine ⟨k, (n - 2 * 3 ^ k + 1) / 2, ?_, ?_, ?_⟩ <;> omega

theorem growth (n : ℕ) (hn : 1 ≤ n) : 2 * a n ≤ 7 * n := by
  by_cases h : 3 ≤ n
  · obtain ⟨k, r, hr, hu, hl | hh⟩ := index_cases n h
    · rw [hl, a_low hr hu]; omega
    · rw [hh, a_high hr hu]; omega
  · interval_cases n <;> decide

private theorem separated {j k : ℕ} (h : j < k) : 3 ^ j * 3 ≤ (3 : ℕ) ^ k := by
  simpa [pow_succ] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) h

private theorem gap {k m : ℕ} (lo : 5 * 3^k - 2 < m) (hi : m ≤ 7 * 3^k - 2) :
    m ∉ values := by
  rintro ⟨n, hn, rfl⟩
  have hk := pow_pos_nat k
  by_cases small : n ≤ 2
  · have ha : a n = n-1 := if_pos small
    omega
  obtain ⟨j, r, hr, hu, hl | hh⟩ := index_cases n (by omega)
  · rw [hl, a_low hr hu] at lo hi
    rcases lt_trichotomy j k with h | rfl | h
    · have := separated h; omega
    · omega
    · have := separated h; omega
  · rw [hh, a_high hr hu] at lo hi
    rcases lt_trichotomy j k with h | rfl | h
    · have := separated h; omega
    · omega
    · have := separated h; omega

private theorem full {k m : ℕ} (lo : 7 * 3^k - 2 < m) (hi : m ≤ 15 * 3^k - 2) :
    m ∈ values := by
  have hk := pow_pos_nat k
  by_cases mid : m ≤ 9 * 3^k - 2
  · let r := m - (7 * 3^k - 2)
    have hr : 1 ≤ r := by dsimp [r]; omega
    refine ⟨_, by omega, (a_high (k := k) hr (by dsimp [r]; omega)).trans ?_⟩
    dsimp [r]; omega
  · let r := 15 * 3^k - 1 - m
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hu : r ≤ 2 * 3^(k+1) := by dsimp [r]; rw [pow_succ]; omega
    refine ⟨_, ?_, (a_low hr hu).trans ?_⟩
    · rw [pow_succ]; omega
    · dsimp [r]; rw [pow_succ]; omega

open Classical in
noncomputable def count (n : ℕ) := ((Icc 1 n).filter (· ∈ values)).card

open Classical in
private theorem split_count {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    count v = count u + ((Ioc u v).filter (· ∈ values)).card := by
  classical
  have eq : Icc 1 v = Icc 1 u ∪ Ioc u v := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  unfold count
  rw [eq, filter_union, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy =>
    (mem_Ioc.mp (mem_filter.mp hy).1).1.not_ge (mem_Icc.mp (mem_filter.mp hx).1).2

private theorem plateau {k n : ℕ} (lo : 5*3^k-2 ≤ n) (hi : n ≤ 7*3^k-2) :
    count n = count (5*3^k-2) := by
  classical
  have hk := pow_pos_nat k
  rw [split_count (by omega : 1 ≤ 5*3^k-2) lo]
  have z : ((Ioc (5*3^k-2) n).filter (· ∈ values)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨hm, hv⟩ := mem_filter.mp hm
    exact gap (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans hi) hv
  simp [z]

private theorem rising {k n : ℕ} (lo : 7*3^k-2 ≤ n) (hi : n ≤ 15*3^k-2) :
    count n = count (7*3^k-2) + (n - (7*3^k-2)) := by
  classical
  have hk := pow_pos_nat k
  rw [split_count (by omega : 1 ≤ 7*3^k-2) lo,
    filter_true_of_mem (fun m hm => full (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans hi)),
    Nat.card_Ioc]

theorem count_left (k : ℕ) : count (5*3^k-2) = 4*3^k-1 := by
  induction k with
  | zero =>
    classical
    have h : ∀ m ∈ Icc 1 3, m ∈ values := by
      intro m hm
      obtain ⟨_, _⟩ := mem_Icc.mp hm
      interval_cases m
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨5, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
    change count 3 = 3
    rw [count, filter_true_of_mem h]; decide
  | succ k ih =>
    have hk := pow_pos_nat k
    have h := rising (k := k) (n := 15*3^k-2) (by omega) le_rfl
    rw [plateau (k := k) (by omega) le_rfl, ih] at h
    rw [pow_succ, show 5*(3^k*3) = 15*3^k by omega, h]; omega

/-- On each scale the count is constant up to the end of the gap, then rises by one per integer. -/
theorem block_count {k n : ℕ} (lo : 5*3^k-2 ≤ n) (hi : n ≤ 15*3^k-2) :
    count n = 4*3^k-1 + (n - (7*3^k-2)) := by
  have hk := pow_pos_nat k
  by_cases h : n ≤ 7*3^k-2
  · rw [plateau lo h, count_left]; omega
  · rw [rising (by omega : 7*3^k-2 ≤ n) hi, plateau (k := k) (by omega) le_rfl, count_left]

private theorem bounds {n : ℕ} (hn : 3 ≤ n) :
    4*n ≤ 7*count n ∧ 5*count n ≤ 4*n+3 := by
  let k := Nat.log 3 ((n+2)/5)
  have h₁ : 3^k ≤ (n+2)/5 := Nat.pow_log_le_self 3 (by omega)
  have h₂ : (n+2)/5 < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have ht := pow_pos_nat k
  rw [block_count (k := k) (by omega) (by omega)]
  omega

/-- At the cutoffs given by the integer part of c times 3^k minus two, density tends to 4/c. -/
private theorem plateau_ray {c : ℝ} (hl : 5 ≤ c) (hh : c ≤ 7) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (coverage ∘ s) atTop (nhds (4/c)) := by
  let b (k : ℕ) := ⌊c * (3:ℝ)^k⌋₊
  let s (k : ℕ) := b k - 2
  have interval (k : ℕ) : 5*3^k ≤ b k ∧ b k ≤ 7*3^k := by
    have h₁ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (3:ℝ)^k))
    have h₂ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (3:ℝ)^k))
    have h (a : ℕ) : ⌊(a:ℝ)*3^k⌋₊ = a*3^k := by exact_mod_cast Nat.floor_natCast (R := ℝ) (a*3^k)
    exact ⟨(h 5) ▸ h₁, (h 7) ▸ h₂⟩
  refine ⟨s, strictMono_nat_of_lt_succ (fun k => ?_), ?_⟩
  · have h₁ := (interval k).2
    have h₂ := (interval (k+1)).1
    rw [pow_succ] at h₂
    have := pow_pos_nat k
    dsimp [s]; omega
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)
  have inv : Tendsto (fun k : ℕ => ((3:ℝ)^k)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp grow
  have num : Tendsto (fun k : ℕ => 4-((3:ℝ)^k)⁻¹) atTop (nhds 4) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).sub inv
  have den : Tendsto (fun k : ℕ => (b k:ℝ)/(3:ℝ)^k - 2*((3:ℝ)^k)⁻¹) atTop (nhds c) := by
    simpa [b, Function.comp_def] using
      ((tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ c)).comp grow).sub
        ((tendsto_const_nhds (x := (2:ℝ))).mul inv)
  refine (num.div den (by linarith)).congr fun k => ?_
  have hk := pow_pos_nat k
  obtain ⟨lo, hi⟩ := interval k
  change (4-((3:ℝ)^k)⁻¹) / ((b k:ℝ)/3^k - 2*((3:ℝ)^k)⁻¹) =
    (count (b k-2):ℝ)/((b k-2:ℕ):ℝ)
  rw [plateau (k := k) (by omega) (by omega), count_left,
    Nat.cast_sub (by omega : 1 ≤ 4*3^k), Nat.cast_sub (by omega : 2 ≤ b k)]
  push_cast
  have p : (3:ℝ)^k ≠ 0 := by positivity
  have hn : (2:ℝ) < b k := by exact_mod_cast (show 2 < b k by omega)
  have hn0 : (b k:ℝ)-2 ≠ 0 := by linarith
  rw [show (b k:ℝ)/3^k - 2*((3:ℝ)^k)⁻¹ = ((b k:ℝ)-2)/3^k by ring]
  field_simp [p, hn0]

/-- The closed interval of all limits along strictly increasing cutoffs. -/
theorem subsequence_iff (d : ℝ) :
    (∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (coverage ∘ s) atTop (nhds d)) ↔
      4/7 ≤ d ∧ d ≤ 4/5 := by
  constructor
  · rintro ⟨s, hs, conv⟩
    have hlarge := hs.tendsto_atTop.eventually_ge_atTop 3
    have small := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).comp hs.tendsto_atTop
    have upper : Tendsto (fun k => (4+(3:ℝ)/(s k))/5) atTop (nhds (4/5:ℝ)) := by
      simpa [Function.comp_def] using ((tendsto_const_nhds (x := (4:ℝ))).add small).div_const 5
    constructor
    · apply ge_of_tendsto conv
      filter_upwards [hlarge] with k hk
      change 4/7 ≤ (count (s k):ℝ)/(s k)
      rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
      have h : 4*(s k:ℝ) ≤ 7*count (s k) := by exact_mod_cast (bounds hk).1
      linarith
    · apply le_of_tendsto_of_tendsto conv upper
      filter_upwards [hlarge] with k hk
      change (count (s k):ℝ)/(s k) ≤ (4+3/(s k))/5
      have h : 5*(count (s k):ℝ) ≤ 4*(s k)+3 := by exact_mod_cast (bounds hk).2
      have hp : (0:ℝ) < s k := Nat.cast_pos.mpr (by omega)
      field_simp
      linarith
  · rintro ⟨lo, hi⟩
    have hd : 0 < d := by linarith
    have h := plateau_ray (c := 4/d) ((le_div_iff₀ hd).mpr (by linarith))
      ((div_le_iff₀ hd).mpr (by linarith))
    simpa [div_div_eq_mul_div, hd.ne'] using h

private theorem no_density (d : ℝ) : ¬ Tendsto coverage atTop (nhds d) := by
  intro h
  obtain ⟨s, hs, low⟩ := (subsequence_iff (4/7)).2 (by norm_num)
  obtain ⟨t, ht, high⟩ := (subsequence_iff (4/5)).2 (by norm_num)
  have := tendsto_nhds_unique (h.comp hs.tendsto_atTop) low
  have := tendsto_nhds_unique (h.comp ht.tendsto_atTop) high
  linarith

end A171884Intervals

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a171884.main) := by
  intro h
  exact A171884Intervals.no_density _ h.2
