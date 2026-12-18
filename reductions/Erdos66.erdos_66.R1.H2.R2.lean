import OMAReductions.R_Erdos66_erdos_66_R1

/-!
# Rounding by transversals of cumulative mass intervals

Label i by the integer part of the mass strictly before i. A transversal of the
completed cells, with at most one more point in the last cell, has discrepancy
at most one on every prefix. For two different cells the probability of selecting
a prescribed pair under independent uniform choices is the reciprocal product
of their sizes. Within a cell no two distinct points can be selected.

H1 compares the resulting off-diagonal mean with the fractional convolution.
H2 asks for one simultaneous realization up to sublogarithmic error. It only
counts ordinary ordered pairs of distinct integers. The proof below handles
the diagonal, the prefix estimates and the two mixed convolution terms.
-/

namespace OMA.R_Erdos66_erdos_66_R1_H2_R2

open AdditiveCombinatorics Finset Filter
open OMA.R_Erdos66_erdos_66_R1
open scoped Topology

private theorem prefix_bound (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (N : ℕ) (S : Finset ℕ) :
    let b : ℕ → ℕ := fun i ↦ ⌊∑ j ∈ range i, p j⌋₊
    Set.InjOn b (S : Set ℕ) → (∀ j < b (N + 1), ∃ i ∈ S, b i = j) →
    ∀ n ≤ N, |∑ i ∈ range (n + 1), ((if i ∈ S then (1 : ℝ) else 0) - p i)| ≤ 1 := by
  intro b hinj hcomplete n hn
  have hb : Monotone b := fun i j hij ↦ Nat.floor_mono
    (sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun x _ _ ↦ hp x))
  let A := (range (n + 1)).filter (· ∈ S)
  have he : (A.image b).card = A.card :=
    card_image_of_injOn (hinj.mono (fun _ hi ↦ (mem_filter.mp hi).2))
  have hl : range (b (n + 1)) ⊆ A.image b := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨i, hi, hij⟩ := hcomplete j (hj'.trans_le (hb (Nat.succ_le_succ hn)))
    refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr ?_, hi⟩, hij⟩
    exact lt_of_not_ge fun h ↦ (not_lt_of_ge (hb h)) (hij.symm ▸ hj')
  have hu : A.image b ⊆ range (b (n + 1) + 1) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (hb (mem_range.mp (mem_filter.mp hi).1).le))
  have lower := card_le_card hl
  have upper := card_le_card hu
  rw [card_range, he] at lower
  rw [card_range, he] at upper
  have l : (b (n + 1) : ℝ) ≤ A.card := by exact_mod_cast lower
  have u : (A.card : ℝ) ≤ b (n + 1) + (1 : ℝ) := by exact_mod_cast upper
  have fl : (b (n + 1) : ℝ) ≤ ∑ i ∈ range (n + 1), p i :=
    Nat.floor_le (sum_nonneg fun i _ ↦ hp i)
  have fu : (∑ i ∈ range (n + 1), p i) < (b (n + 1) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [sum_sub_distrib, sum_boole]
  change |(A.card : ℝ) - _| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem diagonal_bound (S : Finset ℕ) (n : ℕ) :
    let x : ℕ → ℝ := fun i ↦ if i ∈ S then 1 else 0
    let T := (antidiagonal n).filter (fun u ↦ u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 ≠ u.2)
    |sumConv x x n - T.card| ≤ 1 := by
  intro x T
  let U := (antidiagonal n).filter (fun u ↦ u.1 ∈ S ∧ u.2 ∈ S)
  have hx : sumConv x x n = (U.card : ℝ) := by
    unfold sumConv U
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro u _
    by_cases hi : u.1 ∈ S <;> by_cases hj : u.2 ∈ S <;> simp [x, hi, hj]
  have ht : U.filter (fun u ↦ u.1 ≠ u.2) = T := by
    ext u
    simp [U, T, and_assoc]
  have hd : (U.filter (fun u ↦ ¬ u.1 ≠ u.2)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨ha', he⟩ := mem_filter.mp ha
    obtain ⟨hc', hf⟩ := mem_filter.mp hc
    have ea := mem_antidiagonal.mp (mem_filter.mp ha').1
    have ec := mem_antidiagonal.mp (mem_filter.mp hc').1
    apply Prod.ext <;> omega
  have he := card_filter_add_card_filter_not (s := U) (fun u ↦ u.1 ≠ u.2)
  rw [ht] at he
  rw [hx, abs_le]
  constructor
  · have h : (T.card : ℝ) ≤ U.card := by exact_mod_cast (show T.card ≤ U.card by omega)
    linarith
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show U.card ≤ 1 + T.card by omega)

/-- Calibration of the mean for independent uniform choices in the mass cells. -/
def H1 : Prop :=
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  let b : ℕ → ℕ := fun i ↦ ⌊∑ j ∈ range i, p j⌋₊
  let w : ℕ → ℝ := fun i ↦ (({j : ℕ | b j = b i}.ncard : ℝ))⁻¹
  let E : ℕ → ℝ := fun n ↦ ∑ u ∈ antidiagonal n, if b u.1 = b u.2 then 0 else w u.1 * w u.2
  Antitone p ∧ (∀ i, 0 ≤ p i) ∧
    Tendsto (fun n : ℕ ↦ (E n - sumConv p p n) / Real.log n) atTop (𝓝 0)

/-- Simultaneous discrepancy of the off-diagonal pair counts of a transversal. -/
def H2 : Prop :=
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  let b : ℕ → ℕ := fun i ↦ ⌊∑ j ∈ range i, p j⌋₊
  let w : ℕ → ℝ := fun i ↦ (({j : ℕ | b j = b i}.ncard : ℝ))⁻¹
  let E : ℕ → ℝ := fun n ↦ ∑ u ∈ antidiagonal n, if b u.1 = b u.2 then 0 else w u.1 * w u.2
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ N : ℕ, ∃ S : Finset ℕ, S ⊆ range (N + 1) ∧ Set.InjOn b (S : Set ℕ) ∧
      (∀ j < b (N + 1), ∃ i ∈ S, b i = j) ∧
      ∀ n ≤ N,
        let T := (antidiagonal n).filter (fun u ↦ u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 ≠ u.2)
        |((T.card : ℝ) - E n) / Real.log n| ≤ e n

theorem main : H1 → H2 → OMA.R_Erdos66_erdos_66_R1.H2 := by
  rintro ⟨hmono, hp, hmean⟩ ⟨e, he, hchoose⟩
  let p : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.sqrt ((1 + Real.log ((i : ℝ) + 1)) / ((i : ℝ) + 1))
  let b : ℕ → ℕ := fun i ↦ ⌊∑ j ∈ range i, p j⌋₊
  let w : ℕ → ℝ := fun i ↦ (({j : ℕ | b j = b i}.ncard : ℝ))⁻¹
  let E : ℕ → ℝ := fun n ↦ ∑ u ∈ antidiagonal n, if b u.1 = b u.2 then 0 else w u.1 * w u.2
  let drift := fun n : ℕ ↦ (E n - sumConv p p n) / Real.log n
  change Tendsto drift atTop (𝓝 0) at hmean
  let err := fun n : ℕ ↦ (1 + 4 * p 0) / Real.log n + e n + |drift n|
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, abs_zero, zero_add] using
      (((tendsto_const_nhds (x := 1 + 4 * p 0)).div_atTop hlog).add he).add hmean.abs
  refine ⟨1 / 2, by norm_num, 1, by norm_num, err, herr, fun N ↦ ?_⟩
  obtain ⟨S, hS, hinj, hcomplete, hpair⟩ := hchoose N
  let x : ℕ → ℝ := fun i ↦ if i ∈ S then 1 else 0
  let d := fun i ↦ x i - p i
  have hd : ∀ n ≤ N, |∑ i ∈ range (n + 1), d i| ≤ 1 :=
    prefix_bound p hp N S hinj hcomplete
  refine ⟨S, hS, fun n hn ↦ ⟨hd n hn, ?_⟩⟩
  let T := (antidiagonal n).filter (fun u ↦ u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 ≠ u.2)
  have ht : |((T.card : ℝ) - E n) / Real.log n| ≤ e n := hpair n hn
  have hdiag : |sumConv x x n - T.card| ≤ 1 := diagonal_bound S n
  have hm := mixed_bound p d hmono hp 1 zero_le_one n (fun k hk ↦ hd k (hk.trans hn))
  have hsmall : |sumConv x x n - T.card - 2 * sumConv d p n| ≤ 1 + 4 * p 0 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hdiag, hm]
  have hl : 0 ≤ Real.log (n : ℝ) := by
    cases n with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have heq : sumConv d d n / Real.log n =
      (sumConv x x n - T.card - 2 * sumConv d p n) / Real.log n +
      ((T.card : ℝ) - E n) / Real.log n + drift n := by
    rw [conv_expand x p]
    dsimp only [d, drift]
    ring
  change |sumConv d d n / Real.log n| ≤ err n
  rw [heq]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ le_rfl
  apply (abs_add_le _ _).trans
  apply add_le_add _ ht
  rw [abs_div, abs_of_nonneg hl]
  exact div_le_div_of_nonneg_right hsmall hl

end OMA.R_Erdos66_erdos_66_R1_H2_R2
