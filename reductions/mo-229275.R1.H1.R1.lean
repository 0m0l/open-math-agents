import OMAReductions.R_mo_229275_R1

/-!
# One-sided moments from the distribution and upper tails of prime spacings

Reduction of mo-229275.R1.H1. The first input uses a bounded event for each
fixed spacing index. The second asks for polynomial upper bounds uniform in
that index, only at integer window scales. Neither input uses factorial moments.

The difference of two spacing distributions counts each individual occupancy.
The upper tail permits passage from these bounded events to unbounded tests
by a summable majorant. The exponential series evaluates the resulting limit.

Credit to @jarrettbranch for the statement and @UlteriorAI for the parent
reduction. The integer-window approach noted by @pRizz provides related context.
-/

namespace OMA.R_mo_229275_R1_H1_R1

open Filter Finset Real
open scoped Topology

/-- For each fixed m, the m-step prime spacing has the gamma distribution
after scaling by the logarithm of the starting prime. Index zero is included. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ (w : ℝ), 0 ≤ w → ∀ m : ℕ,
    Tendsto (fun n : ℕ =>
      (((Icc 1 n).filter (fun k => p (k + m) ≤ p k + ⌊w * log (p k)⌋₊)).card : ℝ) / n)
      atTop (𝓝 (1 - exp (-w) * ∑ i ∈ range m, w ^ i / i.factorial))

/-- A uniform crowding bound. At each integer scale B the fraction of
m-step spacings inside the window decays faster than any fixed inverse power. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ B r : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ n m : ℕ,
    (((Icc 1 n).filter (fun k => p (k + m) ≤ p k + ⌊(B : ℝ) * log (p k)⌋₊)).card : ℝ) / n
      ≤ A / ((m : ℝ) + 1) ^ r

theorem spacing_iff (k h m : ℕ) :
    let p := Nat.nth Nat.Prime
    p (k + m) ≤ p k + h ↔ m ≤
      ((Icc (p k) (p k + h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)).card := by
  let p := Nat.nth Nat.Prime
  let S := (range (p k + 1)).filter Nat.Prime
  let T := (Icc (p k) (p k + h)).filter (fun q => Nat.Prime q ∧ q ≠ p k)
  have hu : (range (p k + h + 1)).filter Nat.Prime = S ∪ T := by
    ext q
    simp only [S, T, Finset.mem_union, mem_filter, mem_range, mem_Icc]
    by_cases hq : Nat.Prime q <;> simp [hq]
    omega
  have hd : Disjoint S T := by
    simp only [disjoint_left, S, T, mem_filter, mem_range, mem_Icc]
    intros
    omega
  have hc : S.card = k + 1 := by
    change ((range (Nat.nth Nat.Prime k + 1)).filter Nat.Prime).card = _
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ, if_pos (Nat.prime_nth_prime k),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have eq : Nat.count Nat.Prime (p k + h + 1) = k + 1 + T.card := by
    rw [Nat.count_eq_card_filter_range, hu, card_union_of_disjoint hd, hc]
  change Nat.nth Nat.Prime (k + m) ≤ p k + h ↔ m ≤ T.card
  rw [← Nat.lt_succ_iff, ← Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, eq]
  omega

theorem mass_limit (h : H1) (w : ℝ) (hw : 0 ≤ w) (C : ℕ → ℕ)
    (hc : ∀ k m, Nat.nth Nat.Prime (k + m) ≤ Nat.nth Nat.Prime k +
      ⌊w * log (Nat.nth Nat.Prime k)⌋₊ ↔ m ≤ C k) (m : ℕ) :
    Tendsto (fun n : ℕ => (((Icc 1 n).filter (fun k => C k = m)).card : ℝ) / n)
      atTop (𝓝 (exp (-w) * (w ^ m / m.factorial))) := by
  let T (n i : ℕ) := (Icc 1 n).filter (fun k => i ≤ C k)
  have hl (i : ℕ) : Tendsto (fun n : ℕ => ((T n i).card : ℝ) / n)
      atTop (𝓝 (1 - exp (-w) * ∑ j ∈ range i, w ^ j / j.factorial)) := by
    simpa only [T, hc] using h w hw i
  have hl' := (hl m).sub (hl (m + 1))
  rw [sum_range_succ, show 1 - exp (-w) * (∑ i ∈ range m, w ^ i / i.factorial) -
      (1 - exp (-w) * ((∑ i ∈ range m, w ^ i / i.factorial) + w ^ m / m.factorial)) =
        exp (-w) * (w ^ m / m.factorial) by ring] at hl'
  refine hl'.congr' (Eventually.of_forall fun n => ?_)
  have sub : T n (m+1) ⊆ T n m := by
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1, Nat.le_of_succ_le (mem_filter.mp hk).2⟩
  have sd : (Icc 1 n).filter (fun k => C k = m) = T n m \ T n (m + 1) := by
    ext k
    simp only [T, Finset.mem_sdiff, mem_filter, mem_Icc]
    omega
  simp only [sd, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub),
    sub_div]

theorem poisson_moment (w : ℝ) (j : ℕ) :
    (∑' m : ℕ, (exp (-w) * (w ^ m / m.factorial)) * (m.choose j : ℝ)) =
      w ^ j / j.factorial := by
  let f (m : ℕ) := (exp (-w) * (w ^ m / m.factorial)) * (m.choose j : ℝ)
  have hz : ∑ i ∈ range j, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f, Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  have he : HasSum (fun i : ℕ => w ^ i / (i.factorial : ℝ)) (exp w) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have hp : HasSum (fun i => f (i + j)) (w ^ j / j.factorial) := by
    have hh := he.mul_left (exp (-w) * (w ^ j / j.factorial))
    have ev : exp (-w) * (w ^ j / j.factorial) * exp w = w ^ j / j.factorial := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [ev] at hh
    refine hh.congr_fun (fun i => ?_)
    dsimp [f]
    rw [Nat.cast_choose ℝ (Nat.le_add_left j i), Nat.add_sub_cancel, pow_add]
    have hfac : ((i+j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hs := (hasSum_nat_add_iff (f := f) j).mp hp
  rw [hz, add_zero] at hs
  exact hs.tsum_eq

theorem regroup (C : ℕ → ℕ) (j n : ℕ) :
    (∑' m : ℕ, ((((Icc 1 n).filter (fun k => C k = m)).card : ℝ) / n) * (m.choose j : ℝ))
      = (∑ k ∈ Icc 1 n, ((C k).choose j : ℝ)) / n := by
  let S := Icc 1 n
  have hmap : ∀ k ∈ S, C k ∈ S.image C := fun k hk => mem_image_of_mem C hk
  rw [tsum_eq_sum (s := S.image C)]
  · rw [← sum_fiberwise_of_maps_to hmap (fun k => ((C k).choose j : ℝ)), Finset.sum_div]
    refine sum_congr rfl (fun m _ => ?_)
    have he : (∑ k ∈ S with C k = m, ((C k).choose j : ℝ)) =
        ∑ _k ∈ S with C _k = m, (m.choose j : ℝ) := by
      refine sum_congr rfl (fun k hk => ?_)
      rw [(mem_filter.mp hk).2]
    rw [he, sum_const, nsmul_eq_mul]
    dsimp [S]
    ring
  · intro m hm
    have h0 : S.filter (fun k => C k = m) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      exact hm (mem_image.mpr ⟨k, mem_filter.mp hk⟩)
    simp only [show (Icc 1 n).filter (fun k => C k = m) = ∅ from h0,
      card_empty, Nat.cast_zero, zero_div, zero_mul]

theorem dominated (C : ℕ → ℕ) (j : ℕ) (A : ℝ)
    (bound : ∀ n m : ℕ,
      (((Icc 1 n).filter (fun k => m ≤ C k)).card : ℝ) / n ≤ A / ((m : ℝ) + 1) ^ (j+2))
    (n m : ℕ) :
    ‖((((Icc 1 n).filter (fun k => C k = m)).card : ℝ) / n) * (m.choose j : ℝ)‖ ≤
      A * (1 / ((m : ℝ) + 1)^2) := by
  rw [Real.norm_of_nonneg (by positivity)]
  have hs : (Icc 1 n).filter (fun k => C k = m) ⊆ (Icc 1 n).filter (fun k => m ≤ C k) := by
    intro k hk
    obtain ⟨hk, he⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk, he.ge⟩
  have hb : (m.choose j : ℝ) ≤ ((m : ℝ) + 1) ^ j := by
    have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow m j
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  calc
    _ ≤ (A / ((m : ℝ) + 1) ^ (j+2)) * ((m : ℝ) + 1) ^ j := by
      apply mul_le_mul _ hb (by positivity)
      · exact le_trans (by positivity) (bound n m)
      exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
        (by positivity)) (bound n m)
    _ = _ := by
      rw [pow_add]
      field_simp

theorem main : H1 → H2 → OMA.R_mo_229275_R1.H1 := by
  intro law tail
  let p := Nat.nth Nat.Prime
  intro w hw j
  let C (k : ℕ) := ((Icc (p k) (p k + ⌊w * log (p k)⌋₊)).filter
    (fun q => Nat.Prime q ∧ q ≠ p k)).card
  have hc (k m : ℕ) : p (k + m) ≤ p k + ⌊w * log (p k)⌋₊ ↔ m ≤ C k :=
    spacing_iff k _ m
  obtain ⟨B, hB⟩ := exists_nat_gt w
  obtain ⟨A, _, hA⟩ := tail B (j + 2)
  have bound (n m : ℕ) :
      (((Icc 1 n).filter (fun k => m ≤ C k)).card : ℝ) / n ≤ A / ((m : ℝ) + 1) ^ (j+2) := by
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
      (by positivity)) (hA n m)
    intro k hk
    obtain ⟨hk, hk'⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hk, (hc k m).mpr hk' |>.trans (Nat.add_le_add_left ?_ _)⟩
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_right hB.le
    exact log_nonneg (by exact_mod_cast (Nat.prime_nth_prime k).one_le)
  have sm : Summable fun m : ℕ => A * (1 / ((m : ℝ) + 1)^2) := by
    have s := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
    simpa using s.mul_left A
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n m : ℕ => ((((Icc 1 n).filter (fun k => C k = m)).card : ℝ) / n) *
      (m.choose j : ℝ))
    (g := fun m => (exp (-w) * (w ^ m / m.factorial)) * (m.choose j : ℝ))
    sm (fun m => (mass_limit law w hw C hc m).mul_const _) (Eventually.of_forall (dominated C j A bound))
  simp only [regroup, poisson_moment] at ht
  simpa only [zero_mul, Nat.floor_zero, Nat.sub_zero] using ht

end OMA.R_mo_229275_R1_H1_R1
