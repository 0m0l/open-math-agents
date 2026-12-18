import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2_H2_R1

/-!
# Detecting low counts by products over disjoint blocks

Split a window of length b^(k+1) into N = b^k blocks of length b.
Assign a factor of 8 to blocks with fewer than four prime powers and
a factor of 1/2 to the rest. If the window has fewer than 2N prime
powers, the product is at least 2^N. For all other windows the
reciprocal moment has enough slack to pay for half of the bound.

The first input is a one-block density estimate. The second is a
one-sided correlation bound between the next factor and a function
of the preceding blocks, summed over all positions. The function
vanishes when the prefix product reaches the cutoff, so all tests
are bounded by a polynomial in b. Telescoping the capped products
charges each deficient window at least four times the target scale.
Both estimates are hypotheses.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R2_H2_R1_H1_R2

open Filter Finset

private lemma product_lower (x b n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ y, f y =
      if ((Ioc y (y + b)).filter IsPrimePow).card < 4 then 8 else 1 / 2) :
    (8 : ℝ) ^ n ≤ (∏ j ∈ range n, f (x + j * b)) *
      2 ^ ((Ioc x (x + n * b)).filter IsPrimePow).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : x ≤ x + n * b := by omega
    have hr : x + n * b ≤ x + (n + 1) * b := by rw [Nat.succ_mul]; omega
    have hs : (8 : ℝ) ≤ f (x + n * b) *
        2 ^ ((Ioc (x + n * b) (x + (n + 1) * b)).filter IsPrimePow).card := by
      rw [hf, Nat.succ_mul, ← add_assoc]
      split
      · exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
      · rename_i h
        have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_of_not_gt h)
        norm_num at hpow
        linarith
    rw [pow_succ, prod_range_succ, ← Ioc_union_Ioc_eq_Ioc hl hr, filter_union,
      card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
        (Ioc_disjoint_Ioc_of_le le_rfl)), pow_add, mul_mul_mul_comm]
    exact mul_le_mul ih hs (by norm_num) ((by positivity : 0 ≤ (8 : ℝ) ^ n).trans ih)

private lemma capped_step {p a μ C : ℝ} (hp : 0 ≤ p) (hm : μ ≤ 1) :
    min (p * a) C - min p C ≤ (if p < C then p else 0) * (a - μ) := by
  split
  · rename_i h
    rw [min_eq_left h.le]
    nlinarith [min_le_left (p * a) C]
  · rename_i h
    rw [min_eq_right (le_of_not_gt h), zero_mul]
    exact sub_nonpos.mpr (min_le_right _ _)

private lemma capped_sum (b N T : ℕ) (f : ℕ → ℝ) (μ : ℝ)
    (hf : ∀ y, 0 ≤ f y) (hm : μ ≤ 1)
    (P : ℕ → ℕ → ℝ) (hP : ∀ x i, P x i = ∏ j ∈ range i, f (x + j * b))
    (hc : (∑ x ∈ range (T ^ 2), ∑ i ∈ range N,
      (if P x i < 4 * (T : ℝ) then P x i else 0) * (f (x + i * b) - μ)) ≤ (T : ℝ) ^ 2) :
    (∑ x ∈ range (T ^ 2), min (P x N) (4 * (T : ℝ))) ≤ 2 * (T : ℝ) ^ 2 := by
  let C := 4 * (T : ℝ)
  have hs (x : ℕ) : min (P x N) C - 1 ≤ ∑ i ∈ range N,
      (if P x i < C then P x i else 0) * (f (x + i * b) - μ) := by
    have h0 : P x 0 = 1 := by simp [hP]
    calc
      _ ≤ min (P x N) C - min (P x 0) C :=
        sub_le_sub_left ((min_le_left _ _).trans h0.le) _
      _ = ∑ i ∈ range N, (min (P x (i+1)) C - min (P x i) C) :=
        (sum_range_sub (fun i => min (P x i) C) N).symm
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [show P x (i+1) = P x i * f (x + i * b) by rw [hP, hP, prod_range_succ]]
        exact capped_step (by rw [hP]; exact prod_nonneg fun _ _ => hf _) hm
  have ht := (sum_le_sum (s := range (T ^ 2)) (fun x _ => hs x)).trans hc
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, mul_one] at ht
  change (∑ x ∈ range (T ^ 2), min (P x N) C) ≤ _
  linarith

private lemma dominates (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ n := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt (k + 1)
    (show (1 : ℝ) < 2 by norm_num)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))]
    with n hn
  have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mp hn
  linarith

/-- At most one in fifteen short blocks has fewer than four prime powers,
in the equivalent normalization by the mean factor. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ b : ℕ in atTop,
    let N := b ^ k
    let T := N ^ (k + 1)
    let L := T ^ 2 + N * b
    let f := fun y : ℕ =>
      if ((Ioc y (y + b)).filter IsPrimePow).card < 4 then (8 : ℝ) else 1 / 2
    (∑ y ∈ range L, f y) / (L : ℝ) ≤ 1

/-- Aggregate correlation with preceding disjoint blocks. The factor
at the current position is excluded from the prefix product. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ᶠ b : ℕ in atTop,
    let N := b ^ k
    let T := N ^ (k + 1)
    let L := T ^ 2 + N * b
    let f := fun y : ℕ =>
      if ((Ioc y (y + b)).filter IsPrimePow).card < 4 then (8 : ℝ) else 1 / 2
    let μ := (∑ y ∈ range L, f y) / (L : ℝ)
    let P := fun x i : ℕ => ∏ j ∈ range i, f (x + j * b)
    (∑ x ∈ range (T ^ 2), ∑ i ∈ range N,
      (if P x i < 4 * (T : ℝ) then P x i else 0) * (f (x + i * b) - μ)) ≤ (T : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R2_H2_R1.H1 := by
  intro hmean hcorr k hk
  obtain ⟨B,hB⟩ := eventually_atTop.mp (dominates k)
  filter_upwards [hmean k hk, hcorr k hk, eventually_ge_atTop B, eventually_gt_atTop 0]
    with b hm hc hb hb0
  let N := b ^ k
  let T := N ^ (k+1)
  let L := T ^ 2 + N * b
  let f := fun y : ℕ =>
    if ((Ioc y (y + b)).filter IsPrimePow).card < 4 then (8 : ℝ) else 1 / 2
  let μ := (∑ y ∈ range L, f y) / (L : ℝ)
  let P := fun x i : ℕ => ∏ j ∈ range i, f (x + j * b)
  let c := fun x : ℕ => ((Ioc x (x + N*b)).filter IsPrimePow).card
  have hf (y : ℕ) : 0 ≤ f y := by unfold f; split <;> norm_num
  have ht : 0 < (T : ℝ) := by unfold T N; positivity
  have hs := capped_sum b N T f μ hf hm P (fun _ _ => rfl) hc
  have hdom : 4 * (T : ℝ) ≤ (2 : ℝ) ^ N := by
    rw [show T = N ^ (k+1) from rfl, Nat.cast_pow]
    exact hB N (hb.trans (Nat.le_self_pow (by omega : k ≠ 0) b))
  have hw (x : ℕ) :
      (1 / (1 + (c x : ℝ))) ^ (k+1) ≤
        1 / (2 * (T : ℝ)) + min (P x N) (4 * (T : ℝ)) / (4 * (T : ℝ)) := by
    by_cases h : c x < 2 * N
    · have hlow : (8 : ℝ) ^ N ≤ P x N * 2 ^ c x :=
        product_lower x b N f (fun _ => rfl)
      have hbig : (2 : ℝ) ^ N ≤ P x N := by
        apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ (2*N) by positivity)
        calc
          _ = (8 : ℝ) ^ N := by rw [pow_mul, ← mul_pow]; norm_num
          _ ≤ P x N * 2 ^ c x := hlow
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h.le)
            (prod_nonneg fun _ _ => hf _)
      rw [min_eq_right (hdom.trans hbig), div_self (by positivity : 4 * (T : ℝ) ≠ 0)]
      exact (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))).trans
        (le_add_of_nonneg_left (by positivity))
    · have hcn : 2 * (N : ℝ) ≤ c x := by exact_mod_cast le_of_not_gt h
      have hpow : 2 * (T : ℝ) ≤ (1 + (c x : ℝ)) ^ (k+1) := by
        unfold T
        rw [Nat.cast_pow]
        calc
          _ ≤ (2 : ℝ) ^ (k+1) * (N : ℝ) ^ (k+1) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
          _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hp : 0 ≤ P x N := prod_nonneg fun _ _ => hf _
      rw [one_div_pow]
      exact (one_div_le_one_div_of_le (by positivity) hpow).trans
        (le_add_of_nonneg_right (div_nonneg (le_min hp (by positivity)) (by positivity)))
  have he : (b ^ (k+1)) ^ k = T := by
    unfold T N
    rw [← pow_mul, ← pow_mul, mul_comm]
  dsimp only
  rw [he, pow_succ b k]
  change (∑ x ∈ range (T ^ 2), (1 / (1 + (c x : ℝ))) ^ (k+1)) ≤ (T : ℝ)
  refine (sum_le_sum (fun x _ => hw x)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, ← sum_div]
  calc
    _ ≤ (T : ℝ) ^ 2 * (1 / (2 * (T : ℝ))) + 2 * (T : ℝ) ^ 2 / (4 * (T : ℝ)) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hs (by positivity))
    _ = _ := by field_simp; ring

end OMA.R_Erdos30_erdos_30_R1_H1_R2_H2_R1_H1_R2
