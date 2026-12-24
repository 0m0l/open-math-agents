import OMAReductions.R_arxiv_2208_13356_R1

-- Credit: @dynamicwebpaige

/-!
# Alekseyev's Convergence Criterion for the Flint-Hills Series

Proof of `OMA.R_arxiv_2208_13356_R1.H1`: if `π` has an irrationality measure exponent
`μ ∈ [2, 5 / 2)` (that is, `C / q ^ μ ≤ |π - p / q|` for some `C > 0` and all
`p, q : ℕ` with `q > 0`), then the Flint-Hills series
`∑ n, 1 / (n ^ 3 * sin(n) ^ 2)` converges.

Proof outline (dyadic shells + minimum spacing):
1. For each `n : ℕ`, let `kNat n = (round (n / π)).toNat` and `distPi n = |n - kNat n * π|`.
   Then `distPi n ≤ π / 2` for all `n`, and for `n ≥ 2` we have `1 ≤ kNat n ≤ n` and
   `C / n ^ (μ - 1) ≤ distPi n`.
2. **Spacing lemma**: if `0 < δ ≤ 1 / 4` and `n₁ < n₂` both satisfy `distPi nᵢ < δ`, then
   `Δn = n₂ - n₁` and `Δk = kNat n₂ - kNat n₁` satisfy `1 ≤ Δk ≤ Δn` and
   `|Δn - Δk * π| < 2 * δ`, so the irrationality bound gives
   `(C / (2 * δ)) ^ (1 / (μ - 1)) ≤ n₂ - n₁`.
3. **Cardinality from spacing**: any finite set `S ⊆ [a, b)` with pairwise gaps at least
   `L > 0` has `S.card ≤ 1 + (b - a) / L`.
4. **Dyadic block bound**: on each block `B_j = [2 ^ j, 2 ^ (j + 1))` (`j ≥ 1`), partition
   into `S_far` (`distPi n ≥ 1 / 4`) and shells `S_m` (`2 ^ -(m + 1) ≤ distPi n < 2 ^ -m`)
   for `2 ≤ m ≤ M_j`, where `M_j` is minimal with `((2 ^ (j + 1)) ^ (μ - 1)) / C < 2 ^ (M_j + 1)`.
   Summing over `S_far` and all shells gives a geometric bound
   `4 * π ^ 2 * (1 / 4) ^ j + (K₁ + K₂) * (2 ^ (2 * μ - 5)) ^ j`.
5. Since `μ < 5 / 2`, we have `2 ^ (2 * μ - 5) < 1`, so partial sums over `Finset.range N`
   are uniformly bounded and `summable_of_sum_range_le` yields summability.
-/

open OMA.R_arxiv_2208_13356_R1

private noncomputable def fhTerm (n : ℕ) : ℝ :=
  1 / (((n : ℝ) ^ 3) * (Real.sin (n : ℝ)) ^ 2)

private noncomputable def kNat (n : ℕ) : ℕ :=
  (round ((n : ℝ) / Real.pi)).toNat

private noncomputable def distPi (n : ℕ) : ℝ :=
  |(n : ℝ) - (kNat n : ℝ) * Real.pi|

private lemma rpow_pow_comm (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (y : ℝ) :
    (x ^ n) ^ y = (x ^ y) ^ n := by
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

private lemma round_div_pi_nonneg (n : ℕ) : 0 ≤ round ((n : ℝ) / Real.pi) := by
  have h0 : 0 ≤ (n : ℝ) / Real.pi := by positivity
  have habs : |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round _
  have hle : -(1 / 2 : ℝ) ≤ (round ((n : ℝ) / Real.pi) : ℝ) := by
    linarith [(abs_le.mp habs).2]
  by_contra hlt
  push Not at hlt
  have h1 : round ((n : ℝ) / Real.pi) ≤ -1 := by omega
  have h2 : (round ((n : ℝ) / Real.pi) : ℝ) ≤ -1 := by exact_mod_cast h1
  linarith

private lemma kNat_cast_int (n : ℕ) : ((kNat n : ℕ) : ℤ) = round ((n : ℝ) / Real.pi) := by
  unfold kNat
  exact Int.toNat_of_nonneg (round_div_pi_nonneg n)

private lemma kNat_cast_real (n : ℕ) : (kNat n : ℝ) = (round ((n : ℝ) / Real.pi) : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (kNat_cast_int n)
  simpa using h

private lemma distPi_le_pi_div_two (n : ℕ) : distPi n ≤ Real.pi / 2 := by
  unfold distPi
  rw [kNat_cast_real]
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq : (n : ℝ) - (round ((n : ℝ) / Real.pi) : ℝ) * Real.pi =
      ((n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)) * Real.pi := by
    field_simp [hpi.ne']
  rw [heq, abs_mul, abs_of_pos hpi]
  have habs := abs_sub_round ((n : ℝ) / Real.pi)
  nlinarith

private lemma kNat_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < kNat n := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : (1 / 2 : ℝ) < (n : ℝ) / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]
    linarith
  have habs : |(n : ℝ) / Real.pi - (kNat n : ℝ)| ≤ 1 / 2 := by
    rw [kNat_cast_real]
    exact abs_sub_round _
  have hk_pos : (0 : ℝ) < (kNat n : ℝ) := by
    linarith [(abs_le.mp habs).2]
  exact_mod_cast hk_pos

private lemma kNat_le_self {n : ℕ} (hn : 1 ≤ n) : kNat n ≤ n := by
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : (n : ℝ) / Real.pi < (n : ℝ) / 3 :=
    div_lt_div_of_pos_left (by linarith) (by norm_num) hpi_gt
  have habs : |(n : ℝ) / Real.pi - (kNat n : ℝ)| ≤ 1 / 2 := by
    rw [kNat_cast_real]
    exact abs_sub_round _
  have hk_lt : (kNat n : ℝ) < (n : ℝ) := by
    linarith [(abs_le.mp habs).1]
  exact_mod_cast le_of_lt hk_lt

private lemma abs_sub_mul_pi_ge {μ C : ℝ}
    (hmeas : ∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    (p q : ℕ) (hq : 0 < q) :
    C / (q : ℝ) ^ (μ - 1) ≤ |(p : ℝ) - (q : ℝ) * Real.pi| := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 := hmeas p q hq
  have h2 := mul_le_mul_of_nonneg_right h1 hqR.le
  have hLHS : C / (q : ℝ) ^ μ * (q : ℝ) = C / (q : ℝ) ^ (μ - 1) := by
    rw [Real.rpow_sub_one hqR.ne' μ]
    have hp : (q : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hqR μ).ne'
    field_simp [hqR.ne', hp]
  have hRHS : |Real.pi - (p : ℝ) / (q : ℝ)| * (q : ℝ) = |(p : ℝ) - (q : ℝ) * Real.pi| := by
    calc
      |Real.pi - (p : ℝ) / (q : ℝ)| * (q : ℝ)
          = |Real.pi - (p : ℝ) / (q : ℝ)| * |(q : ℝ)| := by rw [abs_of_pos hqR]
      _ = |(Real.pi - (p : ℝ) / (q : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
      _ = |(q : ℝ) * Real.pi - (p : ℝ)| := by
        congr 1
        rw [sub_mul, div_mul_cancel₀ _ hqR.ne', mul_comm]
      _ = |(p : ℝ) - (q : ℝ) * Real.pi| := abs_sub_comm _ _
  rw [hLHS, hRHS] at h2
  exact h2

private lemma distPi_ge_of_two_le {μ C : ℝ} (hμ2 : 2 ≤ μ) (hC : 0 < C)
    (hmeas : ∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    {n : ℕ} (hn : 2 ≤ n) :
    C / (n : ℝ) ^ (μ - 1) ≤ distPi n := by
  have hk_pos : 0 < kNat n := kNat_pos_of_two_le hn
  have hk_le : kNat n ≤ n := kNat_le_self (by omega)
  have h1 : C / (kNat n : ℝ) ^ (μ - 1) ≤ distPi n :=
    abs_sub_mul_pi_ge hmeas n (kNat n) hk_pos
  have hkR : (0 : ℝ) < (kNat n : ℝ) := Nat.cast_pos.mpr hk_pos
  have hpow_le : (kNat n : ℝ) ^ (μ - 1) ≤ (n : ℝ) ^ (μ - 1) :=
    Real.rpow_le_rpow hkR.le (by exact_mod_cast hk_le) (by linarith)
  have hpow_pos : 0 < (kNat n : ℝ) ^ (μ - 1) := Real.rpow_pos_of_pos hkR _
  exact (div_le_div_of_nonneg_left hC.le hpow_pos hpow_le).trans h1

private lemma gap_of_distPi_lt {μ C δ : ℝ} (hμ2 : 2 ≤ μ) (hC : 0 < C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4)
    (hmeas : ∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    {n₁ n₂ : ℕ} (hlt : n₁ < n₂) (h1 : distPi n₁ < δ) (h2 : distPi n₂ < δ) :
    (C / (2 * δ)) ^ (1 / (μ - 1)) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
  set Δn : ℕ := n₂ - n₁
  have hΔn_pos : 0 < Δn := Nat.sub_pos_of_lt hlt
  have hΔn_cast : (Δn : ℝ) = (n₂ : ℝ) - (n₁ : ℝ) := Nat.cast_sub hlt.le
  have hdiff_lt : |(Δn : ℝ) - ((kNat n₂ : ℝ) - (kNat n₁ : ℝ)) * Real.pi| < 2 * δ := by
    have heq : (Δn : ℝ) - ((kNat n₂ : ℝ) - (kNat n₁ : ℝ)) * Real.pi =
        ((n₂ : ℝ) - (kNat n₂ : ℝ) * Real.pi) - ((n₁ : ℝ) - (kNat n₁ : ℝ) * Real.pi) := by
      rw [hΔn_cast]
      ring
    rw [heq]
    have htri := abs_sub ((n₂ : ℝ) - (kNat n₂ : ℝ) * Real.pi) ((n₁ : ℝ) - (kNat n₁ : ℝ) * Real.pi)
    unfold distPi at h1 h2
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hΔn_ge1 : (1 : ℝ) ≤ (Δn : ℝ) := by exact_mod_cast hΔn_pos
  have hk_lt : kNat n₁ < kNat n₂ := by
    have hup : (Δn : ℝ) - ((kNat n₂ : ℝ) - (kNat n₁ : ℝ)) * Real.pi < 2 * δ :=
      (abs_lt.mp hdiff_lt).2
    have hprod_pos : 0 < ((kNat n₂ : ℝ) - (kNat n₁ : ℝ)) * Real.pi := by linarith
    have hk_sub_pos : 0 < (kNat n₂ : ℝ) - (kNat n₁ : ℝ) := by nlinarith
    have hkR_lt : (kNat n₁ : ℝ) < (kNat n₂ : ℝ) := by linarith
    exact_mod_cast hkR_lt
  set Δk : ℕ := kNat n₂ - kNat n₁
  have hΔk_pos : 0 < Δk := Nat.sub_pos_of_lt hk_lt
  have hΔk_cast : (Δk : ℝ) = (kNat n₂ : ℝ) - (kNat n₁ : ℝ) := Nat.cast_sub hk_lt.le
  rw [← hΔk_cast] at hdiff_lt
  have hΔk_ge1 : (1 : ℝ) ≤ (Δk : ℝ) := by exact_mod_cast hΔk_pos
  have hΔk_le : (Δk : ℝ) ≤ (Δn : ℝ) := by
    have hlo : -(2 * δ) < (Δn : ℝ) - (Δk : ℝ) * Real.pi := (abs_lt.mp hdiff_lt).1
    nlinarith
  have hmeas_diff : C / (Δk : ℝ) ^ (μ - 1) ≤ |(Δn : ℝ) - (Δk : ℝ) * Real.pi| :=
    abs_sub_mul_pi_ge hmeas Δn Δk hΔk_pos
  have hΔk_Rpos : (0 : ℝ) < (Δk : ℝ) := Nat.cast_pos.mpr hΔk_pos
  have hΔn_Rpos : (0 : ℝ) < (Δn : ℝ) := Nat.cast_pos.mpr hΔn_pos
  have hpow_le : (Δk : ℝ) ^ (μ - 1) ≤ (Δn : ℝ) ^ (μ - 1) :=
    Real.rpow_le_rpow hΔk_Rpos.le hΔk_le (by linarith)
  have hC_lt : C / (Δn : ℝ) ^ (μ - 1) < 2 * δ :=
    (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hΔk_Rpos _) hpow_le).trans_lt
      (hmeas_diff.trans_lt hdiff_lt)
  have hdiv_le : C / (2 * δ) ≤ (Δn : ℝ) ^ (μ - 1) := by
    have hmul : C < 2 * δ * (Δn : ℝ) ^ (μ - 1) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hΔn_Rpos _)).mp hC_lt
    exact (div_le_iff₀ (by positivity : 0 < 2 * δ)).mpr (by linarith)
  have hα_pos : 0 < 1 / (μ - 1) := by
    have hμ1 : 0 < μ - 1 := by linarith
    positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le hα_pos.le
  rw [← Real.rpow_mul hΔn_Rpos.le] at hrpow
  have hmul1 : (μ - 1) * (1 / (μ - 1)) = 1 := by
    have hne : μ - 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [hmul1, Real.rpow_one, hΔn_cast] at hrpow
  exact hrpow

private lemma gap_mul_card_sub_one_le {L : ℝ} :
    ∀ (k : ℕ) (S : Finset ℕ) (hne : S.Nonempty),
      S.card = k →
      (∀ x ∈ S, ∀ y ∈ S, x < y → L ≤ (y : ℝ) - (x : ℝ)) →
      ((S.card : ℝ) - 1) * L ≤ (S.max' hne : ℝ) - (S.min' hne : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro S hne hcard _
    exact absurd hcard hne.card_pos.ne'
  | succ k ih =>
    intro S hne hcard hgap
    by_cases hk0 : k = 0
    · subst hk0
      rw [hcard]
      have hle : (S.min' hne : ℝ) ≤ (S.max' hne : ℝ) := by
        exact_mod_cast Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)
      push_cast
      linarith
    · set M := S.max' hne
      set T := S.erase M
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hT_card : T.card = k := by
        rw [Finset.card_erase_of_mem hM_mem, hcard]
        omega
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hT_sub : T ⊆ S := Finset.erase_subset M S
      have hT_ih := ih T hT_ne hT_card
        (fun x hx y hy hxy => hgap x (hT_sub hx) y (hT_sub hy) hxy)
      set M' := T.max' hT_ne
      have hM'_memT : M' ∈ T := Finset.max'_mem T hT_ne
      have hM'_memS : M' ∈ S := hT_sub hM'_memT
      have hM'_ne : M' ≠ M := (Finset.mem_erase.mp hM'_memT).1
      have hM'_le : M' ≤ M := Finset.le_max' S M' hM'_memS
      have hM'_lt : M' < M := lt_of_le_of_ne hM'_le hM'_ne
      have hstep : L ≤ (M : ℝ) - (M' : ℝ) := hgap M' hM'_memS M hM_mem hM'_lt
      have hmin_le : (S.min' hne : ℝ) ≤ (T.min' hT_ne : ℝ) := by
        exact_mod_cast Finset.min'_le S (T.min' hT_ne) (hT_sub (Finset.min'_mem T hT_ne))
      have hScard : (S.card : ℝ) = (T.card : ℝ) + 1 := by
        rw [hcard, hT_card]
        push_cast
        ring
      rw [hScard]
      linarith

private lemma card_le_of_gap {S : Finset ℕ} {a b : ℕ} {L : ℝ} (hL : 0 < L) (hab : a ≤ b)
    (hS : ∀ n ∈ S, a ≤ n ∧ n < b)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → L ≤ (y : ℝ) - (x : ℝ)) :
    (S.card : ℝ) ≤ 1 + ((b : ℝ) - (a : ℝ)) / L := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hdiv : 0 ≤ ((b : ℝ) - (a : ℝ)) / L := div_nonneg (by linarith) hL.le
    linarith
  · have h1 := gap_mul_card_sub_one_le S.card S hne rfl hgap
    have hmin : (a : ℝ) ≤ (S.min' hne : ℝ) := by
      exact_mod_cast (hS _ (Finset.min'_mem S hne)).1
    have hmax : (S.max' hne : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast le_of_lt (hS _ (Finset.max'_mem S hne)).2
    have h2 : ((S.card : ℝ) - 1) * L ≤ (b : ℝ) - (a : ℝ) := by linarith
    have h3 : (S.card : ℝ) - 1 ≤ ((b : ℝ) - (a : ℝ)) / L := (le_div_iff₀ hL).mpr h2
    linarith

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β]
    (A B : Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hinter : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_sum_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (by linarith)

private lemma sum_pow_range_le_two_mul {r : ℝ} (hr : 2 ≤ r) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), r ^ m ≤ 2 * r ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hpow : 0 ≤ r ^ M := pow_nonneg (by linarith) M
    have hstep : 2 * r ^ M ≤ r * r ^ M := mul_le_mul_of_nonneg_right hr hpow
    rw [pow_succ']
    linarith

private lemma sum_pow_Icc_le_two_mul {r : ℝ} (hr : 2 ≤ r) (M : ℕ) :
    ∑ m ∈ Finset.Icc 2 M, r ^ m ≤ 2 * r ^ M := by
  have hsub : Finset.Icc 2 M ⊆ Finset.range (M + 1) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun m _ _ => pow_nonneg (by linarith) m)).trans (sum_pow_range_le_two_mul hr M)

private lemma sum_geom_range_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, t ^ j ≤ 1 / (1 - t) := by
  have hmul : (1 - t) * ∑ j ∈ Finset.range N, t ^ j = 1 - t ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - t) * ∑ j ∈ Finset.range N, t ^ j ≤ 1 := by
    rw [hmul]
    have : 0 ≤ t ^ N := pow_nonneg ht0 N
    linarith
  exact (le_div_iff₀ (by linarith : 0 < 1 - t)).mpr (by linarith)

private lemma sum_range_two_pow (f : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (2 ^ (m + 1)), f n =
      (∑ n ∈ Finset.range 2, f n) +
        ∑ j ∈ Finset.Ico 1 (m + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : 2 ^ (m + 1) ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← Finset.sum_range_add_sum_Ico f hle, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
    ring

private lemma dyadic_block_bound {μ C : ℝ} (hμ2 : 2 ≤ μ) (hC : 0 < C)
    (hmeas : ∀ (p q : ℕ), 0 < q → C / (q : ℝ) ^ μ ≤ |Real.pi - (p : ℝ) / (q : ℝ)|)
    (j : ℕ) (hj : 1 ≤ j) :
    let α : ℝ := 1 / (μ - 1)
    let A : ℝ := 1 / (C / 2) ^ α
    let q : ℝ := (2 : ℝ) ^ (2 * μ - 5)
    let K₁ : ℝ := 2 * Real.pi ^ 2 * (2 : ℝ) ^ (2 * μ - 2) / C ^ 2
    let K₂ : ℝ := 2 * Real.pi ^ 2 * A * (2 : ℝ) ^ (2 * μ - 3) / C ^ (2 - α)
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), fhTerm n ≤
      4 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ j + (K₁ + K₂) * q ^ j := by
  classical
  intro α A q K₁ K₂
  set B : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  set X : ℝ := ((2 : ℝ) ^ (j + 1)) ^ (μ - 1) / C
  have hμ1_pos : 0 < μ - 1 := by linarith
  have hα_pos : 0 < α := div_pos one_pos hμ1_pos
  have hα_le1 : α ≤ 1 := by
    dsimp [α]
    exact (div_le_one hμ1_pos).mpr (by linarith)
  have h2α_ge1 : 1 ≤ 2 - α := by linarith
  have hA_pos : 0 < A := by
    dsimp [A]
    positivity
  have hK₁_nn : 0 ≤ K₁ := by
    dsimp [K₁]
    positivity
  have hK₂_nn : 0 ≤ K₂ := by
    dsimp [K₂]
    positivity
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hX_pos : 0 < X := by
    dsimp [X]
    positivity
  have hex : ∃ M : ℕ, X < (2 : ℝ) ^ (M + 1) := by
    refine ⟨⌈X⌉₊, ?_⟩
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) < (2 : ℝ) ^ ⌈X⌉₊ := by
      exact_mod_cast (Nat.lt_two_pow_self : ⌈X⌉₊ < 2 ^ ⌈X⌉₊)
    have h3 : (2 : ℝ) ^ ⌈X⌉₊ < (2 : ℝ) ^ (⌈X⌉₊ + 1) := by
      rw [pow_succ']
      have : (0 : ℝ) < (2 : ℝ) ^ ⌈X⌉₊ := by positivity
      linarith
    linarith
  set M : ℕ := Nat.find hex
  have hM_spec : X < (2 : ℝ) ^ (M + 1) := Nat.find_spec hex
  have hM_low : 1 / (2 : ℝ) ^ (M + 1) < C / ((2 : ℝ) ^ (j + 1)) ^ (μ - 1) := by
    have hinv : C / ((2 : ℝ) ^ (j + 1)) ^ (μ - 1) = 1 / X := by
      dsimp [X]
      rw [one_div_div]
    rw [hinv]
    exact one_div_lt_one_div_of_lt hX_pos hM_spec
  set S_far : Finset ℕ := B.filter (fun n => (1 / 4 : ℝ) ≤ distPi n)
  set S_shell : ℕ → Finset ℕ := fun m =>
    B.filter (fun n => 1 / (2 : ℝ) ^ (m + 1) ≤ distPi n ∧ distPi n < 1 / (2 : ℝ) ^ m)
  have hB_sub : B ⊆ S_far ∪ (Finset.Icc 2 M).biUnion S_shell := by
    intro n hn
    rw [Finset.mem_union]
    by_cases hfar : (1 / 4 : ℝ) ≤ distPi n
    · left
      exact Finset.mem_filter.mpr ⟨hn, hfar⟩
    · right
      push Not at hfar
      have hn_bounds : 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := Finset.mem_Ico.mp hn
      have hn2 : 2 ≤ n := by
        have h2j : 2 ≤ 2 ^ j := by
          calc
            2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        omega
      have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
      have hdist_lo : C / ((2 : ℝ) ^ (j + 1)) ^ (μ - 1) ≤ distPi n := by
        have h1 : C / (n : ℝ) ^ (μ - 1) ≤ distPi n := distPi_ge_of_two_le hμ2 hC hmeas hn2
        have hle_n : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hn_bounds.2.le
        have hpow_le : (n : ℝ) ^ (μ - 1) ≤ ((2 : ℝ) ^ (j + 1)) ^ (μ - 1) :=
          Real.rpow_le_rpow hn_posR.le hle_n hμ1_pos.le
        exact (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hn_posR _) hpow_le).trans h1
      have hex_m : ∃ m : ℕ, 1 / (2 : ℝ) ^ (m + 1) ≤ distPi n :=
        ⟨M, hM_low.le.trans hdist_lo⟩
      set m : ℕ := Nat.find hex_m
      have hm_le : m ≤ M := Nat.find_min' hex_m (hM_low.le.trans hdist_lo)
      have hm_spec : 1 / (2 : ℝ) ^ (m + 1) ≤ distPi n := Nat.find_spec hex_m
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt2
        interval_cases m
        · norm_num at hm_spec; linarith
        · norm_num at hm_spec; linarith
      have hm_lt : distPi n < 1 / (2 : ℝ) ^ m := by
        have hmin := Nat.find_min hex_m (by omega : m - 1 < m)
        push Not at hmin
        have hm1 : m - 1 + 1 = m := by omega
        rw [hm1] at hmin
        exact hmin
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_ge2, hm_le⟩,
        Finset.mem_filter.mpr ⟨hn, hm_spec, hm_lt⟩⟩
  have hsum_split :
      ∑ n ∈ B, fhTerm n ≤
        (∑ n ∈ S_far, fhTerm n) + ∑ m ∈ Finset.Icc 2 M, ∑ n ∈ S_shell m, fhTerm n := by
    calc
      ∑ n ∈ B, fhTerm n
          ≤ ∑ n ∈ S_far ∪ (Finset.Icc 2 M).biUnion S_shell, fhTerm n :=
        Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun n _ _ => term_nonneg n)
      _ ≤ (∑ n ∈ S_far, fhTerm n) + ∑ n ∈ (Finset.Icc 2 M).biUnion S_shell, fhTerm n :=
        sum_union_le_of_nonneg S_far _ fhTerm term_nonneg
      _ ≤ (∑ n ∈ S_far, fhTerm n) + ∑ m ∈ Finset.Icc 2 M, ∑ n ∈ S_shell m, fhTerm n := by
        linarith [sum_biUnion_le_sum_sum (Finset.Icc 2 M) S_shell fhTerm term_nonneg]
  have hfar_bound : ∑ n ∈ S_far, fhTerm n ≤ 4 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ j := by
    have hterm_far : ∀ n ∈ S_far, fhTerm n ≤ 4 * Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3 := by
      intro n hn
      have ⟨hnB, hδ⟩ := Finset.mem_filter.mp hn
      have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hnB).1
      have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_lo
      have hloR : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have h1 : fhTerm n ≤ (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * (1 / 4 : ℝ) ^ 2) := by
        simpa [fhTerm, distPi] using term_le_of_abs_sub_le (n := n) (k := (kNat n : ℤ))
          (δ := 1 / 4) hn_pos (by norm_num) (by simpa [distPi] using hδ)
          (by simpa [distPi] using distPi_le_pi_div_two n)
      have h2 : (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * (1 / 4 : ℝ) ^ 2) =
          4 * Real.pi ^ 2 / (n : ℝ) ^ 3 := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hnR]
      have h3 : 4 * Real.pi ^ 2 / (n : ℝ) ^ 3 ≤ 4 * Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) hloR 3
      linarith
    have hcard_far : (S_far.card : ℝ) ≤ (2 : ℝ) ^ j := by
      have h1 : S_far.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ B)
      have hBcard : B.card = 2 ^ j := by
        change (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j
        rw [Nat.card_Ico]
        have h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
        rw [h2j, Nat.add_sub_cancel]
      rw [hBcard] at h1
      exact_mod_cast h1
    calc
      ∑ n ∈ S_far, fhTerm n
          ≤ ∑ _n ∈ S_far, (4 * Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) :=
        Finset.sum_le_sum hterm_far
      _ = (S_far.card : ℝ) * (4 * Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ j * (4 * Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) :=
        mul_le_mul_of_nonneg_right hcard_far (by positivity)
      _ = 4 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ j := by
        have h4 : ((4 : ℝ) ^ j) = ((2 : ℝ) ^ j) ^ 2 := by
          rw [← pow_mul, mul_comm j 2, pow_mul]
          norm_num
        rw [one_div_pow, h4]
        have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        field_simp [h2j]
  have hshells_bound :
      ∑ m ∈ Finset.Icc 2 M, ∑ n ∈ S_shell m, fhTerm n ≤ (K₁ + K₂) * q ^ j := by
    by_cases hM2 : M < 2
    · have hempty : Finset.Icc 2 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
    · push Not at hM2
      have h2M_le_X : (2 : ℝ) ^ M ≤ X := by
        have hmin := Nat.find_min hex (by omega : M - 1 < M)
        push Not at hmin
        have hM1 : M - 1 + 1 = M := by omega
        rw [hM1] at hmin
        exact hmin
      set r : ℝ := 4 / (2 : ℝ) ^ α
      have hr_eq : r = (2 : ℝ) ^ (2 - α) := by
        dsimp [r]
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hr_ge2 : 2 ≤ r := by
        dsimp [r]
        have h2α_le : (2 : ℝ) ^ α ≤ 2 := by
          calc
            (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
            _ = 2 := Real.rpow_one 2
        have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
        rw [le_div_iff₀ h2α_pos]
        linarith
      have hshell_term : ∀ m ∈ Finset.Icc 2 M,
          ∑ n ∈ S_shell m, fhTerm n ≤
            (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ m +
              (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * r ^ m := by
        intro m hm
        have hm_ge2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hterm_m : ∀ n ∈ S_shell m,
            fhTerm n ≤ Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3 := by
          intro n hn
          have ⟨hnB, hδlo, _⟩ := Finset.mem_filter.mp hn
          have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hnB).1
          have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_lo
          have hloR : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hn_lo
          have h1 : fhTerm n ≤
              (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * (1 / (2 : ℝ) ^ (m + 1)) ^ 2) := by
            simpa [fhTerm, distPi] using term_le_of_abs_sub_le (n := n) (k := (kNat n : ℤ))
              (δ := 1 / (2 : ℝ) ^ (m + 1)) hn_pos (by positivity)
              (by simpa [distPi] using hδlo)
              (by simpa [distPi] using distPi_le_pi_div_two n)
          have h2 : (Real.pi ^ 2 / 4) / (((n : ℝ) ^ 3) * (1 / (2 : ℝ) ^ (m + 1)) ^ 2) =
              Real.pi ^ 2 * (4 : ℝ) ^ m / (n : ℝ) ^ 3 := by
            have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
            have h4m : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * (4 : ℝ) ^ m := by
              have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
                rw [← pow_mul, mul_comm m 2, pow_mul]
                norm_num
              rw [h4, pow_succ']
              ring
            rw [one_div_pow, h4m]
            have h4pos : (4 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hnR, h4pos]
          have h3 : Real.pi ^ 2 * (4 : ℝ) ^ m / (n : ℝ) ^ 3 ≤
              Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact pow_le_pow_left₀ (by positivity) hloR 3
          linarith
        set δ : ℝ := 1 / (2 : ℝ) ^ m
        have hδ_pos : 0 < δ := by dsimp [δ]; positivity
        have hδ_le : δ ≤ 1 / 4 := by
          dsimp [δ]
          have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
            calc
              (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge2
          exact one_div_le_one_div_of_le (by norm_num) h4le
        set L : ℝ := (C / (2 * δ)) ^ α
        have hL_pos : 0 < L := Real.rpow_pos_of_pos (by positivity) α
        have hcard_m : ((S_shell m).card : ℝ) ≤
            1 + A * (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ α) ^ m := by
          have hgap : ∀ x ∈ S_shell m, ∀ y ∈ S_shell m, x < y → L ≤ (y : ℝ) - (x : ℝ) := by
            intro x hx y hy hxy
            exact gap_of_distPi_lt hμ2 hC hδ_pos hδ_le hmeas hxy
              (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
          have hsubB : ∀ n ∈ S_shell m, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
            intro n hn
            exact Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          have hc := card_le_of_gap hL_pos (Nat.pow_le_pow_right (by norm_num) (by omega))
            hsubB hgap
          have hwidth : ((2 ^ (j + 1) : ℕ) : ℝ) - ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by
            push_cast
            rw [pow_succ']
            ring
          rw [hwidth] at hc
          have hL_eq : L = (C / 2) ^ α * ((2 : ℝ) ^ α) ^ m := by
            dsimp [L, δ]
            have harg : C / (2 * (1 / (2 : ℝ) ^ m)) = (C / 2) * (2 : ℝ) ^ m := by
              have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
              field_simp [h2m]
            rw [harg, Real.mul_rpow (by positivity) (by positivity),
              rpow_pow_comm 2 (by norm_num) m α]
          have hdiv_eq : (2 : ℝ) ^ j / L = A * (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ α) ^ m := by
            rw [hL_eq]
            dsimp [A]
            rw [one_div_pow]
            have h1 : (C / 2) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
            have h2 : ((2 : ℝ) ^ α) ^ m ≠ 0 :=
              (pow_pos (Real.rpow_pos_of_pos (by norm_num) α) m).ne'
            field_simp [h1, h2]
          rw [hdiv_eq] at hc
          exact hc
        calc
          ∑ n ∈ S_shell m, fhTerm n
              ≤ ∑ _n ∈ S_shell m, (Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3) :=
            Finset.sum_le_sum hterm_m
          _ = ((S_shell m).card : ℝ) * (Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 + A * (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ α) ^ m) *
                (Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_m (by positivity)
          _ = (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ m +
                (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * r ^ m := by
            have hrm : (1 / (2 : ℝ) ^ α) ^ m * (4 : ℝ) ^ m = r ^ m := by
              rw [← mul_pow]
              dsimp [r]
              congr 1
              ring
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            calc
              (1 + A * (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ α) ^ m) *
                  (Real.pi ^ 2 * (4 : ℝ) ^ m / ((2 : ℝ) ^ j) ^ 3)
                  = (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ m +
                      (Real.pi ^ 2 * A * ((2 : ℝ) ^ j / ((2 : ℝ) ^ j) ^ 3)) *
                        ((1 / (2 : ℝ) ^ α) ^ m * (4 : ℝ) ^ m) := by ring
              _ = (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ m +
                    (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * r ^ m := by
                rw [hrm]
                field_simp [h2j]
      have hsum_shells_le :
          ∑ m ∈ Finset.Icc 2 M, ∑ n ∈ S_shell m, fhTerm n ≤
            (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (2 * (4 : ℝ) ^ M) +
              (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (2 * r ^ M) := by
        calc
          ∑ m ∈ Finset.Icc 2 M, ∑ n ∈ S_shell m, fhTerm n
              ≤ ∑ m ∈ Finset.Icc 2 M,
                  ((Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (4 : ℝ) ^ m +
                    (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * r ^ m) :=
            Finset.sum_le_sum hshell_term
          _ = (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (∑ m ∈ Finset.Icc 2 M, (4 : ℝ) ^ m) +
                (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (∑ m ∈ Finset.Icc 2 M, r ^ m) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (2 * (4 : ℝ) ^ M) +
                (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (2 * r ^ M) := by
            have h1 := mul_le_mul_of_nonneg_left (sum_pow_Icc_le_two_mul (by norm_num : (2 : ℝ) ≤ 4) M)
              (by positivity : 0 ≤ Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3)
            have h2 := mul_le_mul_of_nonneg_left (sum_pow_Icc_le_two_mul hr_ge2 M)
              (by positivity : 0 ≤ Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2)
            linarith
      have hterm1 : (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (2 * (4 : ℝ) ^ M) ≤ K₁ * q ^ j := by
        have h4M : (4 : ℝ) ^ M ≤ X ^ 2 := by
          have h4eq : (4 : ℝ) ^ M = ((2 : ℝ) ^ M) ^ 2 := by
            rw [← pow_mul, mul_comm M 2, pow_mul]
            norm_num
          rw [h4eq]
          exact pow_le_pow_left₀ (by positivity) h2M_le_X 2
        have hX2 : X ^ 2 = ((2 : ℝ) ^ (2 * μ - 2) / C ^ 2) * ((2 : ℝ) ^ (2 * μ - 2)) ^ j := by
          dsimp [X]
          rw [div_pow, ← Real.rpow_natCast (((2 : ℝ) ^ (j + 1)) ^ (μ - 1)) 2,
            ← Real.rpow_mul (by positivity)]
          have hexp : (μ - 1) * (2 : ℕ) = 2 * μ - 2 := by push_cast; ring
          rw [hexp, pow_succ', Real.mul_rpow (by norm_num) (by positivity),
            rpow_pow_comm 2 (by norm_num) j (2 * μ - 2)]
          ring
        have hq_ratio : ((2 : ℝ) ^ (2 * μ - 2)) ^ j / ((2 : ℝ) ^ j) ^ 3 = q ^ j := by
          have h8 : ((2 : ℝ) ^ j) ^ 3 = ((2 : ℝ) ^ (3 : ℝ)) ^ j := by
            rw [← pow_mul, mul_comm j 3, pow_mul]
            norm_num
          rw [h8, ← div_pow, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          dsimp [q]
          congr 2
          ring
        calc
          (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (2 * (4 : ℝ) ^ M)
              ≤ (Real.pi ^ 2 / ((2 : ℝ) ^ j) ^ 3) * (2 * X ^ 2) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K₁ * (((2 : ℝ) ^ (2 * μ - 2)) ^ j / ((2 : ℝ) ^ j) ^ 3) := by
            rw [hX2]
            dsimp [K₁]
            ring
          _ = K₁ * q ^ j := by rw [hq_ratio]
      have hterm2 : (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (2 * r ^ M) ≤ K₂ * q ^ j := by
        have hrM : r ^ M ≤ X ^ (2 - α) := by
          rw [hr_eq, ← rpow_pow_comm 2 (by norm_num) M (2 - α)]
          exact Real.rpow_le_rpow (by positivity) h2M_le_X (by linarith)
        have hexp_id : (μ - 1) * (2 - α) = 2 * μ - 3 := by
          dsimp [α]
          have hne : μ - 1 ≠ 0 := hμ1_pos.ne'
          field_simp [hne]
          ring
        have hXα : X ^ (2 - α) =
            ((2 : ℝ) ^ (2 * μ - 3) / C ^ (2 - α)) * ((2 : ℝ) ^ (2 * μ - 3)) ^ j := by
          dsimp [X]
          rw [Real.div_rpow (by positivity) hC.le, ← Real.rpow_mul (by positivity), hexp_id,
            pow_succ', Real.mul_rpow (by norm_num) (by positivity),
            rpow_pow_comm 2 (by norm_num) j (2 * μ - 3)]
          ring
        have hq_ratio2 : ((2 : ℝ) ^ (2 * μ - 3)) ^ j / ((2 : ℝ) ^ j) ^ 2 = q ^ j := by
          have h4 : ((2 : ℝ) ^ j) ^ 2 = ((2 : ℝ) ^ (2 : ℝ)) ^ j := by
            rw [← pow_mul, mul_comm j 2, pow_mul]
            norm_num
          rw [h4, ← div_pow, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          dsimp [q]
          congr 2
          ring
        calc
          (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (2 * r ^ M)
              ≤ (Real.pi ^ 2 * A / ((2 : ℝ) ^ j) ^ 2) * (2 * X ^ (2 - α)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K₂ * (((2 : ℝ) ^ (2 * μ - 3)) ^ j / ((2 : ℝ) ^ j) ^ 2) := by
            rw [hXα]
            dsimp [K₂]
            ring
          _ = K₂ * q ^ j := by rw [hq_ratio2]
      linarith
  linarith

theorem OMA.solution : OMA.R_arxiv_2208_13356_R1.H1 := by
  intro μ C hμ2 hμ5 hC hmeas
  set α : ℝ := 1 / (μ - 1)
  set A : ℝ := 1 / (C / 2) ^ α
  set q : ℝ := (2 : ℝ) ^ (2 * μ - 5)
  set K₁ : ℝ := 2 * Real.pi ^ 2 * (2 : ℝ) ^ (2 * μ - 2) / C ^ 2
  set K₂ : ℝ := 2 * Real.pi ^ 2 * A * (2 : ℝ) ^ (2 * μ - 3) / C ^ (2 - α)
  have hμ1_pos : 0 < μ - 1 := by linarith
  have hα_pos : 0 < α := div_pos one_pos hμ1_pos
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hK_nn : 0 ≤ K₁ + K₂ := by dsimp [K₁, K₂]; positivity
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hq_lt1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : 2 * μ - 5 < 0)
  set bound : ℝ :=
    (∑ n ∈ Finset.range 2, fhTerm n) + 4 * Real.pi ^ 2 * (1 / (1 - (1 / 4 : ℝ))) +
      (K₁ + K₂) * (1 / (1 - q))
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, fhTerm n ≤ bound := by
    intro N
    have hN_le : N ≤ 2 ^ (N + 1) := by
      have h1 : N < 2 ^ N := Nat.lt_two_pow_self
      have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsub : Finset.range N ⊆ Finset.range (2 ^ (N + 1)) := Finset.range_mono hN_le
    have h1 : ∑ n ∈ Finset.range N, fhTerm n ≤ ∑ n ∈ Finset.range (2 ^ (N + 1)), fhTerm n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => term_nonneg n)
    rw [sum_range_two_pow] at h1
    have hblocks :
        ∑ j ∈ Finset.Ico 1 (N + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), fhTerm n ≤
          ∑ j ∈ Finset.Ico 1 (N + 1),
            (4 * Real.pi ^ 2 * (1 / 4 : ℝ) ^ j + (K₁ + K₂) * q ^ j) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      exact dyadic_block_bound hμ2 hC hmeas j (Finset.mem_Ico.mp hj).1
    have hIco_sub : Finset.Ico 1 (N + 1) ⊆ Finset.range (N + 1) := by
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have hgeom1 : ∑ j ∈ Finset.Ico 1 (N + 1), (1 / 4 : ℝ) ^ j ≤ 1 / (1 - (1 / 4 : ℝ)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun j _ _ => by positivity)).trans
        (sum_geom_range_le (by norm_num) (by norm_num) (N + 1))
    have hgeom2 : ∑ j ∈ Finset.Ico 1 (N + 1), q ^ j ≤ 1 / (1 - q) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun j _ _ => by positivity)).trans
        (sum_geom_range_le hq_pos.le hq_lt1 (N + 1))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hblocks
    have hm1 := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left hgeom2 hK_nn
    dsimp [bound]
    linarith
  exact summable_of_sum_range_le term_nonneg hsum_le
