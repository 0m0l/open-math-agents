import OMAStatements.S_oeis_a361190

-- Reduction oeis-a361190.R3 of A361190: Number of 4n-step lattice paths starting and ending at (0,0) that do not go above the diagonal x=y or below the x-axis using steps
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a361190.R3: Combinatorial tilted-measure identity and Kotesovec ratio Tauberian assembly

We unconditionally prove inside this reduction three components of Kotesovec's lattice-path
asymptotic for A361190:
1. `tilted_sum_eq`: every `4n`-step path returning to `(0, 0)` satisfies the pointwise step-exponent
   relation `2 * e(b) = 3 + (step b).1`, forcing total binary weight `2 ^ (-6 * n)` and identifying
   the tilted cone-excursion probability with `(a n : ℝ) / 2 ^ (6 * n)` without any hypothesis.
2. `a_pos`: explicit periodic excursions `(NE, SE, W, W) ^ n` remain inside the wedge `0 ≤ y ≤ x`
   at every intermediate step and return to `(0, 0)`, proving `0 < a n` for all `n : ℕ`.
3. `ratio_telescoping`: combining Varopoulos-type two-sided cone-excursion bounds (`H1`) with
   summability of the one-step Kotesovec ratio discrepancy (`H2`), telescoping Cauchy convergence
   produces a strictly positive limit `c > 0` for `n ^ α * P(n)` and yields the exact asymptotic
   equivalence `a(n) ~ c * 2 ^ (6 * n) / n ^ (1 + π / arctan (√2))`.
-/

namespace OMA.R_oeis_a361190_R3

open Filter Asymptotics
open scoped Topology

/-- Two-sided Varopoulos order-of-magnitude bounds for the tilted `4n`-step wedge excursion
probability with exponent `1 + π / arctan (√2)`. -/
def H1 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    c₁ / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2)) ≤
      (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
        OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
          (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) ∧
    (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
      (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
        (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
      OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
        (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) ≤
      c₂ / (n : ℝ) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))

/-- Summability of the one-step Kotesovec ratio discrepancy for the tilted `4n`-step wedge
excursion probability. -/
def H2 : Prop :=
  Summable fun n : ℕ =>
    |((Finset.univ.filter (fun w : Fin (4 * (n + 1)) → Fin 3 =>
        (∀ k ≤ 4 * (n + 1), 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
        OMA.S_oeis_a361190.pos w (4 * (n + 1)) = (0, 0))).sum
          (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))) /
      ((Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
        OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
          (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))) -
      ((n : ℝ) / ((n : ℝ) + 1)) ^ (1 + Real.pi / Real.arctan (Real.sqrt 2))|

lemma step_exp_rel (b : Fin 3) :
    (2 : ℤ) * ((![2, 2, 1] : Fin 3 → ℕ) b : ℤ) = 3 + (OMA.S_oeis_a361190.step b).1 := by
  fin_cases b <;> rfl

private lemma step_weight_eq_pow (b : Fin 3) :
    (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) b = ((2 : ℝ)⁻¹) ^ ((![2, 2, 1] : Fin 3 → ℕ) b) := by
  fin_cases b <;> norm_num

private lemma pos_fst_eq_sum {L : ℕ} (w : Fin L → Fin 3) (k : ℕ) :
    (OMA.S_oeis_a361190.pos w k).1 =
      ∑ i : Fin L, if (i : ℕ) < k then (OMA.S_oeis_a361190.step (w i)).1 else 0 := by
  unfold OMA.S_oeis_a361190.pos
  rw [Prod.fst_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

private lemma return_word_prod (n : ℕ) (w : Fin (4 * n) → Fin 3)
    (hret : OMA.S_oeis_a361190.pos w (4 * n) = (0, 0)) :
    (∏ i : Fin (4 * n), (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) =
      1 / (2 : ℝ) ^ (6 * n) := by
  have hfst : ∑ i : Fin (4 * n), (OMA.S_oeis_a361190.step (w i)).1 = 0 := by
    have h1 := pos_fst_eq_sum w (4 * n)
    rw [hret] at h1
    simpa [Fin.is_lt] using h1.symm
  have hsum_z :
      (2 : ℤ) * (∑ i : Fin (4 * n), ((![2, 2, 1] : Fin 3 → ℕ) (w i) : ℤ)) = 12 * (n : ℤ) := by
    rw [Finset.mul_sum]
    have hcongr :
        ∑ i : Fin (4 * n), (2 : ℤ) * ((![2, 2, 1] : Fin 3 → ℕ) (w i) : ℤ) =
          ∑ i : Fin (4 * n), (3 + (OMA.S_oeis_a361190.step (w i)).1) :=
      Finset.sum_congr rfl fun i _ => step_exp_rel (w i)
    rw [hcongr, Finset.sum_add_distrib, hfst]
    simp [Fintype.card_fin]
    ring
  have hsum_n : ∑ i : Fin (4 * n), (![2, 2, 1] : Fin 3 → ℕ) (w i) = 6 * n := by
    have hcast : ((∑ i : Fin (4 * n), (![2, 2, 1] : Fin 3 → ℕ) (w i) : ℕ) : ℤ) =
        ∑ i : Fin (4 * n), ((![2, 2, 1] : Fin 3 → ℕ) (w i) : ℤ) := Nat.cast_sum _ _
    omega
  calc
    (∏ i : Fin (4 * n), (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i))
        = ∏ i : Fin (4 * n), ((2 : ℝ)⁻¹) ^ ((![2, 2, 1] : Fin 3 → ℕ) (w i)) :=
          Finset.prod_congr rfl fun i _ => step_weight_eq_pow (w i)
    _ = ((2 : ℝ)⁻¹) ^ (∑ i : Fin (4 * n), (![2, 2, 1] : Fin 3 → ℕ) (w i)) :=
          Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (![2, 2, 1] : Fin 3 → ℕ) (w i)) ((2 : ℝ)⁻¹)
    _ = 1 / (2 : ℝ) ^ (6 * n) := by
          rw [hsum_n, inv_pow, one_div]

private lemma tilted_sum_eq (n : ℕ) :
    (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
      (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
        (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
      OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
        (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) =
      (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n) := by
  have hcongr :
      (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
        OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
          (fun w => ∏ i, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) (w i)) =
      (Finset.univ.filter (fun w : Fin (4 * n) → Fin 3 =>
        (∀ k ≤ 4 * n, 0 ≤ (OMA.S_oeis_a361190.pos w k).2 ∧
          (OMA.S_oeis_a361190.pos w k).2 ≤ (OMA.S_oeis_a361190.pos w k).1) ∧
        OMA.S_oeis_a361190.pos w (4 * n) = (0, 0))).sum
          (fun _ => 1 / (2 : ℝ) ^ (6 * n)) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact return_word_prod n w (Finset.mem_filter.mp hw).2.2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, OMA.S_oeis_a361190.a]

private lemma pos_succ {L : ℕ} (w : Fin L → Fin 3) {k : ℕ} (hk : k < L) :
    OMA.S_oeis_a361190.pos w (k + 1) =
      OMA.S_oeis_a361190.pos w k + OMA.S_oeis_a361190.step (w ⟨k, hk⟩) := by
  unfold OMA.S_oeis_a361190.pos
  have hsplit : ∀ i : Fin L,
      (if (i : ℕ) < k + 1 then OMA.S_oeis_a361190.step (w i) else 0) =
        (if (i : ℕ) < k then OMA.S_oeis_a361190.step (w i) else 0) +
        (if i = ⟨k, hk⟩ then OMA.S_oeis_a361190.step (w i) else 0) := by
    intro i
    by_cases hik : (i : ℕ) < k
    · have hik1 : (i : ℕ) < k + 1 := by omega
      have hine : i ≠ ⟨k, hk⟩ := fun heq => Nat.ne_of_lt hik (congrArg Fin.val heq)
      simp [hik, hik1, hine]
    · by_cases hieq : (i : ℕ) = k
      · have hi' : i = ⟨k, hk⟩ := Fin.ext hieq
        subst hi'
        simp
      · have hik1 : ¬ (i : ℕ) < k + 1 := by omega
        have hine : i ≠ ⟨k, hk⟩ := fun heq => hieq (congrArg Fin.val heq)
        simp [hik, hik1, hine]
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _)]

private lemma a_pos (n : ℕ) : 0 < OMA.S_oeis_a361190.a n := by
  let w₀ : Fin (4 * n) → Fin 3 := fun i =>
    if (i : ℕ) % 4 = 0 then 0 else if (i : ℕ) % 4 = 1 then 1 else 2
  have hpos : ∀ k ≤ 4 * n, OMA.S_oeis_a361190.pos w₀ k =
      if k % 4 = 0 then (0, 0)
      else if k % 4 = 1 then (1, 1)
      else if k % 4 = 2 then (2, 0)
      else (1, 0) := by
    intro k hk
    induction k with
    | zero =>
      simp [OMA.S_oeis_a361190.pos]
      rfl
    | succ k ih =>
      have hklt : k < 4 * n := by omega
      rw [pos_succ w₀ hklt, ih (by omega)]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · have h1 : (k + 1) % 4 = 1 := by omega
        simp [w₀, h, h1, OMA.S_oeis_a361190.step]
      · have h1 : (k + 1) % 4 = 2 := by omega
        simp [w₀, h, h1, OMA.S_oeis_a361190.step]
      · have h1 : (k + 1) % 4 = 3 := by omega
        simp [w₀, h, h1, OMA.S_oeis_a361190.step]
      · have h1 : (k + 1) % 4 = 0 := by omega
        simp [w₀, h, h1, OMA.S_oeis_a361190.step]
  unfold OMA.S_oeis_a361190.a
  refine Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · intro k hk
    rw [hpos k hk]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [h]
  · rw [hpos (4 * n) le_rfl]
    have h0 : (4 * n) % 4 = 0 := Nat.mul_mod_right 4 n
    simp [h0]

private lemma ratio_telescoping {P : ℕ → ℝ} {α c₁ c₂ : ℝ}
    (hα : 0 ≤ α) (hc₁ : 0 < c₁) (hPpos : ∀ n, 0 < P n)
    (hpinch : ∀ᶠ n : ℕ in atTop, c₁ / (n : ℝ) ^ α ≤ P n ∧ P n ≤ c₂ / (n : ℝ) ^ α)
    (hsum : Summable fun n : ℕ => |P (n + 1) / P n - ((n : ℝ) / ((n : ℝ) + 1)) ^ α|) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => P n * (n : ℝ) ^ α) atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun n => P n * (n : ℝ) ^ α
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hpinch
  let M : ℕ := max N₀ 1
  have hc₂_pos : 0 < c₂ := by
    have hM1 : 1 ≤ M := le_max_right N₀ 1
    have hMP : c₁ / (M : ℝ) ^ α ≤ c₂ / (M : ℝ) ^ α :=
      (hN₀ M (le_max_left N₀ 1)).1.trans (hN₀ M (le_max_left N₀ 1)).2
    have hMpow : 0 < (M : ℝ) ^ α := Real.rpow_pos_of_pos (by exact_mod_cast hM1) α
    exact hc₁.trans_le ((div_le_div_iff_of_pos_right hMpow).mp hMP)
  have hdiff_eq : ∀ n : ℕ, 1 ≤ n →
      u (n + 1) - u n =
        u n * (((n : ℝ) + 1) / (n : ℝ)) ^ α *
          (P (n + 1) / P n - ((n : ℝ) / ((n : ℝ) + 1)) ^ α) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hPn : P n ≠ 0 := (hPpos n).ne'
    have hr1 : (((n : ℝ) + 1) / (n : ℝ)) ^ α = ((n : ℝ) + 1) ^ α / (n : ℝ) ^ α :=
      Real.div_rpow hn1pos.le hnpos.le α
    have hr2 : ((n : ℝ) / ((n : ℝ) + 1)) ^ α = (n : ℝ) ^ α / ((n : ℝ) + 1) ^ α :=
      Real.div_rpow hnpos.le hn1pos.le α
    have hpow_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnpos α).ne'
    have hpow1_ne : ((n : ℝ) + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn1pos α).ne'
    dsimp [u]
    rw [hr1, hr2, Nat.cast_add, Nat.cast_one]
    field_simp [hPn, hpow_ne, hpow1_ne]
  have hnorm_sum : Summable fun k : ℕ => ‖u (k + M + 1) - u (k + M)‖ := by
    have hshift : Summable fun k : ℕ =>
        (c₂ * (2 : ℝ) ^ α) *
          |P (k + M + 1) / P (k + M) - (((k + M : ℕ) : ℝ) / (((k + M : ℕ) : ℝ) + 1)) ^ α| :=
      ((summable_nat_add_iff M).mpr hsum).mul_left (c₂ * (2 : ℝ) ^ α)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hshift
    have hm1 : 1 ≤ k + M := le_trans (le_max_right N₀ 1) (Nat.le_add_left M k)
    have hmN : N₀ ≤ k + M := le_trans (le_max_left N₀ 1) (Nat.le_add_left M k)
    have hpos_m : (0 : ℝ) < (k + M : ℕ) := by exact_mod_cast hm1
    have hpow_pos : 0 < ((k + M : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hpos_m α
    have hu_nonneg : 0 ≤ u (k + M) := mul_nonneg (hPpos (k + M)).le hpow_pos.le
    have hu_le : u (k + M) ≤ c₂ := by
      dsimp [u]
      exact (le_div_iff₀ hpow_pos).mp (hN₀ (k + M) hmN).2
    have hrat_le : ((((k + M : ℕ) : ℝ) + 1) / ((k + M : ℕ) : ℝ)) ^ α ≤ (2 : ℝ) ^ α := by
      refine Real.rpow_le_rpow (by positivity) ?_ hα
      rw [div_le_iff₀ hpos_m]
      have : (1 : ℝ) ≤ (k + M : ℕ) := by exact_mod_cast hm1
      linarith
    have hrat_nonneg : 0 ≤ ((((k + M : ℕ) : ℝ) + 1) / ((k + M : ℕ) : ℝ)) ^ α := by positivity
    rw [Real.norm_eq_abs, show k + M + 1 = (k + M) + 1 from rfl, hdiff_eq (k + M) hm1,
      abs_mul, abs_mul, abs_of_nonneg hu_nonneg, abs_of_nonneg hrat_nonneg]
    have hprod_le : u (k + M) * ((((k + M : ℕ) : ℝ) + 1) / ((k + M : ℕ) : ℝ)) ^ α ≤
        c₂ * (2 : ℝ) ^ α :=
      mul_le_mul hu_le hrat_le hrat_nonneg hc₂_pos.le
    exact mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  have hsum_diff : Summable fun k : ℕ => u (k + M + 1) - u (k + M) :=
    hnorm_sum.of_norm
  have htele : ∀ K : ℕ, u (K + M) = u M + ∑ k ∈ Finset.range K, (u (k + M + 1) - u (k + M)) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, show K + 1 + M = K + M + 1 by omega, ih]
      ring
  have htend_shift : Tendsto (fun K : ℕ => u (K + M)) atTop
      (𝓝 (u M + ∑' k : ℕ, (u (k + M + 1) - u (k + M)))) :=
    (tendsto_const_nhds.add hsum_diff.hasSum.tendsto_sum_nat).congr fun K => (htele K).symm
  have htend : Tendsto u atTop (𝓝 (u M + ∑' k : ℕ, (u (k + M + 1) - u (k + M)))) :=
    (tendsto_add_atTop_iff_nat M).mp htend_shift
  refine ⟨u M + ∑' k : ℕ, (u (k + M + 1) - u (k + M)), ?_, htend⟩
  have hlow_ev : ∀ᶠ n : ℕ in atTop, c₁ ≤ u n := by
    filter_upwards [hpinch, eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hpow_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hnpos α
    dsimp [u]
    exact (div_le_iff₀ hpow_pos).mp hn.1
  exact hc₁.trans_le (ge_of_tendsto htend hlow_ev)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361190.main := by
  intro h1 h2
  let α : ℝ := 1 + Real.pi / Real.arctan (Real.sqrt 2)
  have hα : 0 ≤ α := by
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have harctan : 0 < Real.arctan (Real.sqrt 2) := Real.arctan_pos.mpr hsqrt
    have hdiv : 0 ≤ Real.pi / Real.arctan (Real.sqrt 2) := div_nonneg Real.pi_pos.le harctan.le
    dsimp [α]
    linarith
  have hPpos : ∀ n : ℕ, 0 < (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n) := by
    intro n
    have ha : (0 : ℝ) < OMA.S_oeis_a361190.a n := by exact_mod_cast a_pos n
    positivity
  obtain ⟨c₁, c₂, hc₁, hpinch_raw⟩ := h1
  have hpinch : ∀ᶠ n : ℕ in atTop,
      c₁ / (n : ℝ) ^ α ≤ (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n) ∧
      (OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n) ≤ c₂ / (n : ℝ) ^ α := by
    filter_upwards [hpinch_raw] with n hn
    simpa only [tilted_sum_eq] using hn
  have hsum : Summable fun n : ℕ =>
      |((OMA.S_oeis_a361190.a (n + 1) : ℝ) / (2 : ℝ) ^ (6 * (n + 1))) /
        ((OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n)) -
        ((n : ℝ) / ((n : ℝ) + 1)) ^ α| := by
    unfold H2 at h2
    simpa only [tilted_sum_eq] using h2
  obtain ⟨c, hcpos, htend⟩ := ratio_telescoping hα hc₁ hPpos hpinch hsum
  refine ⟨c, ?_⟩
  have heq_u : IsEquivalent atTop
      (fun n : ℕ => ((OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n)) * (n : ℝ) ^ α)
      (fun _ : ℕ => c) := by
    rw [IsEquivalent, isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun _ h => absurd h hcpos.ne')]
    have hsub := (htend.sub (tendsto_const_nhds (x := c))).div_const c
    simpa [sub_self, zero_div] using hsub
  have hmul := heq_u.mul (IsEquivalent.refl (l := atTop)
    (u := fun n : ℕ => (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ α))
  have hL : (((fun n : ℕ => ((OMA.S_oeis_a361190.a n : ℝ) / (2 : ℝ) ^ (6 * n)) * (n : ℝ) ^ α) *
      fun n : ℕ => (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ α)) =ᶠ[atTop]
      fun n : ℕ => (OMA.S_oeis_a361190.a n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.mul_apply]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow_ne : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hnpos α).ne'
    have h2_ne : (2 : ℝ) ^ (6 * n) ≠ 0 := pow_ne_zero (6 * n) two_ne_zero
    field_simp [hpow_ne, h2_ne]
  have hR : (((fun _ : ℕ => c) * fun n : ℕ => (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ α)) =ᶠ[atTop]
      fun n : ℕ => c * (2 : ℝ) ^ (6 * n) / (n : ℝ) ^ α := by
    filter_upwards with n
    simp only [Pi.mul_apply, mul_div_assoc]
  exact (hmul.congr_left hL).congr_right hR

end OMA.R_oeis_a361190_R3
