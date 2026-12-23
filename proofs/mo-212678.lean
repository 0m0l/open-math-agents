import OMAStatements.S_mo_212678
import Mathlib

/-!
# Proof of MathOverflow 212678: Theta-difference and eta-product identity

We prove for every `q : ℂ` with `‖q‖ < 1`:
$$(\Theta_{1,0,27}(q) - \Theta_{4,2,7}(q)) / 2 = q \prod_{m=1}^{\infty} (1 - q^{6m})(1 - q^{18m}).$$

1. For any `x : ℂ` with `‖x‖ < 1`, we instantiate `Pentagonal.tprod_one_sub_pow` to obtain
   Euler's pentagonal number theorem:
   $$\prod_{m=0}^{\infty} (1 - x^{m+1}) = \sum_{a \in \mathbb{Z}} (-1)^a x^{a(3a-1)/2}.$$
2. Applying this to `x = q^6` and `x = q^{18}`, multiplying the two absolutely convergent series,
   and multiplying by `q` yields
   $$q \prod_{m=1}^{\infty} (1 - q^{6m})(1 - q^{18m})
     = \sum_{(a,b) \in \mathbb{Z}^2} (-1)^{a+b} q^{9a^2 - 3a + 27b^2 - 9b + 1}.$$
3. Partitioning `ℤ × ℤ` into three parts for `Q₁(x, y) = x² + 27y²` (`¬3∣x ∧ x≢y`, `¬3∣x ∧ x≡y`,
   `3∣x`) and three parts for `Q₂(x, y) = 4x² + 2xy + 7y²` (`¬3∣(x+y) ∧ Odd y`, `¬3∣(x+y) ∧ Even y`,
   `3∣(x+y)`), explicit `ℤ × ℤ` bijections match the second and third parts identically and identify
   the first parts with twice the even-parity and odd-parity halves of the pentagonal double sum.
-/

namespace OMA.P_mo_212678

open Filter Topology

private def Q1 (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 27 * p.2 ^ 2
private def Q2 (p : ℤ × ℤ) : ℤ := 4 * p.1 ^ 2 + 2 * p.1 * p.2 + 7 * p.2 ^ 2
private def P (p : ℤ × ℤ) : ℤ := 9 * p.1 ^ 2 - 3 * p.1 + 27 * p.2 ^ 2 - 9 * p.2 + 1

private def A1 : Set (ℤ × ℤ) := {p | p.1 % 3 ≠ 0 ∧ p.1 % 2 ≠ p.2 % 2}
private def A2 : Set (ℤ × ℤ) := {p | p.1 % 3 ≠ 0 ∧ p.1 % 2 = p.2 % 2}
private def A34 : Set (ℤ × ℤ) := {p | p.1 % 3 = 0}
private def B1 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 3 ≠ 0 ∧ p.2 % 2 ≠ 0}
private def B2 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 3 ≠ 0 ∧ p.2 % 2 = 0}
private def B34 : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 3 = 0}
private def Eset : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 2 = 0}
private def Oset : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 2 ≠ 0}

private lemma summable_norm_zpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℤ × ℤ ↦ r ^ (p.1.natAbs + p.2.natAbs)) := by
  have hs1 : Summable (fun n : ℤ ↦ r ^ n.natAbs) :=
    Summable.of_nat_of_neg
      (by simpa using summable_geometric_of_lt_one hr0 hr1)
      (by simpa using summable_geometric_of_lt_one hr0 hr1)
  have h := hs1.mul_of_nonneg hs1 (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  convert h using 1
  ext p
  rw [pow_add]

private lemma summable_of_quad_bound {q : ℂ} (hq : ‖q‖ < 1) {f : ℤ × ℤ → ℤ}
    (hf : ∀ p, (p.1.natAbs + p.2.natAbs : ℤ) ≤ f p) :
    Summable (fun p : ℤ × ℤ ↦ q ^ f p) := by
  refine Summable.of_norm_bounded (summable_norm_zpow_natAbs (norm_nonneg q) hq) fun p ↦ ?_
  have hnn : 0 ≤ f p := le_trans (by positivity) (hf p)
  rw [norm_zpow]
  by_cases h0 : ‖q‖ = 0
  · rw [h0]
    have hpos : (p.1.natAbs + p.2.natAbs : ℤ) ≤ f p := hf p
    by_cases hp : p = (0, 0)
    · subst hp
      simp only [Int.natAbs_zero, add_zero, Nat.cast_zero] at *
      by_cases hf0 : f (0, 0) = 0
      · simp [hf0]
      · have : 0 < f (0, 0) := lt_of_le_of_ne hnn (Ne.symm hf0)
        rw [zero_zpow _ (ne_of_gt this)]
        simp
    · have hne : 0 < p.1.natAbs + p.2.natAbs := by
        by_contra h
        have h1 : p.1 = 0 := by omega
        have h2 : p.2 = 0 := by omega
        exact hp (Prod.ext h1 h2)
      have hfpos : f p ≠ 0 := by omega
      rw [zero_zpow _ hfpos, zero_pow (by omega)]
  · have hp : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm h0)
    calc ‖q‖ ^ f p ≤ ‖q‖ ^ ((p.1.natAbs + p.2.natAbs : ℕ) : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ hp (le_of_lt hq) (by exact_mod_cast hf p)
      _ = ‖q‖ ^ (p.1.natAbs + p.2.natAbs) := zpow_natCast _ _

private lemma natAbs_le_sq (a : ℤ) : (a.natAbs : ℤ) ≤ a ^ 2 := by
  rcases le_or_gt a 0 with h | h
  · have ha : (a.natAbs : ℤ) = -a := by omega
    rw [ha]; nlinarith
  · have ha : (a.natAbs : ℤ) = a := by omega
    rw [ha]; nlinarith

private lemma summable_Q1 {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun p ↦ q ^ Q1 p) := by
  refine summable_of_quad_bound hq fun p ↦ ?_
  dsimp [Q1]; linarith [natAbs_le_sq p.1, natAbs_le_sq p.2, sq_nonneg p.2]

private lemma summable_Q2 {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun p ↦ q ^ Q2 p) := by
  refine summable_of_quad_bound hq fun p ↦ ?_
  dsimp [Q2]; nlinarith [natAbs_le_sq p.1, natAbs_le_sq p.2, sq_nonneg (p.1 + p.2)]

private lemma summable_P {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun p ↦ q ^ P p) := by
  refine summable_of_quad_bound hq fun p ↦ ?_
  dsimp [P]
  have h1 : (p.1.natAbs : ℤ) ≤ 9 * p.1 ^ 2 - 3 * p.1 := by
    rcases le_or_gt p.1 0 with h | h
    · have : (p.1.natAbs : ℤ) = -p.1 := by omega
      rw [this]; nlinarith
    · have : (p.1.natAbs : ℤ) = p.1 := by omega
      rw [this]; nlinarith
  have h2 : (p.2.natAbs : ℤ) ≤ 27 * p.2 ^ 2 - 9 * p.2 := by
    rcases le_or_gt p.2 0 with h | h
    · have : (p.2.natAbs : ℤ) = -p.2 := by omega
      rw [this]; nlinarith
    · have : (p.2.natAbs : ℤ) = p.2 := by omega
      rw [this]; nlinarith
  linarith

private lemma norm_prod_one_sub_pow_le {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤ Real.exp (‖x‖ / (1 - ‖x‖)) := by
  have hle : ∀ i, ‖1 - x ^ (k + i + 1)‖ ≤ Real.exp (‖x‖ ^ (i + 1)) := fun i ↦ by
    calc ‖1 - x ^ (k + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (k + i + 1)‖ := norm_sub_le _ _
      _ = 1 + ‖x‖ ^ (k + i + 1) := by simp
      _ ≤ 1 + ‖x‖ ^ (i + 1) :=
          add_le_add_right (pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) (by omega)) 1
      _ ≤ Real.exp (‖x‖ ^ (i + 1)) := by linarith [Real.add_one_le_exp (‖x‖ ^ (i + 1))]
  calc ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖
      = ∏ i ∈ Finset.range (n + 1), ‖1 - x ^ (k + i + 1)‖ := norm_prod _ _
    _ ≤ ∏ i ∈ Finset.range (n + 1), Real.exp (‖x‖ ^ (i + 1)) :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hle i)
    _ = Real.exp (∑ i ∈ Finset.range (n + 1), ‖x‖ ^ (i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' i : ℕ, ‖x‖ ^ (i + 1)) := by
        apply Real.exp_le_exp.mpr
        have hs : Summable (fun i : ℕ ↦ ‖x‖ ^ (i + 1)) :=
          (summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective Nat.succ_injective
        exact hs.sum_le_tsum _ (fun i _ ↦ pow_nonneg (norm_nonneg x) _)
    _ = Real.exp (‖x‖ / (1 - ‖x‖)) := by
        congr 1
        have h1 : (fun i : ℕ ↦ ‖x‖ ^ (i + 1)) = fun i ↦ ‖x‖ * ‖x‖ ^ i := by
          ext i; rw [pow_succ']
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg x) hx, div_eq_mul_inv]

private lemma multipliable_one_sub_pow {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    Multipliable (fun n : ℕ ↦ 1 - x ^ (n + k + 1)) := by
  have hs : Summable (fun n : ℕ ↦ ‖-(x ^ (n + k + 1))‖) := by
    have : (fun n : ℕ ↦ ‖-(x ^ (n + k + 1))‖) = fun n ↦ ‖x‖ ^ (k + 1) * ‖x‖ ^ n := by
      ext n; simp [pow_add]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left _
  have := multipliable_one_add_of_summable hs
  simpa [sub_eq_add_neg] using this

private lemma pentagonal_le_self (k : ℕ) : k ≤ pentagonal (-(k : ℤ)) := by
  have h := two_mul_natCast_pentagonal_neg (k : ℤ)
  have : 2 * (k : ℤ) ≤ 2 * (pentagonal (-(k : ℤ)) : ℤ) := by rw [h]; nlinarith
  omega

private lemma pentagonal_succ_le_self (k : ℕ) : k + 1 ≤ pentagonal ((k : ℤ) + 1) := by
  have h := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have : 2 * ((k : ℤ) + 1) ≤ 2 * (pentagonal ((k : ℤ) + 1) : ℤ) := by rw [h]; nlinarith
  omega

private lemma negOnePow_nat_eq (k : ℕ) : (((k : ℤ).negOnePow : ℤˣ) : ℂ) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, Int.cast_mul, ih]
    simp [pow_succ]

private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := match s with
    | Sum.inl k => -(k : ℤ)
    | Sum.inr k => (k : ℤ) + 1
  invFun a := if a ≤ 0 then Sum.inl (-a).toNat else Sum.inr (a - 1).toNat
  left_inv s := by rcases s with k | k <;> simp
  right_inv a := by dsimp only; split_ifs <;> dsimp only <;> omega

private lemma tsum_pentagonal_nat_eq_int {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ k * (x ^ pentagonal (-(k : ℤ)) - x ^ pentagonal ((k : ℤ) + 1))) =
      ∑' a : ℤ, ((a.negOnePow : ℤˣ) : ℂ) * x ^ pentagonal a := by
  let f : ℤ → ℂ := fun a ↦ ((a.negOnePow : ℤˣ) : ℂ) * x ^ pentagonal a
  have h1s : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ k * x ^ pentagonal (-(k : ℤ))) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) fun k ↦ ?_
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) (pentagonal_le_self k)
  have h2s : Summable (fun k : ℕ ↦ -((-1 : ℂ) ^ k * x ^ pentagonal ((k : ℤ) + 1))) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) fun k ↦ ?_
    simp only [norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul]
    exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx)
      (le_trans (Nat.le_succ k) (pentagonal_succ_le_self k))
  have hl : ∀ k : ℕ, f (natSumEquivInt (Sum.inl k)) =
      (-1 : ℂ) ^ k * x ^ pentagonal (-(k : ℤ)) := fun k ↦ by
    change (((-(k : ℤ)).negOnePow : ℤˣ) : ℂ) * x ^ pentagonal (-(k : ℤ)) = _
    rw [Int.negOnePow_neg, negOnePow_nat_eq]
  have hr : ∀ k : ℕ, f (natSumEquivInt (Sum.inr k)) =
      -((-1 : ℂ) ^ k * x ^ pentagonal ((k : ℤ) + 1)) := fun k ↦ by
    change ((((k : ℤ) + 1).negOnePow : ℤˣ) : ℂ) * x ^ pentagonal ((k : ℤ) + 1) = _
    rw [Int.negOnePow_add, Units.val_mul, Int.cast_mul, negOnePow_nat_eq]
    simp
  have hsum_inl : HasSum (fun k : ℕ ↦ f (natSumEquivInt (Sum.inl k)))
      (∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (-(k : ℤ))) :=
    (tsum_congr hl).symm ▸ (h1s.congr fun k ↦ (hl k).symm).hasSum
  have hsum_inr : HasSum (fun k : ℕ ↦ f (natSumEquivInt (Sum.inr k)))
      (∑' k : ℕ, -((-1 : ℂ) ^ k * x ^ pentagonal ((k : ℤ) + 1))) :=
    (tsum_congr hr).symm ▸ (h2s.congr fun k ↦ (hr k).symm).hasSum
  have hsum_s : HasSum (fun s : ℕ ⊕ ℕ ↦ f (natSumEquivInt s))
      ((∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (-(k : ℤ))) +
       (∑' k : ℕ, -((-1 : ℂ) ^ k * x ^ pentagonal ((k : ℤ) + 1)))) :=
    HasSum.sum hsum_inl hsum_inr
  have hsum_int : HasSum f
      ((∑' k : ℕ, (-1 : ℂ) ^ k * x ^ pentagonal (-(k : ℤ))) +
       (∑' k : ℕ, -((-1 : ℂ) ^ k * x ^ pentagonal ((k : ℤ) + 1)))) :=
    (Equiv.hasSum_iff natSumEquivInt).mp hsum_s
  rw [hsum_int.tsum_eq, ← Summable.tsum_add h1s h2s]
  congr 1; ext k; ring

private lemma tprod_one_sub_pow_complex {x : ℂ} (hx : ‖x‖ < 1) :
    ∏' n : ℕ, (1 - x ^ (n + 1)) =
      ∑' a : ℤ, ((a.negOnePow : ℤˣ) : ℂ) * x ^ pentagonal a := by
  set C : ℝ := Real.exp (‖x‖ / (1 - ‖x‖))
  have hnil : IsTopologicallyNilpotent x := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  have hterm : ∀ k n, ‖x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      C * ‖x‖ ^ n := fun k n ↦ by
    rw [norm_mul, norm_pow, mul_comm C]
    refine mul_le_mul ?_ (norm_prod_one_sub_pow_le hx k n) (norm_nonneg _)
      (pow_nonneg (norm_nonneg x) _)
    exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx)
      (Nat.le_mul_of_pos_left n (Nat.succ_pos k))
  have hsum : ∀ k, Summable
      (fun n ↦ x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))) := fun k ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C)
      (hterm k)
  have hlhs : ∀ k, Multipliable (fun n ↦ 1 - x ^ (n + k + 1)) := multipliable_one_sub_pow hx
  have hrhs_norm : Summable (fun k : ℕ ↦ 2 * ‖x‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left 2
  have hrhs : Summable (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1))) := by
    refine Summable.of_norm_bounded hrhs_norm fun k ↦ ?_
    calc ‖(-1 : ℂ) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1))‖
        = ‖x ^ pentagonal (-k) - x ^ pentagonal (k + 1)‖ := by simp
      _ ≤ ‖x ^ pentagonal (-k)‖ + ‖x ^ pentagonal (k + 1)‖ := norm_sub_le _ _
      _ = ‖x‖ ^ pentagonal (-k) + ‖x‖ ^ pentagonal (k + 1) := by simp
      _ ≤ ‖x‖ ^ k + ‖x‖ ^ k :=
          add_le_add
            (pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) (pentagonal_le_self k))
            (pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx)
              (le_trans (Nat.le_succ k) (pentagonal_succ_le_self k)))
      _ = 2 * ‖x‖ ^ k := by ring
  have htail : Tendsto (fun k ↦ (-1) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' (n : ℕ), x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1)))
      atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖(-1 : ℂ) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
        ∑' (n : ℕ), x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
        ‖x‖ ^ k * (C * (1 - ‖x‖)⁻¹) := fun k ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg (norm_nonneg x) _)
      · have hk : k ≤ (k + 1) * (3 * k + 4) / 2 := by
          have : 2 * k ≤ (k + 1) * (3 * k + 4) := by nlinarith
          omega
        exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) hk
      · calc ‖∑' (n : ℕ), x ^ ((k + 1) * n) *
              ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖
            ≤ ∑' (n : ℕ), ‖x ^ ((k + 1) * n) *
              ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ :=
              norm_tsum_le_tsum_norm (hsum k).norm
          _ ≤ ∑' (n : ℕ), C * ‖x‖ ^ n :=
              (hsum k).norm.tsum_le_tsum (hterm k)
                ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C)
          _ = C * (1 - ‖x‖)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg x) hx]
    refine squeeze_zero_norm hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx).mul_const
      (C * (1 - ‖x‖)⁻¹)
  exact (Pentagonal.tprod_one_sub_pow hnil hsum hlhs hrhs htail).trans
    (tsum_pentagonal_nat_eq_int hx)

private lemma summable_negOnePow_pow {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun a : ℤ ↦ ‖((a.negOnePow : ℤˣ) : ℂ) * x ^ pentagonal a‖) := by
  have hs : Summable (fun a : ℤ ↦ ‖x‖ ^ a.natAbs) :=
    Summable.of_nat_of_neg
      (by simpa using summable_geometric_of_lt_one (norm_nonneg x) hx)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg x) hx)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hs
  simp only [Int.coe_negOnePow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have ha : a.natAbs ≤ pentagonal a := by
    rcases Int.eq_nat_or_neg a with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · simp
      · rw [Nat.cast_succ]
        have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
        rw [this]; exact pentagonal_succ_le_self k
    · rw [Int.natAbs_neg, Int.natAbs_natCast]; exact pentagonal_le_self k
  exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) ha

private lemma tsum_part2 {α : Type*} {s t : Set α} (hU : s ∪ t = Set.univ)
    (hd : Disjoint s t) {f : α → ℂ} (hf : Summable f) :
    (∑' p : α, f p) = (∑' p : s, f p.1) + (∑' p : t, f p.1) := by
  have h1 := hf.tsum_subtype_add_tsum_subtype_compl s
  have ht : t = sᶜ := by
    ext x
    constructor
    · intro hx hxs; exact Set.disjoint_left.mp hd hxs hx
    · intro hx
      have := Set.ext_iff.mp hU x
      simp only [Set.mem_union, Set.mem_univ, iff_true] at this
      exact this.resolve_left hx
  rw [← ht] at h1
  exact h1.symm

private lemma tsum_part3 {α : Type*} {s1 s2 s3 : Set α}
    (h12 : Disjoint s1 s2) (h13 : Disjoint s1 s3) (h23 : Disjoint s2 s3)
    (hU : ∀ x, x ∈ s1 ∨ x ∈ s2 ∨ x ∈ s3)
    {f : α → ℂ} (hf : Summable f) :
    (∑' p : α, f p) = (∑' p : s1, f p.1) + (∑' p : s2, f p.1) + (∑' p : s3, f p.1) := by
  classical
  have hA : (∑' p : α, f p) = (∑' p : s3, f p.1) + (∑' p : (s3ᶜ : Set α), f p.1) :=
    (hf.tsum_subtype_add_tsum_subtype_compl s3).symm
  have hB : (∑' p : (s3ᶜ : Set α), f p.1) = (∑' p : s1, f p.1) + (∑' p : s2, f p.1) := by
    let e : (s1 ⊕ s2) ≃ (s3ᶜ : Set α) :=
      { toFun := fun s ↦ match s with
          | Sum.inl ⟨x, hx⟩ => ⟨x, fun h3 ↦ Set.disjoint_left.mp h13 hx h3⟩
          | Sum.inr ⟨x, hx⟩ => ⟨x, fun h3 ↦ Set.disjoint_left.mp h23 hx h3⟩
        invFun := fun ⟨x, hx⟩ ↦
          if h1 : x ∈ s1 then Sum.inl ⟨x, h1⟩
          else Sum.inr ⟨x, ((hU x).resolve_left h1).resolve_right hx⟩
        left_inv := fun s ↦ by
          rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
          · simp [hx]
          · have : x ∉ s1 := fun h1 ↦ Set.disjoint_left.mp h12 h1 hx
            simp [this]
        right_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only; split_ifs <;> rfl }
    have hs1 : Summable (fun p : s1 ↦ f p.1) := hf.subtype s1
    have hs2 : Summable (fun p : s2 ↦ f p.1) := hf.subtype s2
    rw [← Equiv.tsum_eq e (fun p : (s3ᶜ : Set α) ↦ f p.1)]
    exact Summable.tsum_sum hs1 hs2
  rw [hA, hB]; ring

private lemma part_Q1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p, q ^ Q1 p) =
      (∑' p : A1, q ^ Q1 p.1) + (∑' p : A2, q ^ Q1 p.1) + (∑' p : A34, q ^ Q1 p.1) := by
  refine tsum_part3 ?_ ?_ ?_ ?_ (summable_Q1 hq)
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2; exact h1.2 h2.2
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h3; exact h1.1 h3
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h2 h3; exact h2.1 h3
  · rintro ⟨x, y⟩; simp only [A1, A2, A34, Set.mem_ofPred_eq]; omega

private lemma part_Q2 {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p, q ^ Q2 p) =
      (∑' p : B1, q ^ Q2 p.1) + (∑' p : B2, q ^ Q2 p.1) + (∑' p : B34, q ^ Q2 p.1) := by
  refine tsum_part3 ?_ ?_ ?_ ?_ (summable_Q2 hq)
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2; exact h1.2 h2.2
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h3; exact h1.1 h3
  · rw [Set.disjoint_left]; rintro ⟨x, y⟩ h2 h3; exact h2.1 h3
  · rintro ⟨x, y⟩; simp only [B1, B2, B34, Set.mem_ofPred_eq]; omega

private lemma part_P {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℤ × ℤ, (((p.1 + p.2).negOnePow : ℤˣ) : ℂ) * q ^ P p) =
      (∑' p : Eset, q ^ P p.1) - (∑' p : Oset, q ^ P p.1) := by
  have hPss : Summable (fun p : ℤ × ℤ ↦ (((p.1 + p.2).negOnePow : ℤˣ) : ℂ) * q ^ P p) :=
    Summable.of_norm_bounded (summable_P hq).norm fun p ↦ by simp [Int.coe_negOnePow]
  have hU : Eset ∪ Oset = Set.univ := by
    ext ⟨x, y⟩; simp only [Eset, Oset, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  have hD : Disjoint Eset Oset := by rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2; exact h2 h1
  rw [tsum_part2 hU hD hPss]
  have hE : (∑' p : Eset, (((p.1.1 + p.1.2).negOnePow : ℤˣ) : ℂ) * q ^ P p.1) =
      ∑' p : Eset, q ^ P p.1 := by
    congr 1; ext ⟨p, hp⟩
    dsimp only [Eset, Set.mem_ofPred_eq] at hp
    have hev : Even (p.1 + p.2) := Int.even_iff.mpr hp
    rcases hev with ⟨r, hr⟩
    rw [hr, Int.negOnePow_add, Int.units_mul_self]; simp
  have hO : (∑' p : Oset, (((p.1.1 + p.1.2).negOnePow : ℤˣ) : ℂ) * q ^ P p.1) =
      -∑' p : Oset, q ^ P p.1 := by
    rw [← tsum_neg]; congr 1; ext ⟨p, hp⟩
    dsimp only [Oset, Set.mem_ofPred_eq] at hp
    have hod : Odd (p.1 + p.2) := Int.odd_iff.mpr (by omega)
    rcases hod with ⟨r, hr⟩
    rw [hr, Int.negOnePow_add, show 2 * r = r + r by ring, Int.negOnePow_add, Int.units_mul_self]
    simp
  rw [hE, hO, sub_eq_add_neg]

private lemma eq_A2_B2 (q : ℂ) : (∑' p : A2, q ^ Q1 p.1) = (∑' p : B2, q ^ Q2 p.1) := by
  let e : A2 ≃ B2 :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
        ⟨((x - y) / 2, 2 * y), by dsimp only [A2, B2, Set.mem_ofPred_eq] at h ⊢; constructor <;> omega⟩
      invFun := fun ⟨⟨r, s⟩, h⟩ ↦
        ⟨(2 * r + s / 2, s / 2), by dsimp only [A2, B2, Set.mem_ofPred_eq] at h ⊢; constructor <;> omega⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        dsimp only [A2, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega
      right_inv := fun ⟨⟨r, s⟩, h⟩ ↦ by
        dsimp only [B2, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega }
  rw [← Equiv.tsum_eq e (fun p : B2 ↦ q ^ Q2 p.1)]
  congr 1; ext ⟨⟨x, y⟩, h⟩
  dsimp only [A2, Set.mem_ofPred_eq] at h
  dsimp only [e, Equiv.coe_fn_mk, Q1, Q2]
  congr 1
  set u := (x - y) / 2
  have hx : x = 2 * u + y := by omega
  rw [hx]; ring

private lemma eq_A34_B34 (q : ℂ) : (∑' p : A34, q ^ Q1 p.1) = (∑' p : B34, q ^ Q2 p.1) := by
  let e : A34 ≃ B34 :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
        ⟨(-(x / 3) - 2 * y, x / 3 - y), by dsimp only [A34, B34, Set.mem_ofPred_eq] at h ⊢; omega⟩
      invFun := fun ⟨⟨r, s⟩, h⟩ ↦
        ⟨(2 * s - r, -(r + s) / 3), by dsimp only [A34, B34, Set.mem_ofPred_eq] at h ⊢; omega⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        dsimp only [A34, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega
      right_inv := fun ⟨⟨r, s⟩, h⟩ ↦ by
        dsimp only [B34, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega }
  rw [← Equiv.tsum_eq e (fun p : B34 ↦ q ^ Q2 p.1)]
  congr 1; ext ⟨⟨x, y⟩, h⟩
  dsimp only [A34, Set.mem_ofPred_eq] at h
  dsimp only [e, Equiv.coe_fn_mk, Q1, Q2]
  congr 1
  set u := x / 3
  have hx : x = 3 * u := by omega
  rw [hx]; ring

private lemma eq_A1_E {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : A1, q ^ Q1 p.1) = 2 * ∑' p : Eset, q ^ P p.1 := by
  let A1a : Set (ℤ × ℤ) := {p | p.1 % 3 = 2 ∧ p.1 % 2 ≠ p.2 % 2}
  let A1b : Set (ℤ × ℤ) := {p | p.1 % 3 = 1 ∧ p.1 % 2 ≠ p.2 % 2}
  have hQ1s := summable_Q1 hq
  have hsplit : (∑' p : A1, q ^ Q1 p.1) =
      (∑' p : A1a, q ^ Q1 p.1) + (∑' p : A1b, q ^ Q1 p.1) := by
    let e : (A1a ⊕ A1b) ≃ A1 :=
      { toFun := fun s ↦ match s with
          | Sum.inl ⟨p, hp⟩ => ⟨p, by dsimp only [A1a, A1, Set.mem_ofPred_eq] at hp ⊢; omega⟩
          | Sum.inr ⟨p, hp⟩ => ⟨p, by dsimp only [A1b, A1, Set.mem_ofPred_eq] at hp ⊢; omega⟩
        invFun := fun ⟨p, hp⟩ ↦
          if h2 : p.1 % 3 = 2 then Sum.inl ⟨p, h2, hp.2⟩
          else Sum.inr ⟨p, by dsimp only [A1, Set.mem_ofPred_eq] at hp; omega, hp.2⟩
        left_inv := fun s ↦ by
          rcases s with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
          · simp [h1]
          · have : p.1 % 3 ≠ 2 := by omega
            simp [this]
        right_inv := fun ⟨p, hp⟩ ↦ by dsimp only; split_ifs <;> rfl }
    rw [← Equiv.tsum_eq e (fun p : A1 ↦ q ^ Q1 p.1)]
    exact Summable.tsum_sum (hQ1s.subtype A1a) (hQ1s.subtype A1b)
  have hsym : (∑' p : A1b, q ^ Q1 p.1) = ∑' p : A1a, q ^ Q1 p.1 := by
    let e : A1b ≃ A1a :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(-x, -y), by dsimp only [A1a, A1b, Set.mem_ofPred_eq] at h ⊢; omega⟩
        invFun := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(-x, -y), by dsimp only [A1a, A1b, Set.mem_ofPred_eq] at h ⊢; omega⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> dsimp only <;> omega }
    rw [← Equiv.tsum_eq e (fun p : A1a ↦ q ^ Q1 p.1)]
    congr 1; ext ⟨⟨x, y⟩, _⟩
    dsimp only [e, Equiv.coe_fn_mk, Q1]; congr 1; ring
  have hE_eq : (∑' p : Eset, q ^ P p.1) = ∑' p : A1a, q ^ Q1 p.1 := by
    let e : Eset ≃ A1a :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ ↦
          ⟨((3 * a + 9 * b - 2) / 2, (a - b) / 2), by
            dsimp only [Eset, A1a, Set.mem_ofPred_eq] at h ⊢; omega⟩
        invFun := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨((x + 3 * y + 1) / 6 + y, (x + 3 * y + 1) / 6 - y), by
            dsimp only [Eset, A1a, Set.mem_ofPred_eq] at h ⊢; omega⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
          dsimp only [Eset, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
          dsimp only [A1a, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega }
    rw [← Equiv.tsum_eq e (fun p : A1a ↦ q ^ Q1 p.1)]
    congr 1; ext ⟨⟨a, b⟩, h⟩
    dsimp only [Eset, Set.mem_ofPred_eq] at h
    dsimp only [e, Equiv.coe_fn_mk, Q1, P]
    congr 1
    set u := (3 * a + 9 * b - 2) / 2
    set v := (a - b) / 2
    have h1 : 2 * u = 3 * a + 9 * b - 2 := by omega
    have h2 : 2 * v = a - b := by omega
    have h4 : 4 * (u ^ 2 + 27 * v ^ 2) = 4 * (9 * a ^ 2 - 3 * a + 27 * b ^ 2 - 9 * b + 1) := by
      rw [show 4 * (u ^ 2 + 27 * v ^ 2) = (2 * u) ^ 2 + 27 * (2 * v) ^ 2 by ring, h1, h2]
      ring
    linarith
  rw [hsplit, hsym, hE_eq]; ring

private lemma eq_B1_O {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : B1, q ^ Q2 p.1) = 2 * ∑' p : Oset, q ^ P p.1 := by
  let B1a : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 3 = 1 ∧ p.2 % 2 ≠ 0}
  let B1b : Set (ℤ × ℤ) := {p | (p.1 + p.2) % 3 = 2 ∧ p.2 % 2 ≠ 0}
  have hQ2s := summable_Q2 hq
  have hsplit : (∑' p : B1, q ^ Q2 p.1) =
      (∑' p : B1a, q ^ Q2 p.1) + (∑' p : B1b, q ^ Q2 p.1) := by
    let e : (B1a ⊕ B1b) ≃ B1 :=
      { toFun := fun s ↦ match s with
          | Sum.inl ⟨p, hp⟩ => ⟨p, by dsimp only [B1a, B1, Set.mem_ofPred_eq] at hp ⊢; omega⟩
          | Sum.inr ⟨p, hp⟩ => ⟨p, by dsimp only [B1b, B1, Set.mem_ofPred_eq] at hp ⊢; omega⟩
        invFun := fun ⟨p, hp⟩ ↦
          if h1 : (p.1 + p.2) % 3 = 1 then Sum.inl ⟨p, h1, hp.2⟩
          else Sum.inr ⟨p, by dsimp only [B1, Set.mem_ofPred_eq] at hp; omega, hp.2⟩
        left_inv := fun s ↦ by
          rcases s with ⟨p, h1, h2⟩ | ⟨p, h1, h2⟩
          · simp [h1]
          · have : (p.1 + p.2) % 3 ≠ 1 := by omega
            simp [this]
        right_inv := fun ⟨p, hp⟩ ↦ by dsimp only; split_ifs <;> rfl }
    rw [← Equiv.tsum_eq e (fun p : B1 ↦ q ^ Q2 p.1)]
    exact Summable.tsum_sum (hQ2s.subtype B1a) (hQ2s.subtype B1b)
  have hsym : (∑' p : B1b, q ^ Q2 p.1) = ∑' p : B1a, q ^ Q2 p.1 := by
    let e : B1b ≃ B1a :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(-x, -y), by dsimp only [B1a, B1b, Set.mem_ofPred_eq] at h ⊢; omega⟩
        invFun := fun ⟨⟨x, y⟩, h⟩ ↦
          ⟨(-x, -y), by dsimp only [B1a, B1b, Set.mem_ofPred_eq] at h ⊢; omega⟩
        left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ by ext <;> dsimp only <;> omega }
    rw [← Equiv.tsum_eq e (fun p : B1a ↦ q ^ Q2 p.1)]
    congr 1; ext ⟨⟨x, y⟩, _⟩
    dsimp only [e, Equiv.coe_fn_mk, Q2]; congr 1; ring
  have hO_eq : (∑' p : Oset, q ^ P p.1) = ∑' p : B1a, q ^ Q2 p.1 := by
    let e : Oset ≃ B1a :=
      { toFun := fun ⟨⟨a, b⟩, h⟩ ↦
          ⟨((a + 5 * b - 1) / 2, a - b), by
            dsimp only [Oset, B1a, Set.mem_ofPred_eq] at h ⊢; omega⟩
        invFun := fun ⟨⟨r, s⟩, h⟩ ↦
          ⟨((r + s - 1) / 3 + (s - 1) / 2 + 1, (r + s - 1) / 3 - (s - 1) / 2), by
            dsimp only [Oset, B1a, Set.mem_ofPred_eq] at h ⊢; omega⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
          dsimp only [Oset, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega
        right_inv := fun ⟨⟨r, s⟩, h⟩ ↦ by
          dsimp only [B1a, Set.mem_ofPred_eq] at h; ext <;> dsimp only <;> omega }
    rw [← Equiv.tsum_eq e (fun p : B1a ↦ q ^ Q2 p.1)]
    congr 1; ext ⟨⟨a, b⟩, h⟩
    dsimp only [Oset, Set.mem_ofPred_eq] at h
    dsimp only [e, Equiv.coe_fn_mk, Q2, P]
    congr 1
    set u := (a + 5 * b - 1) / 2
    have h1 : 2 * u = a + 5 * b - 1 := by omega
    have h4 : 4 * (4 * u ^ 2 + 2 * u * (a - b) + 7 * (a - b) ^ 2) =
        4 * (9 * a ^ 2 - 3 * a + 27 * b ^ 2 - 9 * b + 1) := by
      rw [show 4 * (4 * u ^ 2 + 2 * u * (a - b) + 7 * (a - b) ^ 2) =
        4 * (2 * u) ^ 2 + 4 * (2 * u) * (a - b) + 28 * (a - b) ^ 2 by ring, h1]
      ring
    linarith
  rw [hsplit, hsym, hO_eq]; ring

end OMA.P_mo_212678

theorem OMA.solution : type_of% @OMA.S_mo_212678.main := by
  intro q hq
  by_cases hq0 : q = 0
  · subst hq0
    have h1 : (∑' p : ℤ × ℤ, (0 : ℂ) ^ (p.1 ^ 2 + 27 * p.2 ^ 2)) = 1 := by
      rw [tsum_eq_single (0, 0)]
      · simp
      · intro p hp
        have hpos : 0 < p.1 ^ 2 + 27 * p.2 ^ 2 := by
          have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
            by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
          rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg p.1, sq_nonneg p.2]
        exact zero_zpow _ (ne_of_gt hpos)
    have h2 : (∑' p : ℤ × ℤ, (0 : ℂ) ^ (4 * p.1 ^ 2 + 2 * p.1 * p.2 + 7 * p.2 ^ 2)) = 1 := by
      rw [tsum_eq_single (0, 0)]
      · simp
      · intro p hp
        have hpos : 0 < 4 * p.1 ^ 2 + 2 * p.1 * p.2 + 7 * p.2 ^ 2 := by
          have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
            by_contra h; push Not at h; exact hp (Prod.ext h.1 h.2)
          rcases this with h | h <;>
            nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2 * p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
        exact zero_zpow _ (ne_of_gt hpos)
    rw [h1, h2]; ring
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq18 : ‖q ^ 18‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hm6 : Multipliable (fun m : ℕ ↦ 1 - (q ^ 6) ^ (m + 1)) := by
    simpa using OMA.P_mo_212678.multipliable_one_sub_pow hq6 0
  have hm18 : Multipliable (fun m : ℕ ↦ 1 - (q ^ 18) ^ (m + 1)) := by
    simpa using OMA.P_mo_212678.multipliable_one_sub_pow hq18 0
  have hprod_split :
      ∏' m : ℕ, (1 - q ^ (6 * (m + 1))) * (1 - q ^ (18 * (m + 1))) =
      (∏' m : ℕ, (1 - (q ^ 6) ^ (m + 1))) * (∏' m : ℕ, (1 - (q ^ 18) ^ (m + 1))) := by
    have heq : (∏' m : ℕ, (1 - q ^ (6 * (m + 1))) * (1 - q ^ (18 * (m + 1)))) =
        ∏' m : ℕ, (1 - (q ^ 6) ^ (m + 1)) * (1 - (q ^ 18) ^ (m + 1)) := by
      congr 1; ext m; rw [pow_mul, pow_mul]
    rw [heq]
    exact Multipliable.tprod_mul hm6 hm18
  rw [hprod_split, OMA.P_mo_212678.tprod_one_sub_pow_complex hq6,
      OMA.P_mo_212678.tprod_one_sub_pow_complex hq18]
  rw [tsum_mul_tsum_of_summable_norm
        (OMA.P_mo_212678.summable_negOnePow_pow hq6)
        (OMA.P_mo_212678.summable_negOnePow_pow hq18),
      ← tsum_mul_left]
  have hrhs_eq :
      (∑' p : ℤ × ℤ, q * ((((p.1.negOnePow : ℤˣ) : ℂ) * (q ^ 6) ^ pentagonal p.1) *
        (((p.2.negOnePow : ℤˣ) : ℂ) * (q ^ 18) ^ pentagonal p.2))) =
      ∑' p : ℤ × ℤ, (((p.1 + p.2).negOnePow : ℤˣ) : ℂ) * q ^ OMA.P_mo_212678.P p := by
    congr 1; ext p
    have hpa : 6 * (pentagonal p.1 : ℤ) = 9 * p.1 ^ 2 - 3 * p.1 := by
      have := two_mul_natCast_pentagonal p.1; linarith
    have hpb : 18 * (pentagonal p.2 : ℤ) = 27 * p.2 ^ 2 - 9 * p.2 := by
      have := two_mul_natCast_pentagonal p.2; linarith
    have hpow : q * ((q ^ 6) ^ pentagonal p.1 * (q ^ 18) ^ pentagonal p.2) =
        q ^ OMA.P_mo_212678.P p := by
      have h1 : (q ^ 6) ^ pentagonal p.1 = q ^ ((6 * pentagonal p.1 : ℕ) : ℤ) := by
        rw [← pow_mul, zpow_natCast]
      have h2 : (q ^ 18) ^ pentagonal p.2 = q ^ ((18 * pentagonal p.2 : ℕ) : ℤ) := by
        rw [← pow_mul, zpow_natCast]
      rw [h1, h2]
      calc q * (q ^ ((6 * pentagonal p.1 : ℕ) : ℤ) * q ^ ((18 * pentagonal p.2 : ℕ) : ℤ))
          = q ^ (1 : ℤ) * (q ^ ((6 * pentagonal p.1 : ℕ) : ℤ) *
              q ^ ((18 * pentagonal p.2 : ℕ) : ℤ)) := by rw [zpow_one]
        _ = q ^ OMA.P_mo_212678.P p := by
            rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
            congr 1; dsimp [OMA.P_mo_212678.P]; linarith
    rw [Int.negOnePow_add]
    calc q * ((((p.1.negOnePow : ℤˣ) : ℂ) * (q ^ 6) ^ pentagonal p.1) *
            (((p.2.negOnePow : ℤˣ) : ℂ) * (q ^ 18) ^ pentagonal p.2))
        = ((p.1.negOnePow : ℤˣ) : ℂ) * ((p.2.negOnePow : ℤˣ) : ℂ) *
            (q * ((q ^ 6) ^ pentagonal p.1 * (q ^ 18) ^ pentagonal p.2)) := by ring
      _ = ((p.1.negOnePow * p.2.negOnePow : ℤˣ) : ℂ) * q ^ OMA.P_mo_212678.P p := by
            rw [hpow]; simp
  rw [hrhs_eq]
  change ((∑' p : ℤ × ℤ, q ^ OMA.P_mo_212678.Q1 p) -
      (∑' p : ℤ × ℤ, q ^ OMA.P_mo_212678.Q2 p)) / 2 =
      ∑' p : ℤ × ℤ, (((p.1 + p.2).negOnePow : ℤˣ) : ℂ) * q ^ OMA.P_mo_212678.P p
  rw [OMA.P_mo_212678.part_Q1 hq, OMA.P_mo_212678.part_Q2 hq, OMA.P_mo_212678.part_P hq,
      OMA.P_mo_212678.eq_A2_B2 q, OMA.P_mo_212678.eq_A34_B34 q,
      OMA.P_mo_212678.eq_A1_E hq, OMA.P_mo_212678.eq_B1_O hq]
  ring
