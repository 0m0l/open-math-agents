import OMAStatements.S_mo_491104

open OMA.S_mo_491104

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace OMA.P_mo_491104

-- Binary digit helper: bit m i is 1 if bit i of m is set, 0 otherwise.
noncomputable def bit (m i : ℕ) : ℝ := if (m / 2 ^ i) % 2 = 1 then 1 else 0

lemma bit_zero_even (q : ℕ) : bit (2 * q) 0 = 0 := by
  simp [bit]

lemma bit_zero_odd (q : ℕ) : bit (2 * q + 1) 0 = 1 := by
  simp [bit, Nat.add_mod]

lemma bit_succ (m i : ℕ) : bit m (i + 1) = bit (m / 2) i := by
  simp only [bit, pow_succ', Nat.div_div_eq_div_mul]

lemma bit_add (m a b : ℕ) : bit m (a + b) = bit (m / 2 ^ a) b := by
  simp only [bit, pow_add, Nat.div_div_eq_div_mul]

lemma bit_nonneg (m i : ℕ) : 0 ≤ bit m i := by
  unfold bit; split_ifs <;> norm_num

lemma bit_le_one (m i : ℕ) : bit m i ≤ 1 := by
  unfold bit; split_ifs <;> norm_num

-- Normalized slope sTilde(k, m) = m / 2^k for m < 2^k.
noncomputable def sTilde (k m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, bit m i * (2 : ℝ)⁻¹ ^ (k - i)

lemma sTilde_succ (k m : ℕ) :
    sTilde (k + 1) m = ((m % 2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) + sTilde k (m / 2) := by
  unfold sTilde
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have h0 : bit m 0 = ((m % 2 : ℕ) : ℝ) := by
    unfold bit
    simp only [pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  rw [h0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  rw [bit_succ]
  have hsub : k + 1 - (i + 1) = k - i := by omega
  rw [hsub]

lemma sTilde_eq (k m : ℕ) (hm : m < 2 ^ k) : sTilde k m = (m : ℝ) / (2 : ℝ) ^ k := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this
    simp [sTilde]
  | succ k ih =>
    rw [sTilde_succ, ih (m / 2) (by omega)]
    have hdiv : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + ((m % 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod m 2
      exact_mod_cast this.symm
    rw [hdiv, inv_pow]
    field_simp
    ring

-- Auxiliary weighted bit sum hTilde(k, m).
noncomputable def hTilde (k m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, bit m i * ((k : ℝ) - i) * (2 : ℝ)⁻¹ ^ (k - i)

lemma hTilde_succ (k m : ℕ) :
    hTilde (k + 1) m =
      ((m % 2 : ℕ) : ℝ) * ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) + hTilde k (m / 2) := by
  unfold hTilde
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  have h0 : bit m 0 = ((m % 2 : ℕ) : ℝ) := by
    unfold bit
    simp only [pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
  rw [h0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  rw [bit_succ]
  have hsub : k + 1 - (i + 1) = k - i := by omega
  rw [hsub]
  push_cast
  ring

lemma hTilde_step_le (k m : ℕ) :
    hTilde k (m + 1) - hTilde k m ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  induction k generalizing m with
  | zero => simp [hTilde]
  | succ k ih =>
    rw [hTilde_succ, hTilde_succ]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm1 : (m + 1) % 2 = 1 := by omega
      have hd1 : (m + 1) / 2 = m / 2 := by omega
      rw [hm, hm1, hd1]
      push_cast
      linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      have hd1 : (m + 1) / 2 = m / 2 + 1 := by omega
      rw [hm, hm1, hd1]
      have hih := ih (m / 2)
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have hpow : (k : ℝ) * (2 : ℝ)⁻¹ ^ k = 2 * (k : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [pow_succ']
        ring
      push_cast
      linarith

-- The normalized y-coordinate yTilde(k, m, x).
noncomputable def yTilde (k m : ℕ) (x : ℝ) : ℝ :=
  sTilde k m * x - (3 / (2 * ((k : ℝ) + 1))) * hTilde k m

lemma yTilde_linear (k m : ℕ) (x₁ x₂ : ℝ) :
    yTilde k m x₂ - yTilde k m x₁ = sTilde k m * (x₂ - x₁) := by
  unfold yTilde
  ring

lemma yTilde_two_step (k m : ℕ) (hk : 1 ≤ k) (hm : m + 1 < 2 ^ k) :
    (2 : ℝ)⁻¹ ^ (k + 1) ≤ yTilde k (m + 1) 2 - yTilde k m 2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hm0 : m < 2 ^ k := by omega
  have hs : sTilde k (m + 1) - sTilde k m = (2 : ℝ)⁻¹ ^ k := by
    rw [sTilde_eq k (m + 1) hm, sTilde_eq k m hm0]
    push_cast
    rw [inv_pow]
    ring
  have hh := hTilde_step_le k m
  have hbound : (3 / (2 * ((k : ℝ) + 1))) * (hTilde k (m + 1) - hTilde k m) ≤
      (3 / (2 * ((k : ℝ) + 1))) * ((k : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
    gcongr
  unfold yTilde
  have hexpr : sTilde k (m + 1) * 2 - 3 / (2 * ((k : ℝ) + 1)) * hTilde k (m + 1) -
      (sTilde k m * 2 - 3 / (2 * ((k : ℝ) + 1)) * hTilde k m) =
      2 * (sTilde k (m + 1) - sTilde k m) -
        3 / (2 * ((k : ℝ) + 1)) * (hTilde k (m + 1) - hTilde k m) := by ring
  rw [hexpr, hs]
  have h1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤
      2 * (2 : ℝ)⁻¹ ^ k - 3 / (2 * ((k : ℝ) + 1)) * ((k : ℝ) * (2 : ℝ)⁻¹ ^ k) := by
    have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := pow_succ' _ _
    rw [hpow]
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    have hcoeff : (2 : ℝ)⁻¹ ≤ 2 - 3 / (2 * ((k : ℝ) + 1)) * (k : ℝ) := by
      rw [le_sub_iff_add_le]
      field_simp
      nlinarith
    nlinarith
  linarith

lemma yTilde_step_ge (k m : ℕ) (hk : 1 ≤ k) (hm : m + 1 < 2 ^ k) {x : ℝ} (hx : 197 / 100 ≤ x) :
    (2 / 5 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ yTilde k (m + 1) x - yTilde k m x := by
  have hm0 : m < 2 ^ k := by omega
  have hlin : yTilde k (m + 1) x - yTilde k m x =
      (yTilde k (m + 1) 2 - yTilde k m 2) + (sTilde k (m + 1) - sTilde k m) * (x - 2) := by
    unfold yTilde
    ring
  have hs : sTilde k (m + 1) - sTilde k m = (2 : ℝ)⁻¹ ^ k := by
    rw [sTilde_eq k (m + 1) hm, sTilde_eq k m hm0]
    push_cast
    rw [inv_pow]
    ring
  have h2 := yTilde_two_step k m hk hm
  rw [hlin, hs]
  have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k := pow_succ' _ _
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
  nlinarith

lemma yTilde_mono_gap (k m₁ m₂ : ℕ) (hk : 1 ≤ k) (h12 : m₁ < m₂) (hm₂ : m₂ < 2 ^ k)
    {x : ℝ} (hx : 197 / 100 ≤ x) :
    (2 / 5 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ yTilde k m₂ x - yTilde k m₁ x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h12
  subst hd
  induction d with
  | zero =>
    simpa using yTilde_step_ge k m₁ hk hm₂ hx
  | succ d ih =>
    have hm' : m₁ + d + 1 < 2 ^ k := by omega
    have hstep := yTilde_step_ge k (m₁ + d + 1) hk (by omega) hx
    have hprev := ih (by omega) hm'
    have h_eq : m₁ + (d + 1) + 1 = m₁ + d + 1 + 1 := by ring
    rw [h_eq]
    have hpos : (0 : ℝ) ≤ (2 / 5 : ℝ) * (2 : ℝ)⁻¹ ^ k := by positivity
    linarith

-- Equivalent range-sum representation of yTilde, indexed from MSB to LSB.
lemma yTilde_eq_range (k m : ℕ) (x : ℝ) :
    yTilde k m x =
      ∑ r ∈ Finset.range k,
        bit m (k - 1 - r) * (x - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1)) *
          (2 : ℝ)⁻¹ ^ (r + 1) := by
  unfold yTilde sTilde hTilde
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r < k := Finset.mem_range.mp hr
  have h1 : k - (k - 1 - r) = r + 1 := by omega
  have h2 : (k : ℝ) - ((k - 1 - r : ℕ) : ℝ) = (r : ℝ) + 1 := by
    have : k - 1 - r ≤ k := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1, h2]
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma sum_linear_pow_two (n : ℕ) :
    ∑ u ∈ Finset.range n, ((u : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (u + 1) ≤ 2 := by
  have hexact : ∀ n : ℕ,
      ∑ u ∈ Finset.range n, ((u : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (u + 1) =
        2 - ((n : ℝ) + 2) * (2 : ℝ)⁻¹ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rw [pow_succ']
      push_cast
      ring
  rw [hexact n]
  have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 2) * (2 : ℝ)⁻¹ ^ n := by positivity
  linarith

-- Key arithmetic bound: t + 1 <= 2^t.
lemma nat_add_one_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [pow_succ]
    omega

-- Prefix/tail slice measure bound for S(x0).
def sliceSet (η : ℝ) (k : ℕ) (δ x₀ : ℝ) : Set ℝ :=
  ⋃ m : Fin (2 ^ k), Icc (η * yTilde k m.val x₀ - 2 * δ) (η * yTilde k m.val x₀ + 2 * δ)

lemma sliceSet_measure_le (η : ℝ) (k : ℕ) (δ x₀ : ℝ)
    (hη : 0 < η) (hk : 1 ≤ k) (hδ : 0 < δ) (hkδ : (2 : ℝ) ^ k * δ ≤ η / 16)
    (hx₀_lo : 0 ≤ x₀) (hx₀_hi : x₀ ≤ 21 / 20) :
    volume (sliceSet η k δ x₀) ≤ ENNReal.ofReal (4 * η / ((k : ℝ) + 1)) := by
  let m₀ : ℕ := min k (Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)))
  have hm₀_le_k : m₀ ≤ k := min_le_left _ _
  have hm₀_le_val : (m₀ : ℝ) ≤ ((k : ℝ) + 1) * x₀ / (3 / 2) := by
    have hfl : (Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) : ℝ) ≤ ((k : ℝ) + 1) * x₀ / (3 / 2) :=
      Nat.floor_le (by positivity)
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) hfl
  have hm₀_10 : 10 * m₀ ≤ 7 * (k + 1) := by
    have h1 : (m₀ : ℝ) ≤ ((k : ℝ) + 1) * (21 / 20) / (3 / 2) := by
      refine le_trans hm₀_le_val ?_
      gcongr
    have h2 : (m₀ : ℝ) ≤ 7 / 10 * ((k : ℝ) + 1) := by linarith
    have h3 : (10 * m₀ : ℝ) ≤ 7 * ((k : ℝ) + 1) := by linarith
    exact_mod_cast h3
  -- Bound 2^(m0 + 2) * delta <= eta / (k + 1).
  have h_err_term : (2 : ℝ) ^ (m₀ + 2) * δ ≤ η / ((k : ℝ) + 1) := by
    let t : ℕ := k - m₀
    have ht_def : m₀ + t = k := Nat.add_sub_cancel' hm₀_le_k
    have hk_t : k + 1 ≤ 4 * 2 ^ t := by
      have h3k : 3 * (k + 1) ≤ 12 * (t + 1) := by omega
      have ht2 := nat_add_one_le_two_pow t
      omega
    have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ m₀ * (2 : ℝ) ^ t := by
      rw [← pow_add, ht_def]
    have hδ_le : δ ≤ η / (16 * (2 : ℝ) ^ k) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h_step1 : (2 : ℝ) ^ (m₀ + 2) * δ ≤ (2 : ℝ) ^ (m₀ + 2) * (η / (16 * (2 : ℝ) ^ k)) := by
      gcongr
    have h_step2 : (2 : ℝ) ^ (m₀ + 2) * (η / (16 * (2 : ℝ) ^ k)) = η / (4 * (2 : ℝ) ^ t) := by
      rw [hpow_split, pow_add]
      have h2m : (2 : ℝ) ^ m₀ ≠ 0 := by positivity
      have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
      field_simp
      norm_num
    have h_step3 : η / (4 * (2 : ℝ) ^ t) ≤ η / ((k : ℝ) + 1) := by
      have hk_t_real : ((k : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ t := by exact_mod_cast hk_t
      gcongr
    exact le_trans h_step1 (le_trans (le_of_eq h_step2) h_step3)
  -- Prefix function p(q) for q : Fin (2 ^ m0).
  let p : ℕ → ℝ := fun q =>
    ∑ r ∈ Finset.range m₀,
      bit q (m₀ - 1 - r) * (x₀ - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1)) *
        (2 : ℝ)⁻¹ ^ (r + 1)
  have hcover : ∀ m : Fin (2 ^ k),
      yTilde k m.val x₀ ∈
        Icc (p (m.val / 2 ^ (k - m₀)) - 3 * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1))
            (p (m.val / 2 ^ (k - m₀))) := by
    intro m
    rw [yTilde_eq_range]
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun r => bit m.val (k - 1 - r) *
        (x₀ - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ (r + 1))
      hm₀_le_k
    rw [← hsplit]
    have hpref : ∑ r ∈ Finset.range m₀,
        bit m.val (k - 1 - r) * (x₀ - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1)) *
          (2 : ℝ)⁻¹ ^ (r + 1) = p (m.val / 2 ^ (k - m₀)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < m₀ := Finset.mem_range.mp hr
      have hidx : k - 1 - r = (k - m₀) + (m₀ - 1 - r) := by omega
      rw [hidx, bit_add]
    rw [hpref]
    -- Bound the tail sum over Ico m0 k.
    let tail := ∑ r ∈ Finset.Ico m₀ k,
      bit m.val (k - 1 - r) * (x₀ - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1)) *
        (2 : ℝ)⁻¹ ^ (r + 1)
    change p (m.val / 2 ^ (k - m₀)) + tail ∈ Icc _ _
    have htail_le : tail ≤ 0 := by
      refine Finset.sum_nonpos fun r hr => ?_
      have hr' : m₀ ≤ r ∧ r < k := Finset.mem_Ico.mp hr
      have hfl_lt : Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) < k := by
        by_contra hge
        have hge' : k ≤ Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) := le_of_not_gt hge
        have : m₀ = k := min_eq_left hge'
        omega
      have hfl_eq : m₀ = Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) :=
        min_eq_right (le_of_lt hfl_lt)
      have hx_lt : ((k : ℝ) + 1) * x₀ / (3 / 2) < (m₀ : ℝ) + 1 := by
        rw [hfl_eq]
        exact Nat.lt_floor_add_one _
      have hr_ge : (m₀ : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ r + 1)
      have hdiff : x₀ - (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) ≤ 0 := by
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [sub_nonpos, le_div_iff₀ hkpos]
        linarith
      have hb := bit_nonneg m.val (k - 1 - r)
      have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb hdiff) hpow
    have htail_ge : -(3 * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1)) ≤ tail := by
      rw [neg_le]
      have hneg_tail : -tail = ∑ r ∈ Finset.Ico m₀ k,
          bit m.val (k - 1 - r) * ((3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - x₀) *
            (2 : ℝ)⁻¹ ^ (r + 1) := by
        simp only [tail, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hneg_tail]
      have h_le_1 : ∑ r ∈ Finset.Ico m₀ k,
          bit m.val (k - 1 - r) * ((3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - x₀) *
            (2 : ℝ)⁻¹ ^ (r + 1) ≤
          ∑ r ∈ Finset.Ico m₀ k,
            ((3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ (r + 1) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' : m₀ ≤ r ∧ r < k := Finset.mem_Ico.mp hr
        have h_term_nonneg : 0 ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - x₀ := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hfl_lt : Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) < k := by
            by_contra hge
            have hge' : k ≤ Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) := le_of_not_gt hge
            have : m₀ = k := min_eq_left hge'
            omega
          have hfl_eq : m₀ = Nat.floor (((k : ℝ) + 1) * x₀ / (3 / 2)) :=
            min_eq_right (le_of_lt hfl_lt)
          have hx_lt : ((k : ℝ) + 1) * x₀ / (3 / 2) < (m₀ : ℝ) + 1 := by
            rw [hfl_eq]; exact Nat.lt_floor_add_one _
          have hr_ge : (m₀ : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : m₀ + 1 ≤ r + 1)
          rw [sub_nonneg, le_div_iff₀ hkpos]
          linarith
        have h_term_le : (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - x₀ ≤
            (3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1) := by
          have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hm₀_x : (3 / 2 : ℝ) * (m₀ : ℝ) / ((k : ℝ) + 1) ≤ x₀ := by
            rw [div_le_iff₀ hkpos]
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)] at hm₀_le_val
            linarith
          have : (3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1) =
              (3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - (3 / 2 : ℝ) * (m₀ : ℝ) / ((k : ℝ) + 1) := by
            ring
          linarith
        have hb1 := bit_le_one m.val (k - 1 - r)
        have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
        have hmul1 : bit m.val (k - 1 - r) * ((3 / 2 : ℝ) * ((r : ℝ) + 1) / ((k : ℝ) + 1) - x₀) ≤
            1 * ((3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1)) :=
          mul_le_mul hb1 h_term_le h_term_nonneg (by norm_num)
        rw [one_mul] at hmul1
        gcongr
      -- Reindex Ico m0 k to range (k - m0).
      have h_reindex : ∑ r ∈ Finset.Ico m₀ k,
          ((3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ (r + 1) =
          (3 / 2 : ℝ) / ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m₀ *
            ∑ u ∈ Finset.range (k - m₀), ((u : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (u + 1) := by
        have h_ico : Finset.Ico m₀ k = Finset.Ico (0 + m₀) (k - m₀ + m₀) := by
          rw [zero_add, Nat.sub_add_cancel hm₀_le_k]
        rw [h_ico, ← Finset.sum_Ico_add (fun r : ℕ =>
          ((3 / 2 : ℝ) * ((r : ℝ) + 1 - (m₀ : ℝ)) / ((k : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ (r + 1))
          0 (k - m₀) m₀]
        simp only [Nat.Ico_zero_eq_range]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hpow : (2 : ℝ)⁻¹ ^ (m₀ + u + 1) = (2 : ℝ)⁻¹ ^ m₀ * (2 : ℝ)⁻¹ ^ (u + 1) := by
          rw [add_assoc, pow_add]
        push_cast
        rw [hpow]
        ring
      have hsum2 := sum_linear_pow_two (k - m₀)
      have h_le_2 : (3 / 2 : ℝ) / ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m₀ *
          ∑ u ∈ Finset.range (k - m₀), ((u : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (u + 1) ≤
          3 * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) := by
        have hpref_nonneg : 0 ≤ (3 / 2 : ℝ) / ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m₀ := by positivity
        have hle2 := mul_le_mul_of_nonneg_left hsum2 hpref_nonneg
        calc (3 / 2 : ℝ) / ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m₀ *
              ∑ u ∈ Finset.range (k - m₀), ((u : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (u + 1)
            ≤ (3 / 2 : ℝ) / ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m₀ * 2 := hle2
          _ = 3 * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) := by ring
      exact le_trans h_le_1 (le_trans (le_of_eq h_reindex) h_le_2)
    exact ⟨by linarith, by linarith⟩
  -- Cover sliceSet by 2^m0 intervals.
  have hsub : sliceSet η k δ x₀ ⊆
      ⋃ q : Fin (2 ^ m₀),
        Icc (η * p q.val - 3 * η * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) - 2 * δ)
            (η * p q.val + 2 * δ) := by
    intro y hy
    simp only [sliceSet, mem_iUnion, mem_Icc] at hy ⊢
    rcases hy with ⟨m, hy_lo, hy_hi⟩
    have hq_lt : m.val / 2 ^ (k - m₀) < 2 ^ m₀ := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [← pow_add, Nat.add_sub_cancel' hm₀_le_k]
      exact m.isLt
    refine ⟨⟨m.val / 2 ^ (k - m₀), hq_lt⟩, ?_, ?_⟩
    · have hc := (hcover m).1
      have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hη)
      have hmul_eq : η * (p (m.val / 2 ^ (k - m₀)) - 3 * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1)) =
          η * p (m.val / 2 ^ (k - m₀)) - 3 * η * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) := by ring
      dsimp only
      linarith
    · have hc := (hcover m).2
      have hmul := mul_le_mul_of_nonneg_left hc (le_of_lt hη)
      dsimp only
      linarith
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_iUnion_le _) ?_
  have hterm : ∀ q : Fin (2 ^ m₀),
      volume (Icc (η * p q.val - 3 * η * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) - 2 * δ)
                  (η * p q.val + 2 * δ)) =
        ENNReal.ofReal (3 * η * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) + 4 * δ) := by
    intro q
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hexpand : (2 : ℝ) ^ m₀ * (3 * η * (2 : ℝ)⁻¹ ^ m₀ / ((k : ℝ) + 1) + 4 * δ) =
      3 * η / ((k : ℝ) + 1) + (2 : ℝ) ^ (m₀ + 2) * δ := by
    have h2m : (2 : ℝ) ^ m₀ ≠ 0 := by positivity
    rw [inv_pow, pow_add]
    field_simp
    ring
  rw [hexpand]
  calc 3 * η / ((k : ℝ) + 1) + (2 : ℝ) ^ (m₀ + 2) * δ
      ≤ 3 * η / ((k : ℝ) + 1) + η / ((k : ℝ) + 1) := add_le_add (le_refl _) h_err_term
    _ = 4 * η / ((k : ℝ) + 1) := by ring

-- Householder reflection linear isometry equivalence: x |-> (2 * <w, x> / ||w||^2) • w - x.
noncomputable def householder {d : ℕ} (w : Space d) (hw : w ≠ 0) : Space d ≃ₗᵢ[ℝ] Space d :=
  let c : Space d →ₗ[ℝ] ℝ :=
    { toFun := fun x => 2 * inner ℝ w x / ‖w‖ ^ 2
      map_add' := fun x y => by simp only [inner_add_right]; ring
      map_smul' := fun r x => by simp only [inner_smul_right, RingHom.id_apply]; ring }
  let L : Space d →ₗ[ℝ] Space d :=
    { toFun := fun x => c x • w - x
      map_add' := fun x y => by simp only [map_add, add_smul]; abel
      map_smul' := fun r x => by
        simp only [map_smul, smul_eq_mul, smul_sub, smul_smul, RingHom.id_apply] }
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hinv : ∀ x, L (L x) = x := by
    intro x
    have hcw : inner ℝ w (c x • w - x) = inner ℝ w x := by
      rw [inner_sub_right, inner_smul_right]
      have hww : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      simp only [c, LinearMap.coe_mk, AddHom.coe_mk, hww]
      field_simp
      ring
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    have hc_eq : c (c x • w - x) = c x := by
      simp only [c, LinearMap.coe_mk, AddHom.coe_mk] at hcw ⊢
      rw [hcw]
    rw [hc_eq]
    abel
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    rw [real_inner_comm w x]
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
    ring
  { toLinearEquiv :=
      { toFun := L
        invFun := L
        left_inv := hinv
        right_inv := hinv
        map_add' := L.map_add
        map_smul' := L.map_smul }
    norm_map' := hnorm }

noncomputable def tubeDir {d' : ℕ} (s : Fin d' → ℝ) : Space (d' + 1) :=
  WithLp.toLp 2 (Fin.cons 1 s)

noncomputable def tubeW {d' : ℕ} (s : Fin d' → ℝ) : Space (d' + 1) :=
  EuclideanSpace.single 0 1 + (‖tubeDir s‖⁻¹) • tubeDir s

lemma norm_tubeDir_ge_one {d' : ℕ} (s : Fin d' → ℝ) : 1 ≤ ‖tubeDir s‖ := by
  have hsq : 1 ≤ ‖tubeDir s‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    have h0 : (tubeDir s 0) ^ 2 = 1 := by
      simp [tubeDir]
    have hrest : 0 ≤ ∑ i : Fin d', (tubeDir s i.succ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  nlinarith [norm_nonneg (tubeDir s)]

lemma tubeW_ne_zero {d' : ℕ} (s : Fin d' → ℝ) : tubeW s ≠ 0 := by
  intro h
  have h0 : tubeW s 0 = 0 := by rw [h]; rfl
  have hval : tubeW s 0 = 1 + ‖tubeDir s‖⁻¹ := by
    simp [tubeW, tubeDir]
  have hpos : 0 < ‖tubeDir s‖ := lt_of_lt_of_le zero_lt_one (norm_tubeDir_ge_one s)
  linarith [inv_pos.mpr hpos]

noncomputable def tubeEquiv {d' : ℕ} (a s : Fin d' → ℝ) : Space (d' + 1) ≃ᵢ Space (d' + 1) :=
  (householder (tubeW s) (tubeW_ne_zero s)).toIsometryEquiv.trans
    (IsometryEquiv.vaddConst (WithLp.toLp 2 (Fin.cons 0 a)))

lemma tubeEquiv_apply {d' : ℕ} (a s : Fin d' → ℝ) (x : Space (d' + 1)) :
    tubeEquiv a s x = householder (tubeW s) (tubeW_ne_zero s) x + WithLp.toLp 2 (Fin.cons 0 a) :=
  rfl

lemma tubeW_norm_sq {d' : ℕ} (s : Fin d' → ℝ) :
    ‖tubeW s‖ ^ 2 = 2 * (1 + ‖tubeDir s‖⁻¹) := by
  have hv_pos : 0 < ‖tubeDir s‖ := lt_of_lt_of_le zero_lt_one (norm_tubeDir_ge_one s)
  have hv_ne : ‖tubeDir s‖ ≠ 0 := ne_of_gt hv_pos
  have he0_v : inner ℝ (EuclideanSpace.single (0 : Fin (d' + 1)) (1 : ℝ)) (tubeDir s) = 1 := by
    rw [EuclideanSpace.inner_single_left]
    simp [tubeDir]
  have hv_e0 : inner ℝ (tubeDir s) (EuclideanSpace.single (0 : Fin (d' + 1)) (1 : ℝ)) = 1 := by
    rw [real_inner_comm, he0_v]
  rw [← real_inner_self_eq_norm_sq]
  simp only [tubeW, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.norm_single, norm_one, one_pow,
    starRingEnd_apply, star_trivial, he0_v, hv_e0]
  have h1 : ‖tubeDir s‖⁻¹ * (‖tubeDir s‖⁻¹ * ‖tubeDir s‖ ^ 2) = 1 := by
    field_simp
  linarith

lemma tubeW_inner {d' : ℕ} (s : Fin d' → ℝ) (x : Space (d' + 1)) :
    inner ℝ (tubeW s) x = x 0 + ‖tubeDir s‖⁻¹ * (x 0 + ∑ b : Fin d', s b * x b.succ) := by
  have hv_inner : inner ℝ (tubeDir s) x = x 0 + ∑ b : Fin d', s b * x b.succ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [tubeDir, mul_comm]
  simp only [tubeW, inner_add_left, inner_smul_left, hv_inner,
    starRingEnd_apply, star_trivial]
  rw [EuclideanSpace.inner_single_left]
  simp

lemma tubeEquiv_apply_zero {d' : ℕ} (a s : Fin d' → ℝ) (x : Space (d' + 1)) :
    tubeEquiv a s x 0 = (x 0 + ∑ b : Fin d', s b * x b.succ) / ‖tubeDir s‖ := by
  have hv_pos : 0 < ‖tubeDir s‖ := lt_of_lt_of_le zero_lt_one (norm_tubeDir_ge_one s)
  have hv_ne : ‖tubeDir s‖ ≠ 0 := ne_of_gt hv_pos
  have hw_coord0 : tubeW s 0 = 1 + ‖tubeDir s‖⁻¹ := by
    simp [tubeW, tubeDir]
  rw [tubeEquiv_apply]
  simp only [PiLp.add_apply, WithLp.ofLp_toLp, Fin.cons_zero, add_zero]
  simp only [householder, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [tubeW_inner, tubeW_norm_sq, hw_coord0]
  have h1inv : 1 + ‖tubeDir s‖⁻¹ ≠ 0 := by positivity
  field_simp
  ring

lemma tubeEquiv_apply_succ {d' : ℕ} (a s : Fin d' → ℝ) (x : Space (d' + 1)) (c : Fin d') :
    tubeEquiv a s x c.succ - (a c + s c * tubeEquiv a s x 0) =
      -x c.succ - (s c * ∑ b : Fin d', s b * x b.succ) / (‖tubeDir s‖ + 1) := by
  have hv_pos : 0 < ‖tubeDir s‖ := lt_of_lt_of_le zero_lt_one (norm_tubeDir_ge_one s)
  have hv_ne : ‖tubeDir s‖ ≠ 0 := ne_of_gt hv_pos
  have hv1_ne : ‖tubeDir s‖ + 1 ≠ 0 := by positivity
  have hw_coordc : tubeW s c.succ = ‖tubeDir s‖⁻¹ * s c := by
    simp [tubeW, tubeDir, PiLp.single_apply]
  rw [tubeEquiv_apply_zero, tubeEquiv_apply]
  simp only [PiLp.add_apply, WithLp.ofLp_toLp, Fin.cons_succ]
  simp only [householder, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [tubeW_inner, tubeW_norm_sq, hw_coordc]
  have h1inv : 1 + ‖tubeDir s‖⁻¹ ≠ 0 := by positivity
  field_simp
  ring

lemma volume_tubeEquiv_image {d' : ℕ} (a s : Fin d' → ℝ) {S : Set (Space (d' + 1))}
    (hS : MeasurableSet S) :
    volume (tubeEquiv a s '' S) = volume S := by
  let g := householder (tubeW s) (tubeW_ne_zero s)
  let p : Space (d' + 1) := WithLp.toLp 2 (Fin.cons 0 a)
  have himg : tubeEquiv a s '' S = (· + p) '' (g '' S) := by
    ext z
    simp only [tubeEquiv_apply, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, image_add_right, measure_preimage_add_right]
  have himg_g : g '' S = g.symm ⁻¹' S := Equiv.image_eq_preimage_symm g.toEquiv S
  rw [himg_g]
  have hmp : MeasurePreserving g.symm volume volume := g.symm.measurePreserving
  rw [← Measure.map_apply g.symm.continuous.measurable hS, hmp.map_eq]

lemma baseTube_measurable {d' : ℕ} (hd : 2 ≤ d' + 1) (δ : ℝ) :
    MeasurableSet (baseTube (d' + 1) hd δ) := by
  have h_eq : baseTube (d' + 1) hd δ =
      {x : Space (d' + 1) | x 0 ∈ Icc (0 : ℝ) 1} ∩
      ⋂ j : Fin d', {x : Space (d' + 1) | x j.succ ∈ Icc (0 : ℝ) δ} := by
    ext x
    simp only [baseTube, mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h0, hj⟩
      exact ⟨h0, fun j => hj j.succ (fun e => Fin.succ_ne_zero j (Fin.ext e))⟩
    · rintro ⟨h0, hj⟩
      refine ⟨h0, fun j hne => ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c, rfl⟩
      · exact False.elim (hne rfl)
      · exact hj c
  rw [h_eq]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => ?_)
  · exact measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
  · exact measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ j.succ).measurable

lemma volume_baseTube {d' : ℕ} (hd : 2 ≤ d' + 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (baseTube (d' + 1) hd δ) = ENNReal.ofReal (δ ^ d') := by
  let e : Space (d' + 1) ≃ᵐ (Fin (d' + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 1))
  let B : Set (Fin (d' + 1) → ℝ) :=
    Set.univ.pi (fun j : Fin (d' + 1) => if j = 0 then Icc (0 : ℝ) 1 else Icc (0 : ℝ) δ)
  have hpre : baseTube (d' + 1) hd δ = e ⁻¹' B := by
    ext x
    simp only [baseTube, B, mem_setOf_eq, mem_preimage, mem_univ_pi]
    constructor
    · rintro ⟨h0, hj⟩ j
      dsimp [e]
      by_cases h : j = 0
      · subst h; simpa using h0
      · simpa [h] using hj j (fun hv => h (Fin.ext hv))
    · intro h
      refine ⟨?_, fun j hne => ?_⟩
      · simpa [e] using h 0
      · have hj : j ≠ 0 := fun hz => hne (by subst hz; rfl)
        simpa [e, hj] using h j
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ_pi fun j => by split_ifs <;> exact measurableSet_Icc
  rw [hpre, he.measure_preimage hB_meas.nullMeasurableSet]
  rw [volume_pi_pi, Fin.prod_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul,
    Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow hδ]

-- Bound on tubeSet coordinates and disjointness of shiftedTubeSet.
lemma tubeEquiv_bound_on_tube {d' : ℕ} (hd' : 1 ≤ d') {a s : Fin d' → ℝ} {η δ : ℝ}
    (hs_nonneg : ∀ b, 0 ≤ s b) (hs_le : ∀ b, s b ≤ η) (hη : η ≤ 1 / (10 * ((d' : ℝ) + 1)))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {x : Space (d' + 1)} (hx0 : x 0 ∈ Icc (0 : ℝ) 1) (hxc : ∀ b : Fin d', x b.succ ∈ Icc (0 : ℝ) δ) :
    tubeEquiv a s x 0 ∈ Icc (0 : ℝ) (21 / 20) ∧
      ∀ c : Fin d', |tubeEquiv a s x c.succ - (a c + s c * tubeEquiv a s x 0)| ≤ 2 * δ := by
  have hv1 : 1 ≤ ‖tubeDir s‖ := norm_tubeDir_ge_one s
  have hS_nonneg : 0 ≤ ∑ b : Fin d', s b * x b.succ :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hs_nonneg b) (hxc b).1
  have hS_le : ∑ b : Fin d', s b * x b.succ ≤ (1 / 10 : ℝ) * δ := by
    have h1 : ∑ b : Fin d', s b * x b.succ ≤ ∑ _b : Fin d', η * δ :=
      Finset.sum_le_sum fun b _ => mul_le_mul (hs_le b) (hxc b).2 (hxc b).1 (le_trans (hs_nonneg b) (hs_le b))
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    have hd1 : (d' : ℝ) * η ≤ 1 / 10 := by
      have hpos : (0 : ℝ) < 10 * ((d' : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ d')
      calc (d' : ℝ) * η ≤ (d' : ℝ) * (1 / (10 * ((d' : ℝ) + 1))) := this
        _ ≤ 1 / 10 := by rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith
    calc ∑ b : Fin d', s b * x b.succ ≤ (d' : ℝ) * (η * δ) := h1
      _ = ((d' : ℝ) * η) * δ := by ring
      _ ≤ (1 / 10 : ℝ) * δ := by gcongr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [tubeEquiv_apply_zero]
    exact div_nonneg (add_nonneg hx0.1 hS_nonneg) (le_trans zero_le_one hv1)
  · rw [tubeEquiv_apply_zero, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hv1)]
    have : x 0 + ∑ b : Fin d', s b * x b.succ ≤ 1 + (1 / 10 : ℝ) * δ := add_le_add hx0.2 hS_le
    linarith
  · intro c
    rw [tubeEquiv_apply_succ, abs_le]
    have hc := hxc c
    have hη_le : η ≤ 1 / 20 := by
      refine le_trans hη ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hd1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
      nlinarith
    have hprod_nonneg : 0 ≤ s c * ∑ b : Fin d', s b * x b.succ :=
      mul_nonneg (hs_nonneg c) hS_nonneg
    have hprod_le : s c * ∑ b : Fin d', s b * x b.succ ≤ (1 / 200 : ℝ) * δ := by
      have := mul_le_mul (hs_le c) hS_le hS_nonneg (le_trans (hs_nonneg c) (hs_le c))
      calc s c * ∑ b : Fin d', s b * x b.succ ≤ η * ((1 / 10 : ℝ) * δ) := this
        _ ≤ (1 / 20 : ℝ) * ((1 / 10 : ℝ) * δ) := by gcongr
        _ = (1 / 200 : ℝ) * δ := by ring
    have hdiv_nonneg : 0 ≤ (s c * ∑ b : Fin d', s b * x b.succ) / (‖tubeDir s‖ + 1) :=
      div_nonneg hprod_nonneg (by linarith)
    have hdiv_le : (s c * ∑ b : Fin d', s b * x b.succ) / (‖tubeDir s‖ + 1) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hc0 : 0 ≤ x c.succ := hc.1
    have hc1 : x c.succ ≤ δ := hc.2
    constructor <;> linarith

lemma tubeEquiv_bound_on_shifted {d' : ℕ} (hd' : 1 ≤ d') {a s : Fin d' → ℝ} {η δ : ℝ}
    (hs_nonneg : ∀ b, 0 ≤ s b) (hs_le : ∀ b, s b ≤ η) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (10 * ((d' : ℝ) + 1)))
    (hδ : 0 < δ)
    {x : Space (d' + 1)} (hx0 : x 0 ∈ Icc (2 : ℝ) 3) (hxc : ∀ b : Fin d', x b.succ ∈ Icc (0 : ℝ) δ) :
    197 / 100 ≤ tubeEquiv a s x 0 ∧
      ∀ c : Fin d', |tubeEquiv a s x c.succ - (a c + s c * tubeEquiv a s x 0)| ≤ 2 * δ := by
  have hv1 : 1 ≤ ‖tubeDir s‖ := norm_tubeDir_ge_one s
  have hS_nonneg : 0 ≤ ∑ b : Fin d', s b * x b.succ :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hs_nonneg b) (hxc b).1
  have hS_le : ∑ b : Fin d', s b * x b.succ ≤ (1 / 10 : ℝ) * δ := by
    have h1 : ∑ b : Fin d', s b * x b.succ ≤ ∑ _b : Fin d', η * δ :=
      Finset.sum_le_sum fun b _ => mul_le_mul (hs_le b) (hxc b).2 (hxc b).1 (le_trans (hs_nonneg b) (hs_le b))
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    have hd1 : (d' : ℝ) * η ≤ 1 / 10 := by
      have hpos : (0 : ℝ) < 10 * ((d' : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ d')
      calc (d' : ℝ) * η ≤ (d' : ℝ) * (1 / (10 * ((d' : ℝ) + 1))) := this
        _ ≤ 1 / 10 := by rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith
    calc ∑ b : Fin d', s b * x b.succ ≤ (d' : ℝ) * (η * δ) := h1
      _ = ((d' : ℝ) * η) * δ := by ring
      _ ≤ (1 / 10 : ℝ) * δ := by gcongr
  have hv_sq : ‖tubeDir s‖ ^ 2 ≤ (101 / 100 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [tubeDir, WithLp.ofLp_toLp, Fin.cons_zero, one_pow, Fin.cons_succ]
    have hsum_le : ∑ b : Fin d', (s b) ^ 2 ≤ (d' : ℝ) * η ^ 2 := by
      have := Finset.sum_le_sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
        sq_le_sq' (by linarith [hs_nonneg b, hs_le b]) (hs_le b)
      simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using this
    have hdη2 : (d' : ℝ) * η ^ 2 ≤ 1 / 100 := by
      have hd1 : (d' : ℝ) * η ≤ 1 / 10 := by
        have hpos : (0 : ℝ) < 10 * ((d' : ℝ) + 1) := by positivity
        have := mul_le_mul_of_nonneg_left hη (by positivity : (0 : ℝ) ≤ d')
        calc (d' : ℝ) * η ≤ (d' : ℝ) * (1 / (10 * ((d' : ℝ) + 1))) := this
          _ ≤ 1 / 10 := by rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; linarith
      have hη_le1 : η ≤ 1 / 10 := by
        refine le_trans hη ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
        nlinarith
      calc (d' : ℝ) * η ^ 2 = ((d' : ℝ) * η) * η := by ring
        _ ≤ (1 / 10 : ℝ) * (1 / 10) := mul_le_mul hd1 hη_le1 hη0 (by norm_num)
        _ = 1 / 100 := by norm_num
    linarith
  have hv_le : ‖tubeDir s‖ ≤ 101 / 100 := by
    nlinarith [norm_nonneg (tubeDir s)]
  refine ⟨?_, ?_⟩
  · rw [tubeEquiv_apply_zero, le_div_iff₀ (lt_of_lt_of_le zero_lt_one hv1)]
    nlinarith [hx0.1]
  · intro c
    rw [tubeEquiv_apply_succ, abs_le]
    have hc := hxc c
    have hη_le : η ≤ 1 / 20 := by
      refine le_trans hη ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
      nlinarith
    have hprod_nonneg : 0 ≤ s c * ∑ b : Fin d', s b * x b.succ :=
      mul_nonneg (hs_nonneg c) hS_nonneg
    have hprod_le : s c * ∑ b : Fin d', s b * x b.succ ≤ (1 / 200 : ℝ) * δ := by
      have := mul_le_mul (hs_le c) hS_le hS_nonneg (le_trans (hs_nonneg c) (hs_le c))
      calc s c * ∑ b : Fin d', s b * x b.succ ≤ η * ((1 / 10 : ℝ) * δ) := this
        _ ≤ (1 / 20 : ℝ) * ((1 / 10 : ℝ) * δ) := by gcongr
        _ = (1 / 200 : ℝ) * δ := by ring
    have hdiv_nonneg : 0 ≤ (s c * ∑ b : Fin d', s b * x b.succ) / (‖tubeDir s‖ + 1) :=
      div_nonneg hprod_nonneg (by linarith)
    have hdiv_le : (s c * ∑ b : Fin d', s b * x b.succ) / (‖tubeDir s‖ + 1) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hc0 : 0 ≤ x c.succ := hc.1
    have hc1 : x c.succ ≤ δ := hc.2
    constructor <;> linarith

lemma volume_iUnion_tubeSet_le {d' : ℕ} (hd : 2 ≤ d' + 1) (hd' : 1 ≤ d')
    {η δ : ℝ} (hη : 0 < η) (hη_ub : η ≤ 1 / (10 * ((d' : ℝ) + 1)))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) (hkδ : (2 : ℝ) ^ k * δ ≤ η / 16)
    (m : ℕ) (idx : Fin m → (Fin d' → Fin (2 ^ k))) :
    volume (⋃ i : Fin m,
        tubeSet hd δ (tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
          (fun c => η * sTilde k (idx i c).val))) ≤
      ENNReal.ofReal (21 / 20) * (ENNReal.ofReal (4 * η / ((k : ℝ) + 1))) ^ d' := by
  let Φ : Space (d' + 1) ≃ᵐ ℝ × (Fin d' → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d' + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0)
  have hΦ : MeasurePreserving Φ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d' + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0)
  let T_prod : Set (ℝ × (Fin d' → ℝ)) :=
    (Icc (0 : ℝ) (21 / 20) ×ˢ Set.univ) ∩
      ⋂ c : Fin d', ⋃ r : Fin (2 ^ k),
        {p : ℝ × (Fin d' → ℝ) |
          η * yTilde k r.val p.1 - 2 * δ ≤ p.2 c ∧
          p.2 c ≤ η * yTilde k r.val p.1 + 2 * δ}
  have hT_meas : MeasurableSet T_prod := by
    refine MeasurableSet.inter (measurableSet_Icc.prod MeasurableSet.univ) ?_
    refine MeasurableSet.iInter fun c => MeasurableSet.iUnion fun r => ?_
    have hcont : Continuous (fun p : ℝ × (Fin d' → ℝ) => η * yTilde k r.val p.1) := by
      unfold yTilde
      exact continuous_const.mul
        ((continuous_const.mul continuous_fst).sub continuous_const)
    have h_eq : {p : ℝ × (Fin d' → ℝ) |
        η * yTilde k r.val p.1 - 2 * δ ≤ p.2 c ∧ p.2 c ≤ η * yTilde k r.val p.1 + 2 * δ} =
        {p : ℝ × (Fin d' → ℝ) | η * yTilde k r.val p.1 - 2 * δ ≤ p.2 c} ∩
        {p : ℝ × (Fin d' → ℝ) | p.2 c ≤ η * yTilde k r.val p.1 + 2 * δ} := rfl
    rw [h_eq]
    refine MeasurableSet.inter ?_ ?_
    · exact (isClosed_le (hcont.sub continuous_const)
        ((continuous_apply c).comp continuous_snd)).measurableSet
    · exact (isClosed_le ((continuous_apply c).comp continuous_snd)
        (hcont.add continuous_const)).measurableSet
  have hsub : (⋃ i : Fin m,
      tubeSet hd δ (tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
        (fun c => η * sTilde k (idx i c).val))) ⊆ Φ ⁻¹' T_prod := by
    intro z hz
    simp only [mem_iUnion, tubeSet, mem_image] at hz
    rcases hz with ⟨i, x, hx, rfl⟩
    have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := hx.1
    have hxc : ∀ b : Fin d', x b.succ ∈ Icc (0 : ℝ) δ := fun b =>
      hx.2 b.succ (fun e => Fin.succ_ne_zero b (Fin.ext e))
    have hs_nonneg : ∀ b : Fin d', 0 ≤ η * sTilde k (idx i b).val := fun b => by
      rw [sTilde_eq k (idx i b).val (idx i b).isLt]
      positivity
    have hs_le : ∀ b : Fin d', η * sTilde k (idx i b).val ≤ η := fun b => by
      rw [sTilde_eq k (idx i b).val (idx i b).isLt]
      have h1 : ((idx i b).val : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast le_of_lt (idx i b).isLt
      exact mul_le_of_le_one_right (le_of_lt hη) h1
    have hbd := tubeEquiv_bound_on_tube hd' (a := fun c => η * yTilde k (idx i c).val 0)
      hs_nonneg hs_le hη_ub hδ hδ1 hx0 hxc
    have hΦ_apply : Φ (tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
        (fun c => η * sTilde k (idx i c).val) x) =
        (tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
          (fun c => η * sTilde k (idx i c).val) x 0,
         fun c : Fin d' => tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
          (fun c => η * sTilde k (idx i c).val) x c.succ) := by
      ext <;> simp [Φ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [mem_preimage, hΦ_apply]
    simp only [T_prod, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, mem_iUnion,
      mem_setOf_eq]
    refine ⟨hbd.1, fun c => ⟨idx i c, ?_⟩⟩
    have hyc : η * yTilde k (idx i c).val 0 + η * sTilde k (idx i c).val *
        tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
          (fun c => η * sTilde k (idx i c).val) x 0 =
        η * yTilde k (idx i c).val (tubeEquiv (fun c => η * yTilde k (idx i c).val 0)
          (fun c => η * sTilde k (idx i c).val) x 0) := by
      unfold yTilde
      ring
    have hcc := hbd.2 c
    rw [hyc, abs_le] at hcc
    constructor <;> linarith
  refine le_trans (measure_mono hsub) ?_
  rw [hΦ.measure_preimage hT_meas.nullMeasurableSet]
  rw [Measure.volume_eq_prod ℝ (Fin d' → ℝ), Measure.prod_apply hT_meas]
  have hslice_eq : ∀ x₀ : ℝ,
      volume (Prod.mk x₀ ⁻¹' T_prod) =
        if x₀ ∈ Icc (0 : ℝ) (21 / 20) then (volume (sliceSet η k δ x₀)) ^ d' else 0 := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Icc (0 : ℝ) (21 / 20)
    · rw [if_pos hx₀]
      have hpre : Prod.mk x₀ ⁻¹' T_prod = Set.univ.pi (fun _ : Fin d' => sliceSet η k δ x₀) := by
        ext y
        simp only [T_prod, sliceSet, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true,
          hx₀, true_and, mem_iInter, mem_iUnion, mem_setOf_eq, mem_univ_pi, mem_Icc]
      rw [hpre, volume_pi_pi, Finset.prod_const, Finset.card_fin]
    · rw [if_neg hx₀]
      have hpre : Prod.mk x₀ ⁻¹' T_prod = ∅ := by
        ext y
        simp only [T_prod, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, hx₀,
          false_and, mem_empty_iff_false]
      rw [hpre, measure_empty]
  simp_rw [hslice_eq]
  have h_ite : (fun x₀ => if x₀ ∈ Icc (0 : ℝ) (21 / 20) then (volume (sliceSet η k δ x₀)) ^ d' else 0) =
      (Icc (0 : ℝ) (21 / 20)).indicator (fun x₀ => (volume (sliceSet η k δ x₀)) ^ d') := by
    ext x₀
    simp [Set.indicator]
  rw [h_ite, lintegral_indicator measurableSet_Icc]
  have hle_lint : ∫⁻ x₀ in Icc (0 : ℝ) (21 / 20), (volume (sliceSet η k δ x₀)) ^ d' ≤
      ∫⁻ _ in Icc (0 : ℝ) (21 / 20), (ENNReal.ofReal (4 * η / ((k : ℝ) + 1))) ^ d' := by
    refine setLIntegral_mono' measurableSet_Icc fun x₀ hx₀ => ?_
    exact pow_le_pow_left' (sliceSet_measure_le η k δ x₀ hη hk hδ hkδ hx₀.1 hx₀.2) d'
  refine le_trans hle_lint ?_
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]

end OMA.P_mo_491104

theorem OMA.solution : type_of% @OMA.S_mo_491104.main := by
  intro d hd
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hd' : 1 ≤ d' := by omega
  let η : ℝ := 1 / (10 * ((d' : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 20 := by
    unfold η
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
    linarith
  let C : ℝ := (21 / 20 : ℝ) * (256 : ℝ) ^ d'
  let δ₀ : ℝ := η ^ 2 / 256
  refine ⟨C, δ₀, by positivity, by positivity, fun δ hδ_pos hδ_lt => ?_⟩
  have hδ1 : δ ≤ 1 / 2 := by
    have : δ₀ < 1 / 2 := by unfold δ₀; nlinarith
    linarith
  let M : ℕ := Nat.floor (η / (16 * δ))
  have hM_ge2 : 2 ≤ M := by
    have hη32 : δ < η / 32 := by
      have : δ₀ ≤ η / 32 := by unfold δ₀; nlinarith
      linarith
    have h2 : (2 : ℝ) ≤ η / (16 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact Nat.le_floor h2
  let k : ℕ := Nat.log 2 M
  have hk_ge1 : 1 ≤ k := by
    have hmono : Nat.log 2 2 ≤ Nat.log 2 M := Nat.log_mono_right hM_ge2
    have h22 : Nat.log 2 2 = 1 := by decide
    omega
  have h2k_le : (2 : ℝ) ^ k * δ ≤ η / 16 := by
    have h1 : 2 ^ k ≤ M := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 ^ k : ℝ) ≤ η / (16 * δ) :=
      le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  have h2k_gt : η / 32 < (2 : ℝ) ^ k * δ := by
    have h1 : M < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have h2 : η / (16 * δ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
    have h4 : η / (16 * δ) < 2 * (2 : ℝ) ^ k := by
      rw [pow_succ'] at h3
      linarith
    rw [div_lt_iff₀ (by positivity)] at h4
    linarith
  have hk_log : 1 / ((k : ℝ) + 1) ≤ 2 / Real.log (1 / δ) := by
    have hlog_pos : 0 < Real.log (1 / δ) := by
      rw [Real.log_pos_iff (by positivity)]
      rw [one_lt_div hδ_pos]
      linarith
    have hlog_half : Real.log (1 / δ) / 2 < Real.log (η / (16 * δ)) := by
      have hsq : (16 / η) ^ 2 < 1 / δ := by
        have h1 : η ^ 2 / 256 = δ₀ := rfl
        rw [lt_div_iff₀ hδ_pos]
        have hlt : (16 / η) ^ 2 * δ < (16 / η) ^ 2 * δ₀ := by
          gcongr
        calc (16 / η) ^ 2 * δ < (16 / η) ^ 2 * (η ^ 2 / 256) := hlt
          _ = 1 := by field_simp; ring
      have hlog_sq := Real.log_lt_log (by positivity) hsq
      rw [Real.log_pow] at hlog_sq
      have hdiv_eq : Real.log (η / (16 * δ)) = Real.log (1 / δ) - Real.log (16 / η) := by
        rw [show η / (16 * δ) = (1 / δ) / (16 / η) by field_simp,
          Real.log_div (by positivity) (by positivity)]
      rw [hdiv_eq]
      push_cast at hlog_sq
      linarith
    have hpow_gt : η / (16 * δ) < (2 : ℝ) ^ (k + 1) := by
      have h1 : M < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
      have h2 : η / (16 * δ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast h1
      linarith
    have hlog_pow := Real.log_lt_log (by positivity) hpow_gt
    rw [Real.log_pow] at hlog_pow
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk1_gt : Real.log (1 / δ) / 2 < (k : ℝ) + 1 := by
      calc Real.log (1 / δ) / 2 < Real.log (η / (16 * δ)) := hlog_half
        _ < ((k + 1 : ℕ) : ℝ) * Real.log 2 := hlog_pow
        _ ≤ ((k + 1 : ℕ) : ℝ) * 1 := by gcongr
        _ = (k : ℝ) + 1 := by push_cast; ring
    rw [div_le_div_iff₀ (by positivity) hlog_pos]
    linarith
  let N : ℕ := 2 ^ k
  let m : ℕ := N ^ d'
  have hm_pos : 0 < m := by positivity
  let eqv : Fin m ≃ (Fin d' → Fin N) :=
    (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])).trans
      (Fintype.equivFin (Fin d' → Fin N)).symm
  let f : Fin m → (Space (d' + 1) ≃ᵢ Space (d' + 1)) := fun i =>
    OMA.P_mo_491104.tubeEquiv
      (fun c => η * OMA.P_mo_491104.yTilde k (eqv i c).val 0)
      (fun c => η * OMA.P_mo_491104.sTilde k (eqv i c).val)
  refine ⟨m, f, hm_pos, ?_, ?_⟩
  · -- Pairwise disjointness of shiftedTubeSet.
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hij_idx : eqv i ≠ eqv j := fun heq => hij (eqv.injective heq)
    have hne : ∃ c : Fin d', eqv i c ≠ eqv j c := by
      by_contra h
      push_neg at h
      exact hij_idx (funext h)
    rcases hne with ⟨c, hc⟩
    rcases hzi with ⟨x₁, hx₁, rfl⟩
    rcases hzj with ⟨x₂, hx₂, hz_eq⟩
    have hx₁0 : x₁ 0 ∈ Icc (2 : ℝ) 3 := hx₁.1
    have hx₁c : ∀ b : Fin d', x₁ b.succ ∈ Icc (0 : ℝ) δ := fun b =>
      hx₁.2 b.succ (fun e => Fin.succ_ne_zero b (Fin.ext e))
    have hx₂0 : x₂ 0 ∈ Icc (2 : ℝ) 3 := hx₂.1
    have hx₂c : ∀ b : Fin d', x₂ b.succ ∈ Icc (0 : ℝ) δ := fun b =>
      hx₂.2 b.succ (fun e => Fin.succ_ne_zero b (Fin.ext e))
    have hs_nonneg : ∀ (u : Fin d' → Fin N) (b : Fin d'),
        0 ≤ η * OMA.P_mo_491104.sTilde k (u b).val := fun u b => by
      rw [OMA.P_mo_491104.sTilde_eq k (u b).val (u b).isLt]
      positivity
    have hs_le : ∀ (u : Fin d' → Fin N) (b : Fin d'),
        η * OMA.P_mo_491104.sTilde k (u b).val ≤ η := fun u b => by
      rw [OMA.P_mo_491104.sTilde_eq k (u b).val (u b).isLt]
      have h1 : ((u b).val : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast le_of_lt (u b).isLt
      exact mul_le_of_le_one_right (le_of_lt hη_pos) h1
    have hbd₁ := OMA.P_mo_491104.tubeEquiv_bound_on_shifted hd'
      (a := fun b => η * OMA.P_mo_491104.yTilde k (eqv i b).val 0)
      (hs_nonneg (eqv i)) (hs_le (eqv i)) (le_of_lt hη_pos) (le_refl η) hδ_pos hx₁0 hx₁c
    have hbd₂ := OMA.P_mo_491104.tubeEquiv_bound_on_shifted hd'
      (a := fun b => η * OMA.P_mo_491104.yTilde k (eqv j b).val 0)
      (hs_nonneg (eqv j)) (hs_le (eqv j)) (le_of_lt hη_pos) (le_refl η) hδ_pos hx₂0 hx₂c
    set zpt := f i x₁
    have hpt_eq : f j x₂ = zpt := hz_eq
    have hzpt_ge : 197 / 100 ≤ zpt 0 := hbd₁.1
    have hclose₁ : |zpt c.succ - η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0)| ≤ 2 * δ := by
      have hy : η * OMA.P_mo_491104.yTilde k (eqv i c).val 0 +
          η * OMA.P_mo_491104.sTilde k (eqv i c).val * zpt 0 =
          η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0) := by
        unfold OMA.P_mo_491104.yTilde
        ring
      rw [← hy]
      exact hbd₁.2 c
    have hclose₂ : |zpt c.succ - η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0)| ≤ 2 * δ := by
      have hy : η * OMA.P_mo_491104.yTilde k (eqv j c).val 0 +
          η * OMA.P_mo_491104.sTilde k (eqv j c).val * zpt 0 =
          η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) := by
        unfold OMA.P_mo_491104.yTilde
        ring
      have h2 := hbd₂.2 c
      rw [hpt_eq, hy] at h2
      exact h2
    have hclose_diff :
        |η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) -
          η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0)| ≤ 4 * δ := by
      have := abs_sub_le (η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0))
        (zpt c.succ) (η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0))
      rw [abs_sub_comm (η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0)) (zpt c.succ)] at this
      linarith
    have hgap_gt : 4 * δ <
        |η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) -
          η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0)| := by
      have h_lt_or_gt : (eqv i c).val < (eqv j c).val ∨ (eqv j c).val < (eqv i c).val :=
        lt_or_gt_of_ne (fun h => hc (Fin.ext h))
      have hη_pow : 16 * δ ≤ η * (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
        linarith
      rcases h_lt_or_gt with hij_lt | hji_lt
      · have hg := OMA.P_mo_491104.yTilde_mono_gap k (eqv i c).val (eqv j c).val
          hk_ge1 hij_lt (eqv j c).isLt hzpt_ge
        have hg' : (2 / 5 : ℝ) * (η * (2 : ℝ)⁻¹ ^ k) ≤
            η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) -
              η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0) := by
          have := mul_le_mul_of_nonneg_left hg (le_of_lt hη_pos)
          linarith
        have hpos_diff : 4 * δ < η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) -
            η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0) := by linarith
        exact lt_of_lt_of_le hpos_diff (le_abs_self _)
      · have hg := OMA.P_mo_491104.yTilde_mono_gap k (eqv j c).val (eqv i c).val
          hk_ge1 hji_lt (eqv i c).isLt hzpt_ge
        have hg' : (2 / 5 : ℝ) * (η * (2 : ℝ)⁻¹ ^ k) ≤
            η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0) -
              η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) := by
          have := mul_le_mul_of_nonneg_left hg (le_of_lt hη_pos)
          linarith
        have hpos_diff : 4 * δ < η * OMA.P_mo_491104.yTilde k (eqv i c).val (zpt 0) -
            η * OMA.P_mo_491104.yTilde k (eqv j c).val (zpt 0) := by linarith
        rw [abs_sub_comm]
        exact lt_of_lt_of_le hpos_diff (le_abs_self _)
    linarith
  · -- Volume bound.
    have hvol_each : ∀ i : Fin m,
        volume (tubeSet hd δ (f i)) = ENNReal.ofReal (δ ^ d') := by
      intro i
      rw [tubeSet, OMA.P_mo_491104.volume_tubeEquiv_image _ _
        (OMA.P_mo_491104.baseTube_measurable hd δ),
        OMA.P_mo_491104.volume_baseTube hd (le_of_lt hδ_pos)]
    have hsum_vol : ∑ i : Fin m, volume (tubeSet hd δ (f i)) =
        ENNReal.ofReal (((2 : ℝ) ^ k * δ) ^ d') := by
      simp_rw [hvol_each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [m, N, Nat.cast_pow, Nat.cast_ofNat]
      rw [mul_pow]
    have hvol_union := OMA.P_mo_491104.volume_iUnion_tubeSet_le hd hd' hη_pos (le_refl η)
      hδ_pos hδ1 hk_ge1 h2k_le m eqv
    refine le_trans hvol_union ?_
    rw [hsum_vol, Nat.add_sub_cancel]
    have hlog_pos : 0 < Real.log (1 / δ) := by
      rw [Real.log_pos_iff (by positivity), one_lt_div hδ_pos]
      linarith
    have h_lhs_eq : ENNReal.ofReal (21 / 20) * (ENNReal.ofReal (4 * η / ((k : ℝ) + 1))) ^ d' =
        ENNReal.ofReal ((21 / 20 : ℝ) * (4 * η / ((k : ℝ) + 1)) ^ d') := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h_rhs_eq : ENNReal.ofReal (C / (Real.log (1 / δ)) ^ d') *
        ENNReal.ofReal (((2 : ℝ) ^ k * δ) ^ d') =
        ENNReal.ofReal ((C / (Real.log (1 / δ)) ^ d') * ((2 : ℝ) ^ k * δ) ^ d') := by
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [h_lhs_eq, h_rhs_eq]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 4 * η / ((k : ℝ) + 1) ≤ 8 * η / Real.log (1 / δ) := by
      calc 4 * η / ((k : ℝ) + 1) = 4 * η * (1 / ((k : ℝ) + 1)) := by ring
        _ ≤ 4 * η * (2 / Real.log (1 / δ)) := mul_le_mul_of_nonneg_left hk_log (by positivity)
        _ = 8 * η / Real.log (1 / δ) := by ring
    have h2 : (21 / 20 : ℝ) * (4 * η / ((k : ℝ) + 1)) ^ d' ≤
        (21 / 20 : ℝ) * (8 * η / Real.log (1 / δ)) ^ d' := by
      gcongr
    have h3 : (21 / 20 : ℝ) * (8 * η / Real.log (1 / δ)) ^ d' ≤
        (C / (Real.log (1 / δ)) ^ d') * ((2 : ℝ) ^ k * δ) ^ d' := by
      have h_id : (21 / 20 : ℝ) * (8 * η / Real.log (1 / δ)) ^ d' =
          (C / (Real.log (1 / δ)) ^ d') * (η / 32) ^ d' := by
        unfold C
        have hpow_eq : (8 * η) ^ d' = (256 : ℝ) ^ d' * (η / 32) ^ d' := by
          rw [← mul_pow]
          congr 1
          ring
        rw [div_pow, div_pow, hpow_eq]
        ring_nf
        norm_num
      rw [h_id]
      gcongr
    exact le_trans h2 h3
