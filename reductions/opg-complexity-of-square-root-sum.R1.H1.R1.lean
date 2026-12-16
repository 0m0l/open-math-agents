import OMAReductions.R_opg_complexity_of_square_root_sum_R1
import Mathlib

/-!
# Complexity of Square-Root Sum: Unconditional Galois-Norm Separation for `k = 0` and Length `≤ 2`

Refines `opg-complexity-of-square-root-sum.R1.H1` by proving unconditionally that a linear
exponent `3 * L + 6` in the encoded input length `L = (encodeInstance input).length` suffices
whenever `input.1 = 0` or `input.2.length ≤ 2`:
1. **`k = 0`**: if `∑ √a_i ≠ 0`, some `a_i ≥ 1`, hence `∑ √a_i ≥ 1`.
2. **Length `0`**: `k ≠ 0` gives `|k - 0| ≥ 1`.
3. **Length `1` (`[a]`)**: conjugate multiplication `|k - √a| * (k + √a) = |k^2 - a| ≥ 1`
   with `k + √a ≤ 2 ^ (L + 1)`.
4. **Length `2` (`[a, b]`)**: four-conjugate Galois norm
   `(k - √a - √b)(k - √a + √b)(k + √a - √b)(k + √a + √b) = (k^2 - a - b)^2 - 4ab`
   (handling `k = |√a - √b|` directly with gap `2√b ≥ 2` or `2√a ≥ 2`), giving
   `|k - (√a + √b)| * 2 ^ (3 * L + 6) ≥ 1`.

We then split the remaining `1 ≤ input.1` and `3 ≤ input.2.length` instances into `H1`
(`input.2.length = 3`) and `H2` (`4 ≤ input.2.length`).
-/

namespace OMA.R_opg_complexity_of_square_root_sum_R1_H1_R1

open OMA.S_opg_complexity_of_square_root_sum

private lemma encodePosNum_length_bound (p : PosNum) :
    (p : ℕ) < 2 ^ (Computability.encodePosNum p).length := by
  induction p with
  | one => decide
  | bit0 p ih =>
    simp only [PosNum.cast_bit0, Computability.encodePosNum, List.length_cons, pow_succ]
    omega
  | bit1 p ih =>
    simp only [PosNum.cast_bit1, Computability.encodePosNum, List.length_cons, pow_succ]
    omega

private lemma encodeNat_length_bound (n : ℕ) :
    n < 2 ^ (Computability.encodeNat n).length := by
  simp only [Computability.encodeNat]
  have hcast : (((n : Num) : ℕ)) = n := by simp
  rw [← hcast]
  cases (n : Num) with
  | zero => decide
  | pos p =>
    simpa [Computability.encodeNum] using encodePosNum_length_bound p

private lemma lt_two_pow_encodeNumber (n : ℕ) :
    n < 2 ^ (encodeNumber n).length := by
  have h1 : n < 2 ^ (Computability.encodeNat n).length := encodeNat_length_bound n
  have hlen : (Computability.encodeNat n).length ≤ (encodeNumber n).length := by
    simp [encodeNumber]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)

private lemma sqrt_nat_le_self (a : ℕ) : Real.sqrt (a : ℝ) ≤ (a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hsq : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
    have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h1

private lemma gap_k_zero (xs : List ℕ)
    (hne : (xs.map fun a : ℕ => Real.sqrt (a : ℝ)).sum ≠ 0) :
    (1 : ℝ) ≤ |(0 : ℝ) - (xs.map fun a : ℕ => Real.sqrt (a : ℝ)).sum| := by
  have hnn : ∀ l : List ℕ, 0 ≤ (l.map fun a : ℕ => Real.sqrt (a : ℝ)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
      linarith
  have hex : ∃ a ∈ xs, 1 ≤ a := by
    by_contra hall
    push Not at hall
    have hzero : (xs.map fun a : ℕ => Real.sqrt (a : ℝ)).sum = 0 := by
      have h0 : ∀ a ∈ xs, Real.sqrt (a : ℝ) = 0 := by
        intro a ha
        have : a = 0 := by have := hall a ha; omega
        simp [this]
      clear hne hall hnn
      induction xs with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [h0 a (by simp), zero_add]
        exact ih fun x hx => h0 x (by simp [hx])
    exact hne hzero
  obtain ⟨a, ha_mem, ha1⟩ := hex
  have hle : Real.sqrt (a : ℝ) ≤ (xs.map fun x : ℕ => Real.sqrt (x : ℝ)).sum := by
    have hmem' : Real.sqrt (a : ℝ) ∈ xs.map (fun x : ℕ => Real.sqrt (x : ℝ)) :=
      List.mem_map.mpr ⟨a, ha_mem, rfl⟩
    exact List.single_le_sum (fun r hr => by
      rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
      exact Real.sqrt_nonneg _) _ hmem'
  have h1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    simpa using Real.sqrt_le_sqrt haR
  have hs_pos : (1 : ℝ) ≤ (xs.map fun x : ℕ => Real.sqrt (x : ℝ)).sum := le_trans h1 hle
  rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)]
  exact hs_pos

private lemma gap_len_one (k a : ℕ)
    (hne : ([a].map fun x : ℕ => Real.sqrt (x : ℝ)).sum ≠ (k : ℝ)) :
    1 ≤ |(k : ℝ) - ([a].map fun x : ℕ => Real.sqrt (x : ℝ)).sum| *
      (2 : ℝ) ^ (3 * (encodeInstance (k, [a])).length + 6) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hne ⊢
  have hint_ne : (k : ℤ) ^ 2 - (a : ℤ) ≠ 0 := by
    intro h0
    have hR : ((k : ℝ) ^ 2 - (a : ℝ)) = 0 := by exact_mod_cast h0
    have hsq : (a : ℝ) = (k : ℝ) ^ 2 := by linarith
    apply hne
    rw [hsq, Real.sqrt_sq (Nat.cast_nonneg k)]
  have hint_ge1 : (1 : ℝ) ≤ |(k : ℝ) ^ 2 - (a : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(k : ℤ) ^ 2 - (a : ℤ)| := Int.one_le_abs hint_ne
    have h2 : (1 : ℝ) ≤ ((|(k : ℤ) ^ 2 - (a : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_natCast] using h2
  have hprod : |(k : ℝ) - Real.sqrt (a : ℝ)| * ((k : ℝ) + Real.sqrt (a : ℝ)) =
      |(k : ℝ) ^ 2 - (a : ℝ)| := by
    have hnn : 0 ≤ (k : ℝ) + Real.sqrt (a : ℝ) := by positivity
    rw [← abs_of_nonneg hnn, ← abs_mul]
    congr 1
    have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg a)
    nlinarith
  have hk_lt : k < 2 ^ (encodeInstance (k, [a])).length := by
    have h1 := lt_two_pow_encodeNumber k
    have hlen : (encodeNumber k).length ≤ (encodeInstance (k, [a])).length := by
      simp [encodeInstance]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)
  have ha_lt : a < 2 ^ (encodeInstance (k, [a])).length := by
    have h1 := lt_two_pow_encodeNumber a
    have hlen : (encodeNumber a).length ≤ (encodeInstance (k, [a])).length := by
      simp [encodeInstance]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)
  have hbound : (k : ℝ) + Real.sqrt (a : ℝ) ≤
      (2 : ℝ) ^ (3 * (encodeInstance (k, [a])).length + 6) := by
    set L := (encodeInstance (k, [a])).length
    have hkR : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk_lt.le
    have haR : (a : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast ha_lt.le
    have hsqrt : Real.sqrt (a : ℝ) ≤ (a : ℝ) := sqrt_nat_le_self a
    have hpow : (2 : ℝ) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (3 * L + 6) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 1) := by rw [pow_succ, mul_comm]
      rw [h1]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  calc (1 : ℝ) ≤ |(k : ℝ) ^ 2 - (a : ℝ)| := hint_ge1
    _ = |(k : ℝ) - Real.sqrt (a : ℝ)| * ((k : ℝ) + Real.sqrt (a : ℝ)) := hprod.symm
    _ ≤ |(k : ℝ) - Real.sqrt (a : ℝ)| * (2 : ℝ) ^ (3 * (encodeInstance (k, [a])).length + 6) :=
        mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

private lemma gap_len_two (k a b : ℕ)
    (hne : ([a, b].map fun x : ℕ => Real.sqrt (x : ℝ)).sum ≠ (k : ℝ)) :
    1 ≤ |(k : ℝ) - ([a, b].map fun x : ℕ => Real.sqrt (x : ℝ)).sum| *
      (2 : ℝ) ^ (3 * (encodeInstance (k, [a, b])).length + 6) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hne ⊢
  set L := (encodeInstance (k, [a, b])).length
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * L + 6) := one_le_pow₀ (by norm_num)
  by_cases hc1 : (k : ℝ) - Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) = 0
  · have hb_ne : b ≠ 0 := by
      intro hb0
      subst hb0
      simp only [Nat.cast_zero, Real.sqrt_zero, add_zero] at hc1 hne
      exact hne (by linarith)
    have hb1 : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := by
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb_ne
      simpa using Real.sqrt_le_sqrt this
    have hgap : (1 : ℝ) ≤ |(k : ℝ) - (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))| := by
      have heq : (k : ℝ) - (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) = -(2 * Real.sqrt (b : ℝ)) := by
        linarith
      rw [heq, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    nlinarith
  · by_cases hc2 : (k : ℝ) + Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ) = 0
    · have ha_ne : a ≠ 0 := by
        intro ha0
        subst ha0
        simp only [Nat.cast_zero, Real.sqrt_zero, zero_add, add_zero] at hc2 hne
        exact hne (by linarith)
      have ha1 : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha_ne
        simpa using Real.sqrt_le_sqrt this
      have hgap : (1 : ℝ) ≤ |(k : ℝ) - (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))| := by
        have heq : (k : ℝ) - (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) = -(2 * Real.sqrt (a : ℝ)) := by
          linarith
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        linarith
      nlinarith
    · have hc0 : (k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ) ≠ 0 := fun h => hne (by linarith)
      have hc3 : (k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≠ 0 := by
        intro h
        have hka : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsa : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
        have hsb : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
        exact hne (by linarith)
      have hgalois :
          ((k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) *
          ((k : ℝ) - Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) *
          ((k : ℝ) + Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) *
          ((k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) =
          ((k : ℝ) ^ 2 - (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ) := by
        have hsqa : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
        have hsqb : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
        calc ((k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) *
              ((k : ℝ) - Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) *
              ((k : ℝ) + Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)) *
              ((k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ))
            = (((k : ℝ) - Real.sqrt (a : ℝ)) ^ 2 - Real.sqrt (b : ℝ) ^ 2) *
              (((k : ℝ) + Real.sqrt (a : ℝ)) ^ 2 - Real.sqrt (b : ℝ) ^ 2) := by ring
          _ = (((k : ℝ) ^ 2 + Real.sqrt (a : ℝ) ^ 2 - Real.sqrt (b : ℝ) ^ 2) -
                2 * (k : ℝ) * Real.sqrt (a : ℝ)) *
              (((k : ℝ) ^ 2 + Real.sqrt (a : ℝ) ^ 2 - Real.sqrt (b : ℝ) ^ 2) +
                2 * (k : ℝ) * Real.sqrt (a : ℝ)) := by ring
          _ = ((k : ℝ) ^ 2 + Real.sqrt (a : ℝ) ^ 2 - Real.sqrt (b : ℝ) ^ 2) ^ 2 -
              4 * (k : ℝ) ^ 2 * Real.sqrt (a : ℝ) ^ 2 := by ring
          _ = ((k : ℝ) ^ 2 + (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (k : ℝ) ^ 2 * (a : ℝ) := by
              rw [hsqa, hsqb]
          _ = ((k : ℝ) ^ 2 - (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ) := by ring
      have hprod_ne : ((k : ℝ) ^ 2 - (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ) ≠ 0 := by
        rw [← hgalois]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hc1) hc2) hc3
      have hint_ne : ((k : ℤ) ^ 2 - (a : ℤ) - (b : ℤ)) ^ 2 - 4 * (a : ℤ) * (b : ℤ) ≠ 0 := by
        intro h0
        apply hprod_ne
        exact_mod_cast h0
      have hint_ge1 : (1 : ℝ) ≤
          |((k : ℝ) ^ 2 - (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ)| := by
        have h1 : (1 : ℤ) ≤
            |((k : ℤ) ^ 2 - (a : ℤ) - (b : ℤ)) ^ 2 - 4 * (a : ℤ) * (b : ℤ)| :=
          Int.one_le_abs hint_ne
        have h2 : (1 : ℝ) ≤
            ((|((k : ℤ) ^ 2 - (a : ℤ) - (b : ℤ)) ^ 2 - 4 * (a : ℤ) * (b : ℤ)| : ℤ) : ℝ) := by
          exact_mod_cast h1
        simpa only [Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast] using h2
      have hk_lt : k < 2 ^ L := by
        have h1 := lt_two_pow_encodeNumber k
        have hlen : (encodeNumber k).length ≤ L := by simp [L, encodeInstance]
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)
      have ha_lt : a < 2 ^ L := by
        have h1 := lt_two_pow_encodeNumber a
        have hlen : (encodeNumber a).length ≤ L := by simp [L, encodeInstance]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)
      have hb_lt : b < 2 ^ L := by
        have h1 := lt_two_pow_encodeNumber b
        have hlen : (encodeNumber b).length ≤ L := by simp [L, encodeInstance]; omega
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hlen)
      have hM : (k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by
        have hkR : (k : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hk_lt.le
        have haR : (a : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast ha_lt.le
        have hbR : (b : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hb_lt.le
        have hsa : Real.sqrt (a : ℝ) ≤ (a : ℝ) := sqrt_nat_le_self a
        have hsb : Real.sqrt (b : ℝ) ≤ (b : ℝ) := sqrt_nat_le_self b
        have h4 : (2 : ℝ) ^ (L + 2) = 4 * (2 : ℝ) ^ L := by ring
        linarith
      have hnn_k : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnn_a : 0 ≤ Real.sqrt (a : ℝ) := Real.sqrt_nonneg _
      have hnn_b : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      have hb1 : |(k : ℝ) - Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)| ≤ (2 : ℝ) ^ (L + 2) := by
        rw [abs_le]; constructor <;> linarith
      have hb2 : |(k : ℝ) + Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| ≤ (2 : ℝ) ^ (L + 2) := by
        rw [abs_le]; constructor <;> linarith
      have hb3 : |(k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)| ≤ (2 : ℝ) ^ (L + 2) := by
        rw [abs_le]; constructor <;> linarith
      have hsub_eq : (k : ℝ) - (Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)) =
          (k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ) := by ring
      rw [hsub_eq]
      have hpow3 : ((2 : ℝ) ^ (L + 2)) * ((2 : ℝ) ^ (L + 2)) * ((2 : ℝ) ^ (L + 2)) =
          (2 : ℝ) ^ (3 * L + 6) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc (1 : ℝ)
          ≤ |((k : ℝ) ^ 2 - (a : ℝ) - (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ)| := hint_ge1
        _ = |(k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| *
            |(k : ℝ) - Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)| *
            |(k : ℝ) + Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| *
            |(k : ℝ) + Real.sqrt (a : ℝ) + Real.sqrt (b : ℝ)| := by
              rw [← hgalois, abs_mul, abs_mul, abs_mul]
        _ ≤ |(k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| *
            ((2 : ℝ) ^ (L + 2)) * ((2 : ℝ) ^ (L + 2)) * ((2 : ℝ) ^ (L + 2)) := by
              gcongr
        _ = |(k : ℝ) - Real.sqrt (a : ℝ) - Real.sqrt (b : ℝ)| * (2 : ℝ) ^ (3 * L + 6) := by
              rw [← hpow3]; ring

/-- Three-radicand square-root sum separation with positive integer threshold (`1 ≤ k`). -/
def H1 : Prop :=
  ∃ p : Polynomial ℕ, ∀ input : ℕ × List ℕ,
    1 ≤ input.1 → input.2.length = 3 →
    (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≠ (input.1 : ℝ) →
      1 ≤ |(input.1 : ℝ) - (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum| *
        (2 : ℝ) ^ (p.eval (encodeInstance input).length)

/-- General square-root sum separation for `4` or more radicands with positive threshold (`1 ≤ k`). -/
def H2 : Prop :=
  ∃ p : Polynomial ℕ, ∀ input : ℕ × List ℕ,
    1 ≤ input.1 → 4 ≤ input.2.length →
    (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum ≠ (input.1 : ℝ) →
      1 ≤ |(input.1 : ℝ) - (input.2.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum| *
        (2 : ℝ) ^ (p.eval (encodeInstance input).length)

theorem main : H1 → H2 → OMA.R_opg_complexity_of_square_root_sum_R1.H1 := by
  rintro ⟨p1, hp1⟩ ⟨p2, hp2⟩
  let p0 : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 6
  let P : Polynomial ℕ := p0 + p1 + p2
  have hP0 : ∀ L : ℕ, 3 * L + 6 ≤ P.eval L := fun L => by
    simp only [P, p0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hP1 : ∀ L : ℕ, p1.eval L ≤ P.eval L := fun L => by
    simp only [P, Polynomial.eval_add]
    omega
  have hP2 : ∀ L : ℕ, p2.eval L ≤ P.eval L := fun L => by
    simp only [P, Polynomial.eval_add]
    omega
  refine ⟨P, ?_⟩
  rintro ⟨k, xs⟩ hne
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hgap := gap_k_zero xs (by simpa using hne)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (P.eval (encodeInstance (0, xs)).length) :=
      one_le_pow₀ (by norm_num)
    dsimp only
    rw [Nat.cast_zero]
    nlinarith
  · match xs with
    | [] =>
      simp only [List.map_nil, List.sum_nil, sub_zero]
      rw [abs_of_nonneg (Nat.cast_nonneg k)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (P.eval (encodeInstance (k, [])).length) :=
        one_le_pow₀ (by norm_num)
      nlinarith
    | [a] =>
      have h1 := gap_len_one k a hne
      have hmono : (2 : ℝ) ^ (3 * (encodeInstance (k, [a])).length + 6) ≤
          (2 : ℝ) ^ (P.eval (encodeInstance (k, [a])).length) :=
        pow_le_pow_right₀ (by norm_num) (hP0 _)
      exact h1.trans (mul_le_mul_of_nonneg_left hmono (abs_nonneg _))
    | [a, b] =>
      have h2 := gap_len_two k a b hne
      have hmono : (2 : ℝ) ^ (3 * (encodeInstance (k, [a, b])).length + 6) ≤
          (2 : ℝ) ^ (P.eval (encodeInstance (k, [a, b])).length) :=
        pow_le_pow_right₀ (by norm_num) (hP0 _)
      exact h2.trans (mul_le_mul_of_nonneg_left hmono (abs_nonneg _))
    | a :: b :: c :: rest =>
      by_cases hrest : rest = []
      · subst hrest
        have h3 := hp1 (k, [a, b, c]) hkpos rfl hne
        have hmono : (2 : ℝ) ^ (p1.eval (encodeInstance (k, [a, b, c])).length) ≤
            (2 : ℝ) ^ (P.eval (encodeInstance (k, [a, b, c])).length) :=
          pow_le_pow_right₀ (by norm_num) (hP1 _)
        exact h3.trans (mul_le_mul_of_nonneg_left hmono (abs_nonneg _))
      · have hlen4 : 4 ≤ (a :: b :: c :: rest).length := by
          cases rest with
          | nil => exact (hrest rfl).elim
          | cons d ds => simp
        have h4 := hp2 (k, a :: b :: c :: rest) hkpos hlen4 hne
        have hmono : (2 : ℝ) ^ (p2.eval (encodeInstance (k, a :: b :: c :: rest)).length) ≤
            (2 : ℝ) ^ (P.eval (encodeInstance (k, a :: b :: c :: rest)).length) :=
          pow_le_pow_right₀ (by norm_num) (hP2 _)
        exact h4.trans (mul_le_mul_of_nonneg_left hmono (abs_nonneg _))

end OMA.R_opg_complexity_of_square_root_sum_R1_H1_R1
