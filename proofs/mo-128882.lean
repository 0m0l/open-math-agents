import OMAStatements.S_mo_128882

open Nat

namespace OMA.S_mo_128882.Sol

noncomputable def ind (S : Set ℕ) (k : ℕ) : ℕ := by
  classical exact if k ∈ S then 1 else 0

theorem ind_le_one (S : Set ℕ) (k : ℕ) : ind S k ≤ 1 := by
  unfold ind; split_ifs <;> simp

theorem ind_of_mem {S : Set ℕ} {k : ℕ} (h : k ∈ S) : ind S k = 1 := by
  unfold ind; simp [h]

theorem ind_of_notMem {S : Set ℕ} {k : ℕ} (h : k ∉ S) : ind S k = 0 := by
  unfold ind; simp [h]

theorem summable_bin {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) :
    Summable fun k => (d k : ℝ) / 2 ^ k := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) summable_geometric_two
  have h1 : (d k : ℝ) ≤ 1 := by exact_mod_cast hd k
  rw [div_pow, one_pow]
  gcongr

/-- Splitting `2^n x` into its integer part and its fractional tail. -/
theorem two_pow_mul_eq {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    (2 : ℝ) ^ n * ∑' k, (d k : ℝ) / 2 ^ k =
      ((∑ k ∈ Finset.range (n + 1), d k * 2 ^ (n - k) : ℕ) : ℝ) +
        ∑' j, (d (j + (n + 1)) : ℝ) / 2 ^ (j + 1) := by
  rw [← (summable_bin hd).sum_add_tsum_nat_add (n + 1), mul_add, Finset.mul_sum, ← tsum_mul_left]
  congr 1
  · push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [pow_sub₀ (2 : ℝ) two_ne_zero hkn]
    field_simp
  · congr 1
    funext j
    rw [show j + (n + 1) = (j + 1) + n by ring, pow_add]
    field_simp

theorem tail_nonneg (d : ℕ → ℕ) (n : ℕ) : 0 ≤ ∑' j, (d (j + (n + 1)) : ℝ) / 2 ^ (j + 1) :=
  tsum_nonneg fun j => by positivity

theorem tail_lt_one {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) {n k : ℕ} (hk : n < k) (hk0 : d k = 0) :
    ∑' j, (d (j + (n + 1)) : ℝ) / 2 ^ (j + 1) < 1 := by
  have hg := tsum_geometric_two' 1
  calc ∑' j, (d (j + (n + 1)) : ℝ) / 2 ^ (j + 1) < ∑' j : ℕ, (1 : ℝ) / 2 / 2 ^ j := by
        apply Summable.tsum_lt_tsum_of_nonneg (i := k - (n + 1))
        · intro j; positivity
        · intro j
          have h1 : (d (j + (n + 1)) : ℝ) ≤ 1 := by exact_mod_cast hd _
          rw [pow_succ, div_div, mul_comm (2 : ℝ) _]
          gcongr
        · rw [show k - (n + 1) + (n + 1) = k by omega, hk0]
          push_cast; rw [zero_div]; positivity
        · exact summable_geometric_two' 1
    _ = 1 := hg

theorem nat_sum_mod_two {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), d k * 2 ^ (n - k)) % 2 = d n := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have h2 : 2 ∣ ∑ k ∈ Finset.range n, d k * 2 ^ (n - k) := by
    apply Finset.dvd_sum
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    apply Dvd.dvd.mul_left
    exact dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := h2
  rw [hm]
  have := hd n
  omega

/-- Floor of `2^n x` for a binary expansion whose digits are not eventually all one. -/
theorem floor_two_pow_mul {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (hgap : ∀ n, ∃ k, n < k ∧ d k = 0)
    (n : ℕ) : ⌊(2 : ℝ) ^ n * ∑' k, (d k : ℝ) / 2 ^ k⌋ =
      ((∑ k ∈ Finset.range (n + 1), d k * 2 ^ (n - k) : ℕ) : ℤ) := by
  obtain ⟨k, hk, hk0⟩ := hgap n
  rw [Int.floor_eq_iff, two_pow_mul_eq hd n]
  have h0 := tail_nonneg d n
  have h1 := tail_lt_one hd hk hk0
  push_cast
  constructor <;> linarith

/-- Digit extraction: the n-th binary digit of `x = ∑ d k / 2^k` is `d n`. -/
theorem digit_eq {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1) (hgap : ∀ n, ∃ k, n < k ∧ d k = 0) (n : ℕ) :
    ⌊(2 : ℝ) ^ n * ∑' k, (d k : ℝ) / 2 ^ k⌋ % 2 = d n := by
  rw [floor_two_pow_mul hd hgap n]
  exact_mod_cast nat_sum_mod_two hd n

theorem nat_floor_two_pow_mul_mod {d : ℕ → ℕ} (hd : ∀ k, d k ≤ 1)
    (hgap : ∀ n, ∃ k, n < k ∧ d k = 0) (n : ℕ) :
    ⌊(2 : ℝ) ^ n * ∑' k, (d k : ℝ) / 2 ^ k⌋₊ % 2 = d n := by
  have h := floor_two_pow_mul hd hgap n
  have h2 : ⌊(2 : ℝ) ^ n * ∑' k, (d k : ℝ) / 2 ^ k⌋₊ =
      ∑ k ∈ Finset.range (n + 1), d k * 2 ^ (n - k) := by
    rw [← Int.floor_toNat, h, Int.toNat_natCast]
  rw [h2]; exact nat_sum_mod_two hd n

/-- A sum over an injective sequence of exponents is the binary number with digit set its range. -/
theorem tsum_inv_two_pow_eq {a : ℕ → ℕ} (ha : Function.Injective a) :
    ∑' i, (1 : ℝ) / 2 ^ a i = ∑' k, (ind (Set.range a) k : ℝ) / 2 ^ k := by
  rw [← ha.tsum_eq (f := fun k => (ind (Set.range a) k : ℝ) / 2 ^ k)]
  · congr 1; funext i; rw [ind_of_mem (Set.mem_range_self i)]; simp
  · intro k hk
    by_contra hn
    apply hk
    simp [ind_of_notMem hn]

theorem gap_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (hg : ∀ i, 1 ≤ i → a i + 1 < a (i + 1))
    (n : ℕ) : ∃ k, n < k ∧ k ∉ Set.range a := by
  refine ⟨a (n + 1) + 1, ?_, ?_⟩
  · have := ha.id_le (n + 1); simp at this; omega
  · rintro ⟨j, hj⟩
    have h1 : n + 1 < j := by
      rw [← ha.lt_iff_lt]; omega
    have h2 : a (n + 1 + 1) ≤ a j := ha.monotone (by omega)
    have h3 := hg (n + 1) (by omega)
    omega

/-- Digits of `∑ 1/2^(a i)` for exponents with gaps: digit n is one iff n is some `a i`. -/
theorem digit_tsum_strictMono {a : ℕ → ℕ} (ha : StrictMono a)
    (hg : ∀ i, 1 ≤ i → a i + 1 < a (i + 1)) (n : ℕ) :
    ⌊(2 : ℝ) ^ n * ∑' i, (1 : ℝ) / 2 ^ a i⌋ % 2 = 1 ↔ n ∈ Set.range a := by
  rw [tsum_inv_two_pow_eq ha.injective,
    digit_eq (ind_le_one _) (fun m => ?_) n]
  · by_cases h : n ∈ Set.range a
    · simp [ind_of_mem h, h]
    · simp [ind_of_notMem h, h]
  · obtain ⟨k, hk, hk'⟩ := gap_of_strictMono ha hg m
    exact ⟨k, hk, ind_of_notMem hk'⟩

/-- Main guess 1: `x = ∑ 2^(-2^i)`; the n-th binary digit is 1 iff n is a power of two. -/
theorem main_pow_two (n : ℕ) :
    ⌊(2 : ℝ) ^ n * ∑' i : ℕ, (1 : ℝ) / 2 ^ (2 ^ i)⌋ % 2 = 1 ↔ ∃ i, 2 ^ i = n := by
  have ha : StrictMono fun i : ℕ => 2 ^ i := fun a b h => Nat.pow_lt_pow_right (by norm_num) h
  exact digit_tsum_strictMono ha (fun i hi => by
    have : 1 < 2 ^ i := Nat.one_lt_two_pow (by omega)
    show 2 ^ i + 1 < 2 ^ (i + 1)
    rw [pow_succ]; omega) n

theorem nat_digit (n : ℕ) :
    ⌊(2 : ℝ) ^ n * ∑' i : ℕ, (1 : ℝ) / 2 ^ (2 ^ i)⌋₊ % 2 =
      ind (Set.range fun i : ℕ => 2 ^ i) n := by
  have ha : StrictMono fun i : ℕ => 2 ^ i := fun a b h => Nat.pow_lt_pow_right (by norm_num) h
  have hg : ∀ i, 1 ≤ i → (fun i : ℕ => 2 ^ i) i + 1 < (fun i : ℕ => 2 ^ i) (i + 1) := fun i hi => by
    have : 1 < 2 ^ i := Nat.one_lt_two_pow (by omega)
    show 2 ^ i + 1 < 2 ^ (i + 1)
    rw [pow_succ]; omega
  rw [tsum_inv_two_pow_eq ha.injective]
  apply nat_floor_two_pow_mul_mod (ind_le_one _)
  intro m
  obtain ⟨k, hk, hk'⟩ := gap_of_strictMono ha hg m
  exact ⟨k, hk, ind_of_notMem hk'⟩

end OMA.S_mo_128882.Sol

open OMA.S_mo_128882.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_128882.main := by
  classical
  intro n
  have e : OMA.S_mo_128882.liouvilleConst = ∑' i : ℕ, (1 : ℝ) / 2 ^ (2 ^ i) := by
    unfold OMA.S_mo_128882.liouvilleConst
    congr 1; funext i; rw [div_pow, one_pow]
  unfold OMA.S_mo_128882.binDigit
  rw [e, mul_comm, nat_digit]
  by_cases h : ∃ k : ℕ, n + 1 = 2 ^ k
  · rw [if_pos h]; apply ind_of_mem; obtain ⟨k, hk⟩ := h; exact ⟨k, hk.symm⟩
  · rw [if_neg h]; apply ind_of_notMem; rintro ⟨k, hk⟩; exact h ⟨k, hk.symm⟩
