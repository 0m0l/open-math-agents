import OMAReductions.R_mse_3206134_R1_H2_R1
import Mathlib

/-!
Sub-reduction of the odd-step five-multiple palindrome problem `mse-3206134.R1.H2.R1.H3`

We eliminate all products below `10 ^ 16` (`H1`) and all infinite families where either
the narrow-step center bracket or the wide-step factorial-power bracket confines the
leading one or two decimal digits of the product to a residue incompatible with
`4 ∣ P` and `P % 5 = a ^ n % 5` (`H2`). For the remaining open narrow-step (`H3`) and
wide-step (`H4`) branches at `10 ^ 16 ≤ P`, we derive the exact modular and prefix
invariants: `16 ∣ P`, `4 ∣ n → P % 10 = 6`, `2 ∣ n → P % 10 = 4 ∨ P % 10 = 6`,
`5 ∣ n → P % 25 = a ^ n % 25`, `20 ∣ n → P % 100 = 76`, and two-digit palindrome
prefix compatibility.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1

open Finset OMA.S_mse_3206134

/-- No odd-step five-multiple progression yields a palindrome in `[10 ^ 12, 10 ^ 16)`. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 12 ≤ P → P < 10 ^ 16 → ¬ IsPalindrome P

/-- No progression in the `d % 10 = 5` regime with a forbidden leading-digit band is a palindrome. -/
def H2 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 16 ≤ P →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P →
    P % 2 = 0 →
    P % 5 = a ^ n % 5 →
    (∃ k u : ℕ,
      ((1 ≤ u ∧ u < 10 ∧ (u % 2 = 1 ∨ u % 5 ≠ a ^ n % 5)) ∨
       (10 ≤ u ∧ u < 100 ∧
         ((10 * (u % 10) + u / 10) % 4 ≠ 0 ∨ (10 * (u % 10) + u / 10) % 5 ≠ a ^ n % 5))) ∧
      ((((n - 1) * d - 1) ^ 2 < 4 * a ∧
        2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n ∧
        (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k) ∨
       (u * 10 ^ k ≤ a * Nat.factorial (n - 1) * d ^ (n - 1) ∧
        a * Nat.factorial (n - 1) * (d + a) ^ (n - 1) < (u + 1) * 10 ^ k))) →
    ¬ IsPalindrome P

/-- Remaining narrow-step branch (`((n - 1) * d - 1) ^ 2 < 4 * a`) at `10 ^ 16 ≤ P`. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    ((n - 1) * d - 1) ^ 2 < 4 * a →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 16 ≤ P →
    17 ≤ (Nat.digits 10 P).length →
    (2 * a + (n - 1) * d - 1) ^ n < 2 ^ n * P →
    2 ^ n * P < (2 * a + (n - 1) * d) ^ n →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P →
    16 ∣ P →
    P % 2 = 0 →
    P % 5 = a ^ n % 5 →
    (2 ∣ n → P % 10 = 4 ∨ P % 10 = 6) →
    (4 ∣ n → P % 10 = 6) →
    (5 ∣ n → P % 25 = a ^ n % 25) →
    (20 ∣ n → P % 100 = 76) →
    (∀ k : ℕ, Nat.ofDigits 10 ((Nat.digits 10 P).reverse.take k) = P % 10 ^ k) →
    (Even (Nat.digits 10 P).length → ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome P

/-- Remaining wide-step branch (`4 * a ≤ ((n - 1) * d - 1) ^ 2`) at `10 ^ 16 ≤ P`. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 16 ≤ P →
    17 ≤ (Nat.digits 10 P).length →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P →
    16 ∣ P →
    P % 2 = 0 →
    P % 5 = a ^ n % 5 →
    (2 ∣ n → P % 10 = 4 ∨ P % 10 = 6) →
    (4 ∣ n → P % 10 = 6) →
    (5 ∣ n → P % 25 = a ^ n % 25) →
    (20 ∣ n → P % 100 = 76) →
    (∀ k : ℕ, Nat.ofDigits 10 ((Nat.digits 10 P).reverse.take k) = P % 10 ^ k) →
    (Even (Nat.digits 10 P).length → ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome P

private theorem pair_upper (first left right : ℕ) :
    (2 * (first + left)) * (2 * (first + right)) ≤ (2 * first + (left + right)) ^ 2 := by
  have over_int : (2 * ((first : ℤ) + left)) * (2 * ((first : ℤ) + right)) ≤
      (2 * (first : ℤ) + ((left : ℤ) + right)) ^ 2 := by
    nlinarith only [sq_nonneg ((left : ℤ) - right)]
  exact_mod_cast over_int

private theorem pair_lower (first left right predecessor : ℕ)
    (parts : left + right = predecessor + 1) (narrow : predecessor ^ 2 < 4 * first) :
    (2 * first + predecessor) ^ 2 < (2 * (first + left)) * (2 * (first + right)) := by
  calc
    (2 * first + predecessor) ^ 2 = 4 * first ^ 2 + 4 * first * predecessor + predecessor ^ 2 := by ring
    _ < 4 * first ^ 2 + 4 * first * predecessor + 4 * first := by omega
    _ = 4 * first * (first + (left + right)) := by rw [parts]; ring
    _ ≤ (2 * (first + left)) * (2 * (first + right)) := by nlinarith only [Nat.zero_le (left * right)]

theorem center_bracket (length first step : ℕ) (long : 2 ≤ length)
    (first_pos : 0 < first) (step_pos : 0 < step)
    (narrow : ((length - 1) * step - 1) ^ 2 < 4 * first) :
    let center := 2 * first + (length - 1) * step
    let scaled := 2 ^ length * ∏ index ∈ range length, (first + index * step)
    (center - 1) ^ length < scaled ∧ scaled < center ^ length := by
  let span := (length - 1) * step
  let center := 2 * first + span
  let scaled := 2 ^ length * ∏ index ∈ range length, (first + index * step)
  let factor (index : ℕ) := 2 * (first + index * step)
  let paired (index : ℕ) := factor index * factor (length - 1 - index)
  have span_pos : 0 < span := Nat.mul_pos (by omega) step_pos
  have split (index : ℕ) (hi : index ∈ range length) :
      index * step + (length - 1 - index) * step = span := by
    have within := mem_range.mp hi
    rw [← Nat.add_mul, show index + (length - 1 - index) = length - 1 by omega]
  have lower (index : ℕ) (hi : index ∈ range length) : (center - 1) ^ 2 < paired index := by
    have parts := split index hi
    have pred : center - 1 = 2 * first + (span - 1) := by dsimp only [center]; omega
    rw [pred]
    exact pair_lower first _ _ (span - 1) (by omega) narrow
  have upper (index : ℕ) (hi : index ∈ range length) : paired index ≤ center ^ 2 := by
    dsimp only [paired, factor, center]
    rw [← split index hi]
    exact pair_upper first _ _
  have strict : paired 0 < center ^ 2 := by
    change 2 * (first + 0 * step) * (2 * (first + (length - 1 - 0) * step)) < center ^ 2
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    change 2 * first * (2 * (first + span)) < (2 * first + span) ^ 2
    have square_pos : 0 < span ^ 2 := by positivity
    nlinarith only [square_pos]
  have doubled : ∏ index ∈ range length, factor index = scaled := by
    simp only [factor, scaled, prod_mul_distrib, prod_const, card_range]
  have pairs : ∏ index ∈ range length, paired index = scaled ^ 2 := by
    change (∏ index ∈ range length, factor index * factor (length - 1 - index)) = scaled ^ 2
    rw [prod_mul_distrib, prod_range_reflect, doubled, pow_two]
  have zero_mem : 0 ∈ range length := mem_range.mpr (by omega)
  have previous_pos : 0 < center - 1 := by dsimp only [center]; omega
  have lower_product := prod_lt_prod_of_nonempty (s := range length)
    (f := fun _ => (center - 1) ^ 2) (g := paired) (fun _ _ => by positivity) lower ⟨0, zero_mem⟩
  have upper_product := prod_lt_prod (s := range length) (f := paired) (g := fun _ => center ^ 2)
    (fun index _ => by dsimp [paired, factor]; positivity) upper ⟨0, zero_mem, strict⟩
  have exchange (base : ℕ) : (base ^ 2) ^ length = (base ^ length) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 length]
  rw [prod_const, card_range, exchange, pairs] at lower_product
  rw [pairs, prod_const, card_range, exchange] at upper_product
  change (center - 1) ^ length < scaled ∧ scaled < center ^ length
  constructor
  · by_contra! contrary
    exact (not_le_of_gt lower_product) (Nat.pow_le_pow_left contrary 2)
  · by_contra! contrary
    exact (not_le_of_gt upper_product) (Nat.pow_le_pow_left contrary 2)

theorem seventeen_le_digits_length {m : ℕ} (hm : 10 ^ 16 ≤ m) :
    17 ≤ (Nat.digits 10 m).length := by
  by_contra h
  have hle : (Nat.digits 10 m).length ≤ 16 := by omega
  rw [Nat.digits_length_le_iff (by decide : 1 < 10) m] at hle
  omega

theorem sixteen_dvd_of_legendre {n P : ℕ} (hn : 6 ≤ n)
    (hleg : 2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P) : 16 ∣ P := by
  have hsub : range 2 ⊆ range n := range_mono (by omega)
  have hsum_le : (∑ m ∈ range 2, n / 2 ^ (m + 1)) ≤ ∑ m ∈ range n, n / 2 ^ (m + 1) :=
    sum_le_sum_of_subset hsub
  have hval : ∑ m ∈ range 2, n / 2 ^ (m + 1) = n / 2 + n / 4 := by
    rw [sum_range_succ, sum_range_one]
    simp
  have hfour : 4 ≤ ∑ m ∈ range n, n / 2 ^ (m + 1) := by omega
  exact (Nat.pow_dvd_pow 2 hfour).trans hleg

theorem mod_ten_even_n {n a P : ℕ} (ha5 : a % 5 ≠ 0) (hp2 : P % 2 = 0)
    (hp5 : P % 5 = a ^ n % 5) (hn2 : 2 ∣ n) : P % 10 = 4 ∨ P % 10 = 6 := by
  obtain ⟨q, rfl⟩ := hn2
  have hpow : a ^ (2 * q) = (a ^ q) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  have hq5 : (a ^ q) % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ a ^ q := Nat.dvd_of_mod_eq_zero hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow hd))
  have hsq : ∀ x : Fin 5, x.val ≠ 0 → (x.val ^ 2) % 5 = 1 ∨ (x.val ^ 2) % 5 = 4 := by decide
  let x : Fin 5 := ⟨(a ^ q) % 5, Nat.mod_lt _ (by decide)⟩
  have hres := hsq x hq5
  have hcong : x.val ^ 2 ≡ (a ^ q) ^ 2 [MOD 5] := (Nat.mod_modEq (a ^ q) 5).pow 2
  unfold Nat.ModEq at hcong
  rw [← hpow] at hcong
  have hmod5 : P % 5 = 1 ∨ P % 5 = 4 := by
    rw [hp5, ← hcong]
    exact hres
  omega

theorem mod_ten_four_dvd_n {n a P : ℕ} (ha5 : a % 5 ≠ 0) (hp2 : P % 2 = 0)
    (hp5 : P % 5 = a ^ n % 5) (hn4 : 4 ∣ n) : P % 10 = 6 := by
  obtain ⟨q, rfl⟩ := hn4
  have hpow : a ^ (4 * q) = (a ^ q) ^ 4 := by rw [Nat.mul_comm, pow_mul]
  have hq5 : (a ^ q) % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ a ^ q := Nat.dvd_of_mod_eq_zero hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow hd))
  have hquad : ∀ x : Fin 5, x.val ≠ 0 → (x.val ^ 4) % 5 = 1 := by decide
  let x : Fin 5 := ⟨(a ^ q) % 5, Nat.mod_lt _ (by decide)⟩
  have hres := hquad x hq5
  have hcong : x.val ^ 4 ≡ (a ^ q) ^ 4 [MOD 5] := (Nat.mod_modEq (a ^ q) 5).pow 4
  unfold Nat.ModEq at hcong
  rw [← hpow] at hcong
  have hmod5 : P % 5 = 1 := by
    rw [hp5, ← hcong]
    exact hres
  omega

private theorem block_five_mod_25 (b d : ℕ) (hd5 : d % 5 = 0) :
    (∏ j ∈ range 5, (b + j * d)) ≡ b ^ 5 [MOD 25] := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hd5
  have hprod : ∏ j ∈ range 5, (b + j * (5 * t)) =
      b * (b + 5 * t) * (b + 2 * (5 * t)) * (b + 3 * (5 * t)) * (b + 4 * (5 * t)) := by
    simp [prod_range_succ]
  have hexp : b * (b + 5 * t) * (b + 2 * (5 * t)) * (b + 3 * (5 * t)) * (b + 4 * (5 * t)) =
      b ^ 5 + (2 * b ^ 4 * t + 35 * b ^ 3 * t ^ 2 + 250 * b ^ 2 * t ^ 3 + 600 * b * t ^ 4) * 25 := by
    ring
  unfold Nat.ModEq
  rw [hprod, hexp, Nat.add_mul_mod_self_right]

theorem prod_mod_25_of_five_dvd (n a d : ℕ) (hd5 : d % 5 = 0) (hn5 : 5 ∣ n) :
    (∏ i ∈ range n, (a + i * d)) % 25 = a ^ n % 25 := by
  obtain ⟨q, rfl⟩ := hn5
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd5
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_add, Nat.mul_one, prod_range_add]
    have hblock : (∏ j ∈ range 5, (a + (5 * q + j) * d)) ≡ (a + 5 * q * d) ^ 5 [MOD 25] := by
      have hrewrite : (∏ j ∈ range 5, (a + (5 * q + j) * d)) =
          ∏ j ∈ range 5, ((a + 5 * q * d) + j * d) := by
        refine prod_congr rfl fun j _ => ?_
        ring
      rw [hrewrite]
      exact block_five_mod_25 (a + 5 * q * d) d hd5
    have hshift : (a + 5 * q * d) ≡ a [MOD 25] := by
      rw [ht]
      have hs : a + 5 * q * (5 * t) = a + (q * t) * 25 := by ring
      unfold Nat.ModEq
      rw [hs, Nat.add_mul_mod_self_right]
    have hblock' : (∏ j ∈ range 5, (a + (5 * q + j) * d)) ≡ a ^ 5 [MOD 25] :=
      hblock.trans (hshift.pow 5)
    have ih' : (∏ i ∈ range (5 * q), (a + i * d)) ≡ a ^ (5 * q) [MOD 25] := ih
    have hcomb := ih'.mul hblock'
    unfold Nat.ModEq at hcomb
    rw [← pow_add] at hcomb
    exact hcomb

theorem prod_mod_100_of_twenty_dvd {n a d : ℕ} (ha5 : a % 5 ≠ 0) (hd5 : d % 5 = 0)
    (h16 : 16 ∣ ∏ i ∈ range n, (a + i * d)) (hn20 : 20 ∣ n) :
    (∏ i ∈ range n, (a + i * d)) % 100 = 76 := by
  have hn5 : 5 ∣ n := (show 5 ∣ 20 by decide).trans hn20
  have hmod25 := prod_mod_25_of_five_dvd n a d hd5 hn5
  obtain ⟨q, rfl⟩ := hn20
  have hpow : a ^ (20 * q) = (a ^ q) ^ 20 := by rw [Nat.mul_comm, pow_mul]
  have hq5 : (a ^ q) % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ a ^ q := Nat.dvd_of_mod_eq_zero hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow hd))
  have hcheck : ∀ x : Fin 25, x.val % 5 ≠ 0 → (x.val ^ 20) % 25 = 1 := by decide
  let x : Fin 25 := ⟨(a ^ q) % 25, Nat.mod_lt _ (by decide)⟩
  have hx5 : x.val % 5 ≠ 0 := by
    have h5d : (a ^ q) % 25 % 5 = (a ^ q) % 5 := Nat.mod_mod_of_dvd _ (by decide)
    change (a ^ q) % 25 % 5 ≠ 0
    rw [h5d]
    exact hq5
  have hres := hcheck x hx5
  have hcong : x.val ^ 20 ≡ (a ^ q) ^ 20 [MOD 25] := (Nat.mod_modEq (a ^ q) 25).pow 20
  unfold Nat.ModEq at hcong
  rw [← hpow] at hcong
  have hp25 : (∏ i ∈ range (20 * q), (a + i * d)) % 25 = 1 := by
    rw [hmod25, ← hcong]
    exact hres
  have hp4 : (∏ i ∈ range (20 * q), (a + i * d)) % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ 16).trans h16)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n a d hn ha hd hd10 ha5 hge12 hlen13 hleg hp2 hp5 hpref h11 hpal
  by_cases hsmall : ∏ i ∈ range n, (a + i * d) < 10 ^ 16
  · exact h1 n a d hn ha hd hd10 ha5 hge12 hsmall hpal
  have hge16 : 10 ^ 16 ≤ ∏ i ∈ range n, (a + i * d) := by omega
  by_cases hband :
      (∃ k u : ℕ,
        ((1 ≤ u ∧ u < 10 ∧ (u % 2 = 1 ∨ u % 5 ≠ a ^ n % 5)) ∨
         (10 ≤ u ∧ u < 100 ∧
           ((10 * (u % 10) + u / 10) % 4 ≠ 0 ∨ (10 * (u % 10) + u / 10) % 5 ≠ a ^ n % 5))) ∧
        ((((n - 1) * d - 1) ^ 2 < 4 * a ∧
          2 ^ n * u * 10 ^ k ≤ (2 * a + (n - 1) * d - 1) ^ n ∧
          (2 * a + (n - 1) * d) ^ n ≤ 2 ^ n * (u + 1) * 10 ^ k) ∨
         (u * 10 ^ k ≤ a * Nat.factorial (n - 1) * d ^ (n - 1) ∧
          a * Nat.factorial (n - 1) * (d + a) ^ (n - 1) < (u + 1) * 10 ^ k)))
  · exact h2 n a d hn ha hd hd10 ha5 hge16 hleg hp2 hp5 hband hpal
  have hlen17 : 17 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length :=
    seventeen_le_digits_length hge16
  have h16 : 16 ∣ ∏ i ∈ range n, (a + i * d) := sixteen_dvd_of_legendre hn hleg
  have hd5 : d % 5 = 0 := by omega
  have hm2 : 2 ∣ n → (∏ i ∈ range n, (a + i * d)) % 10 = 4 ∨ (∏ i ∈ range n, (a + i * d)) % 10 = 6 :=
    mod_ten_even_n ha5 hp2 hp5
  have hm4 : 4 ∣ n → (∏ i ∈ range n, (a + i * d)) % 10 = 6 :=
    mod_ten_four_dvd_n ha5 hp2 hp5
  have hm5 : 5 ∣ n → (∏ i ∈ range n, (a + i * d)) % 25 = a ^ n % 25 :=
    prod_mod_25_of_five_dvd n a d hd5
  have hm20 : 20 ∣ n → (∏ i ∈ range n, (a + i * d)) % 100 = 76 :=
    prod_mod_100_of_twenty_dvd ha5 hd5 h16
  by_cases hnarrow : ((n - 1) * d - 1) ^ 2 < 4 * a
  · obtain ⟨hlo, hhi⟩ := center_bracket n a d (by omega) (by omega) (by omega) hnarrow
    exact h3 n a d hn ha hd hd10 ha5 hnarrow hge16 hlen17 hlo hhi hleg h16 hp2 hp5
      hm2 hm4 hm5 hm20 hpref h11 hpal
  · have hwide : 4 * a ≤ ((n - 1) * d - 1) ^ 2 := by omega
    exact h4 n a d hn ha hd hd10 ha5 hwide hge16 hlen17 hleg h16 hp2 hp5
      hm2 hm4 hm5 hm20 hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1
