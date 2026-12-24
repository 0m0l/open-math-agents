import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H1.lean by @Pampasgras (search engine, sieve and product bound, for 9 speeds)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.lean by @Pampasgras (product bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean by @huurou (idea of the ratio symmetry: branch on the first ratio of two residues in a fixed order)

/-
Ten coprime positive speeds whose subset gcds add up to at most 36^9, where every d <= 13 and also 23 divide a speed, have a time with
separation 1/13 (theorem LW.ten). This gives both cases of the step: for k = 16 the sum bound 16^9 and the separation 1/17 are weaker.

1. Product. The sum of the speeds is at most 36^9, so by AM-GM their product is at most (36^9/10)^10. The numbers 8, 9, 5, 7, 11, 13, 23
   divide speeds.
2. Sieve. For each of 52 primes p from 103 to 401, either p divides a speed or some time s/p or s/(2p), s odd, is good. If no time is
   good, the product of all these primes and the seven numbers above divides the product of the speeds, and it exceeds the bound.
3. Search. In discrete logarithms mod p a speed is bad at the times of a translate of one fixed set, so step 2 asks for covers of Z/h
   (h = (p-1)/2) by 10 translates. The kernel runs the search (12.9 million nodes): one product of packed words gives all kill counts of
   a node, some speed must kill at least the average number of open times, and the ratio symmetry fixes the first two speeds. Large
   classes are checked in slices of their first loop. Covers exist only for some p <= 173, and each of them has a good time s/(2p), s odd,
   for every choice of parities that is not all even.

With nine speeds at separation 1/11 (step R2.H3.R1.H2.R1.H3.R1.H1) and the zonotope merge with l = 36 this gives separation 1/13 for any
ten distinct positive speeds.
-/

noncomputable section

namespace LW
open Finset


theorem unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

theorem amgm_nat (m : ℕ) (hm : 0 < m) (w : Fin m → ℕ) :
    m ^ m * ∏ i : Fin m, w i ≤ (∑ i : Fin m, w i) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_wt : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (ne_of_gt hm_pos)
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin m => (1 / (m : ℝ))) (fun i => (w i : ℝ))
    (fun _ _ => by positivity) hsum_wt (fun i _ => Nat.cast_nonneg (w i))
  have hl : (∏ i : Fin m, (w i : ℝ) ^ (1 / (m : ℝ))) ^ m = ∏ i : Fin m, (w i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (w i))]
    have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
    rw [this, Real.rpow_one]
  have hr : ∑ i : Fin m, (1 / (m : ℝ)) * (w i : ℝ) = (∑ i : Fin m, (w i : ℝ)) / (m : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h m
  rw [hl, hr, div_pow, le_div_iff₀ (pow_pos hm_pos m)] at hpow
  have h' : (m : ℝ) ^ m * ∏ i : Fin m, (w i : ℝ) ≤ (∑ i : Fin m, (w i : ℝ)) ^ m := by linarith
  exact_mod_cast h'

theorem sum_le_gcd_sum_gen {m : ℕ} (w : Fin m → ℕ) :
    ∑ i : Fin m, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i : Fin m, w i =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).image (fun i : Fin m => ({i} : Finset (Fin m))), S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _; exact Nat.zero_le _

/-- `p` divides one of the `K` speeds, or a time with denominator `N` has separation `n / d`. -/
def POK (K n d p : ℕ) : Prop :=
  ∀ y : Fin K → ℕ, (∀ i, ¬ p ∣ y i) → (∃ i, ¬ 2 ∣ y i) →
    ∃ N s, 0 < N ∧ ∀ i, n * N ≤ d * (s * y i % N) ∧ d * (s * y i % N) ≤ (d - n) * N

theorem dist_of_mod {N s y n d : ℕ} (hN : 0 < N) (hd : 0 < d) (hnd : n ≤ d)
    (h1 : n * N ≤ d * (s * y % N)) (h2 : d * (s * y % N) ≤ (d - n) * N) :
    dist ((((s : ℝ) / N * (y : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ (n : ℝ) / d := by
  have h := Nat.div_add_mod (s * y) N
  generalize s * y / N = q at h
  generalize s * y % N = r at h h1 h2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (N : ℝ) * q + r = s * y := by exact_mod_cast h
  have h1' : (n : ℝ) * N ≤ d * r := by exact_mod_cast h1
  have h2' : (d : ℝ) * r ≤ (d - n) * N := by
    have : ((d - n : ℕ) : ℝ) = (d : ℝ) - n := by rw [Nat.cast_sub hnd]
    rw [← this]; exact_mod_cast h2
  have e : (s : ℝ) / N * y = ((q : ℤ) : ℝ) + r / N := by
    rw [Int.cast_natCast]; field_simp; linarith
  have a1 : (n : ℝ) / d ≤ r / N := by rw [div_le_div_iff₀ hd' hN']; linarith
  have a2 : (r : ℝ) / N ≤ 1 - n / d := by
    rw [show (1 : ℝ) - n / d = (d - n) / d by field_simp, div_le_div_iff₀ hN' hd']; linarith
  refine unitAddCircle_dist_ge_of_Icc _ _ (q : ℤ) ?_ ?_
  · rw [e]; linarith
  · rw [e]; linarith

theorem list_prod_dvd {X : ℕ} : ∀ l : List ℕ, l.Pairwise Nat.Coprime → (∀ q ∈ l, q ∣ X) → l.prod ∣ X
  | [], _, _ => by simp
  | a :: l, h, hd => by
    rw [List.prod_cons]
    have h' := List.pairwise_cons.mp h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_list_prod_right_iff.mpr h'.1)
      (hd a (by simp)) (list_prod_dvd l h'.2 fun q hq => hd q (List.mem_cons_of_mem _ hq))

/-! ### Packed 8-bit lanes -/

/-- `n` lanes of eight bits, lane `i` holding `f i`. -/
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 256 ^ i

/-- A set of indices below `n` as 0/1 lanes. -/
def enc (n : ℕ) (S : ℕ → Bool) : ℕ := pk n fun i => (S i).toNat

theorem pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = pk n f + f n * 256 ^ n :=
  Finset.sum_range_succ _ _

theorem pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pk n f = pk n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n fun i => f i + g i := by
  simp only [pk, ← Finset.sum_add_distrib, Nat.add_mul]

theorem pk_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) : pk n f < 256 ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    rw [pk_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ h2)]

theorem pow256 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Bits of packed lanes; anything above the lanes does not matter. -/
theorem pk_testBit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) (q : ℕ) {i r : ℕ} (hi : i < n)
    (hr : r < 8) : (pk n f + 256 ^ n * q).testBit (8 * i + r) = (f i).testBit r := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e : pk (n + 1) f + 256 ^ (n + 1) * q = pk n f + 256 ^ n * (f n + 256 * q) := by
      rw [pk_succ, pow_succ]; ring
    rw [e]
    rcases Nat.lt_or_ge i n with h | h
    · exact ih (fun a ha => hf a (by omega)) _ h
    · obtain rfl : i = n := by omega
      rw [Nat.add_comm, pow256,
        Nat.testBit_two_pow_mul_add _ (by rw [← pow256]; exact pk_lt fun a ha => hf a (by omega)),
        if_neg (by omega), Nat.add_sub_cancel_left, show f i + 256 * q = 2 ^ 8 * q + f i by ring,
        Nat.testBit_two_pow_mul_add _ (hf i (by omega)), if_pos hr]

theorem toNat_lt (b : Bool) : b.toNat < 256 := by cases b <;> decide

theorem toNat_testBit (b : Bool) (r : ℕ) : b.toNat.testBit r = (decide (r = 0) && b) := by
  cases b
  · simp
  · change (1 : ℕ).testBit r = _
    rw [Bool.and_true, Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]

theorem enc_lt (n : ℕ) (S : ℕ → Bool) : enc n S < 256 ^ n := pk_lt fun _ _ => toNat_lt _

theorem enc_testBit (n : ℕ) (S : ℕ → Bool) (m : ℕ) :
    (enc n S).testBit m = (decide (m % 8 = 0) && decide (m / 8 < n) && S (m / 8)) := by
  rcases Nat.lt_or_ge (m / 8) n with h | h
  · have := pk_testBit (f := fun i => (S i).toNat) (fun _ _ => toNat_lt _) 0 h
      (Nat.mod_lt m (by norm_num : 0 < 8))
    rw [Nat.mul_zero, Nat.add_zero, Nat.div_add_mod] at this
    unfold enc
    rw [this, toNat_testBit]; simp [h]
  · rw [Nat.testBit_lt_two_pow]
    · simp [Nat.not_lt.mpr h]
    · refine lt_of_lt_of_le (enc_lt n S) ?_
      rw [pow256]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem enc_bit {n : ℕ} (S : ℕ → Bool) {i : ℕ} (hi : i < n) : (enc n S).testBit (8 * i) = S i := by
  rw [enc_testBit, show 8 * i % 8 = 0 by omega, show 8 * i / 8 = i by omega]; simp [hi]

theorem enc_congr {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, S i = T i) : enc n S = enc n T :=
  pk_congr fun i hi => by rw [h i hi]

/-- Masking a set with any number only reads the lowest bit of each lane. -/
theorem enc_and (n : ℕ) (S : ℕ → Bool) (X : ℕ) :
    enc n S &&& X = enc n fun i => S i && X.testBit (8 * i) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, enc_testBit, enc_testBit]
  by_cases h : m % 8 = 0
  · rw [show 8 * (m / 8) = m by omega, Bool.and_assoc]
  · simp [h]

theorem enc_xor (n : ℕ) (S T : ℕ → Bool) : enc n S ^^^ enc n T = enc n fun i => S i ^^ T i := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, enc_testBit]
  cases decide (m % 8 = 0) <;> cases decide (m / 8 < n) <;> simp

theorem enc_eq_zero {n : ℕ} {S : ℕ → Bool} : enc n S = 0 ↔ ∀ i < n, S i = false := by
  constructor
  · intro h i hi
    rw [← enc_bit S hi, h, Nat.zero_testBit]
  · intro h
    rw [enc_congr (T := fun _ => false) h]; simp [enc, pk]

/-- Removing a subset is subtraction. -/
theorem enc_sub {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, T i = true → S i = true) :
    enc n S - enc n T = enc n fun i => S i && !T i := by
  have : enc n S = (enc n fun i => S i && !T i) + enc n T := by
    unfold enc; rw [pk_add]
    refine pk_congr fun i hi => ?_
    have := h i hi
    cases hS : S i <;> cases hT : T i <;> simp_all
  omega

theorem enc_single {n b : ℕ} (hb : b < n) : enc n (fun i => decide (i = b)) = 256 ^ b := by
  unfold enc pk
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

theorem enc_sub_single {n : ℕ} {S : ℕ → Bool} {b : ℕ} (hb : b < n) (hS : S b = true) :
    enc n S - 256 ^ b = enc n fun i => S i && !decide (i = b) := by
  rw [← enc_single hb]
  exact enc_sub fun i _ hi => by rw [of_decide_eq_true hi]; exact hS

theorem enc_card {n : ℕ} (hn : n < 255) (S : ℕ → Bool) :
    enc n S % 255 = ((Finset.range n).filter fun i => S i = true).card := by
  have h1 : enc n S ≡ ∑ i ∈ Finset.range n, (S i).toNat [MOD 255] := by
    unfold enc pk
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine Nat.ModEq.add (ih (by omega)) ?_
      have : 256 ^ n ≡ 1 ^ n [MOD 255] := Nat.ModEq.pow n (by decide)
      simpa using this.mul_left (S n).toNat
  have h2 : ∑ i ∈ Finset.range n, (S i).toNat = ((Finset.range n).filter fun i => S i = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases S i <;> rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hn)

/-- `gcd` with `256 ^ n` finds the least element of a nonempty set. -/
theorem enc_low {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) :
    ∃ b < n, S b = true ∧ (∀ i < b, S i = false) ∧ Nat.gcd (enc n S) (256 ^ n) = 256 ^ b := by
  have hex : ∃ b, b < n ∧ S b = true := by
    by_contra hc
    apply h
    rw [enc_eq_zero]
    intro i hi
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩
  classical
  let b := Nat.find hex
  obtain ⟨hb, hS⟩ := Nat.find_spec hex
  have hmin : ∀ i < b, S i = false := by
    intro i hi
    by_contra hS'
    exact Nat.find_min hex hi ⟨lt_trans hi hb, by simpa using hS'⟩
  refine ⟨b, hb, hS, hmin, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, enc n S = 256 ^ b * (1 + 2 * u) := by
    have key : ∀ m, b < m → ∃ u, enc m S = 256 ^ b * (1 + 2 * u) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨0, ?_⟩
        unfold enc
        rw [Nat.succ_eq_add_one, pk_succ]
        have : pk b (fun i => (S i).toNat) = 0 := by
          have := enc_eq_zero (n := b) (S := S) |>.mpr hmin
          exact this
        rw [this, show S b = true from hS]; simp
      | succ m hm ih =>
        obtain ⟨u, hu⟩ := ih
        have hm' : b < m := hm
        refine ⟨u + (S m).toNat * 256 ^ (m - b - 1) * 128, ?_⟩
        have e : 256 ^ m = 256 ^ b * (256 ^ (m - b - 1) * 256) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have : enc (m + 1) S = enc m S + (S m).toNat * 256 ^ m := pk_succ _ _
        rw [this, hu, e]; ring
    exact key n hb
  have e : 256 ^ n = 256 ^ b * 256 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  rw [hu, e, Nat.gcd_mul_left]
  have : Nat.Coprime (1 + 2 * u) (256 ^ (n - b)) := by
    rw [pow256]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨u, by ring⟩)
  rw [this.gcd_eq_one, Nat.mul_one]

/-- One period of a two-period word, read after a shift: `γ ((j + n - i) % n)` in lane `j`. -/
theorem shift_bit {n : ℕ} (γ : ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((enc (2 * n) (fun k => γ (k % n)) * 256 ^ i) >>> (8 * n)).testBit (8 * j) =
      γ ((j + n - i) % n) := by
  rw [Nat.testBit_shiftRight, pow256, Nat.mul_comm, Nat.testBit_two_pow_mul]
  rw [show 8 * n + 8 * j - 8 * i = 8 * (j + n - i) by omega, enc_bit _ (by omega)]
  simp; omega

/-- Lanes of a product of two packed words: a convolution, up to multiples of the top. -/
theorem enc_mul (n m : ℕ) (U B : ℕ → Bool) (hnm : n ≤ m) : ∃ q, enc n U * enc m B =
    pk m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) +
      256 ^ m * q := by
  induction n with
  | zero => exact ⟨0, by simp [enc, pk]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    have hstep : ∃ q', 256 ^ n * enc m B =
        pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) + 256 ^ m * q' := by
      refine ⟨pk n (fun i => (B (m - n + i)).toNat), ?_⟩
      have e1 : enc m B = pk (m - n) (fun i => (B i).toNat) +
          256 ^ (m - n) * pk n (fun i => (B (m - n + i)).toNat) := by
        unfold enc pk
        conv_lhs => rw [show m = m - n + n by omega, Finset.sum_range_add]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      have e2 : pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) =
          256 ^ n * pk (m - n) (fun i => (B i).toNat) := by
        unfold pk
        conv_lhs => rw [show m = n + (m - n) by omega, Finset.sum_range_add]
        rw [Finset.sum_eq_zero, Nat.zero_add, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          beta_reduce
          rw [pow_add, show n + i - n = i by omega]
          cases B i <;> simp
        · intro i hi
          have := Finset.mem_range.mp hi
          beta_reduce
          rw [if_neg (by omega), Nat.zero_mul]
      rw [e2, e1, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, show n + (m - n) = m by omega]
    obtain ⟨q', hq'⟩ := hstep
    have e : enc (n + 1) U = enc n U + (U n).toNat * 256 ^ n := pk_succ _ _
    cases hU : U n
    · refine ⟨q, ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      rw [hq]; congr 1
      refine pk_congr fun k _ => ?_
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [hU])]
    · refine ⟨q + q', ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.add_mul, hq, hq', Nat.mul_add]
      have := pk_add m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card)
        (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0)
      have e3 : pk m (fun k => ((Finset.range (n + 1)).filter
          fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) = pk m (fun k =>
          ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card +
            (if n ≤ k ∧ B (k - n) = true then 1 else 0)) := by
        refine pk_congr fun k _ => ?_
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hk : n ≤ k ∧ B (k - n) = true
        · rw [if_pos ⟨hU, hk⟩, if_pos hk, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg (fun h => hk h.2), if_neg hk, Nat.add_zero]
      rw [e3, ← this]; ring

/-! ### The cover search

Index `i` stands for the residues `±g^i` mod `p = 2h + 1`. Speed `i` is bad at time `j` iff `β ((i + h - j) % h)`, so every row is a
cyclic shift of one word, and one product of packed words holds all kill counts. The big words are passed on unevaluated: the kernel
caches their values, and hashes a literal only by its low 64 bits. The order of the differences (ratio symmetry) is due to @huurou. -/

def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- `m` mod `N` is closer than `n / d` to a multiple of `N` -/
def bd (n d N m : Nat) : Bool :=
  Bool.not (Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d m)) (Nat.ble (Nat.mul d m) (Nat.mul (Nat.sub d n) N)))

/-- times mod `p` -/
def bA (n d p g k : Nat) : Bool := bd n d p (Nat.mod (Nat.pow g k) p)

/-- odd times mod `2p`, for a speed of parity `e` -/
def bB (n d p g : Nat) (e : Bool) (k : Nat) : Bool :=
  (fun m => bd n d (Nat.mul 2 p) (Bool.rec (motive := fun _ => Nat) (Nat.add m p) m (Nat.beq (Nat.mod m 2) (Bool.toNat e))))
    (Nat.mod (Nat.pow g k) p)

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

/-- two periods of a row -/
def per (h : Nat) (f : Nat → Bool) : Nat := mkE (Nat.mul 2 h) fun k => f (Nat.mod k h)

/-- two periods of the reflected complement -/
def per' (h : Nat) (f : Nat → Bool) : Nat :=
  mkE (Nat.mul 2 h) fun k => Bool.not (f (Nat.mod (Nat.sub h (Nat.mod k h)) h))

/-- the search: `r` elements of `A` are still to be chosen, `U` holds the open times -/
def srch (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 : Nat) (r : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun U _ acc => Nat.rec (motive := fun _ => Bool) (leaf acc) (fun _ _ => true) U)
    (fun r ih U A acc =>
      (fun H => Nat.rec (motive := fun _ => Bool)
        (Nat.ble 1 U)
        (fun _ _ => (fun (ih : Nat → Nat → List Nat → Bool) (U A H : Nat) (acc : List Nat) =>
          Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
            (fun b => (fun c =>
              Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
                (fun _ _ _ _ c => Nat.beq c 0)
                (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
                  (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
                      (lp ih acc U (Nat.sub A b) (Nat.sub c b))
                      (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
                        (List.cons b acc))) (Nat.gcd c P)) c)
                (Nat.mod c 255) ih acc U A c)
              (Bool.rec (motive := fun _ => Nat) (Nat.land A (Nat.shiftRight (Nat.mul B2 b) s)) H (Nat.beq b P)))
            (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
              (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
                (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P))
              (Nat.div (Nat.sub (Nat.mod H 255) 5) 2) U (Nat.shiftRight (Nat.mul A R) s) 1)) U) ih U A H acc)
        H)
      (Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
        (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7))) r

/-- times that are good for all listed speeds, whatever their parity -/
def suf (F E0 E1 s : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) F
    (fun b _ ih => Nat.land (Nat.land ih (Nat.shiftRight (Nat.mul E0 b) s)) (Nat.shiftRight (Nat.mul E1 b) s)) l

/-- for every choice of parities some time of `T` is good -/
def lft (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun T => Nat.ble 1 T)
    (fun b l ih T => Nat.rec (motive := fun _ => Bool)
      (Bool.and (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s))) (ih (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s))))
      (fun _ _ => true) (Nat.land T (suf F E0 E1 s (List.cons b l)))) l

/-- the same for parities that are not all even -/
def lfo (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun b l ih T => Bool.and (lft F E0 E1 s l (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s)))
      (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s)))) l

/-- remove the difference `d` -/
def rm (C j : Nat) : Nat := Nat.xor C (Nat.land C (Nat.pow 256 j))
def nxt (h C d : Nat) : Nat := rm (rm (rm (rm C d) (Nat.add h d)) (Nat.sub h d)) (Nat.sub (Nat.mul 2 h) d)

/-- all covers that contain `0` and `d` and use only the differences left in `C` -/
def cls (leaf : List Nat → Bool) (B2 G R P F s h K C d : Nat) : Bool :=
  srch leaf B2 G C R P (Nat.mul F P) F s (Nat.add s 7) K
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) s))
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) s))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

def walk (leaf : List Nat → Bool) (B2 G R P F s h K : Nat) (ds : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun d _ ih C => Bool.rec (motive := fun _ => Bool) false (ih (nxt h C d)) (cls leaf B2 G R P F s h K C d)) ds

/-- the classes of the differences number `a, ..., a + m - 1` of `ds`, for `K + 2` speeds -/
def chk (n d p g h K : Nat) (ds : List Nat) (a m : Nat) : Bool :=
  fc (Nat.pow 256 h) fun P => fc (mkE h fun _ => true) fun F => fc (per h (bA n d p g)) fun B2 =>
  fc (per' h (bA n d p g)) fun G => fc (per h fun k => Bool.not (Nat.beq k 0)) fun C =>
  walk (fun l => lfo F (per' h (bB n d p g false)) (per' h (bB n d p g true)) (Nat.mul 8 h) l F)
    B2 G (Nat.sub (Nat.mul F (Nat.succ P)) G) P F (Nat.mul 8 h) h K ((ds.drop a).take m) ((ds.take a).foldl (nxt h) C)

/-- `p = 2h + 1`, the powers of `g` reach all residues up to sign, and the bad set is neither large nor everything -/
def gok (n d p g h : Nat) : Bool :=
  Nat.beq p (Nat.add (Nat.mul 2 h) 1) && Nat.beq (Nat.mod (Nat.pow g h) p) (Nat.sub p 1) && Nat.blt h 255 &&
  Nat.beq (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 ((fun m => Nat.min m (Nat.sub p m)) (Nat.mod (Nat.pow g k) p)))) h)
    (Nat.sub (Nat.pow 2 (Nat.add h 1)) 2) &&
  Nat.ble (Nat.mod (mkE h (bA n d p g)) 255) 127 && Bool.not (Nat.beq (Nat.mod (mkE h (bA n d p g)) 255) h)
/-! #### Soundness -/

theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := rfl

theorem mkE_eq (n : Nat) (f : Nat → Bool) : mkE n f = enc n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + (f n).toNat * 256 ^ n) ih).trans (pk_succ n _).symm

theorem per_eq (h : ℕ) (f : ℕ → Bool) : per h f = enc (2 * h) fun k => f (k % h) := mkE_eq _ _

theorem per'_eq (h : ℕ) (f : ℕ → Bool) : per' h f = enc (2 * h) fun k => !f ((h - k % h) % h) := mkE_eq _ _

theorem nr0 {α : Type} (a b : α) (x : ℕ) :
    (Nat.rec (motive := fun _ => α) a (fun _ _ => b) x : α) = if x = 0 then a else b := by cases x <;> rfl

theorem br {α : Type} (a b : α) (x : Bool) :
    (Bool.rec (motive := fun _ => α) a b x : α) = if x = true then b else a := by cases x <;> rfl

theorem beq0 (x : Nat) : Nat.beq x 0 = decide (x = 0) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- How many elements `j` of `U` satisfy `β ((i + n - j) % n)`. -/
def killCount (n : ℕ) (β : ℕ → Bool) (U : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U j = true ∧ β ((i + n - j) % n) = true).card

theorem testBit_seven {z : ℕ} (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; norm_num; omega

/-- a shifted copy of the bad set is no larger than the bad set -/
theorem conv_le {n : ℕ} (β U : ℕ → Bool) (k : ℕ) :
    ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card ≤
      ((Finset.range n).filter fun j => β j = true).card := by
  refine Finset.card_le_card_of_injOn (fun j => (k - j) % n) ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hn : 0 < n := by have := Finset.mem_range.mp hj'.1; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), hj'.2.2.2⟩)
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have a1 := Finset.mem_range.mp ha'.1
    have b1 := Finset.mem_range.mp hb'.1
    have a2 := ha'.2.2.1
    have b2 := hb'.2.2.1
    have h : (k - a) % n = (k - b) % n := hab
    have h1 := Nat.div_add_mod (k - a) n
    have h2 := Nat.div_add_mod (k - b) n
    rw [h] at h1
    generalize (k - b) % n = r at h1 h2
    generalize (k - a) / n = q1 at h1
    generalize (k - b) / n = q2 at h2
    rcases Nat.lt_trichotomy q1 q2 with hq | hq | hq
    · have : n * (q1 + 1) ≤ n * q2 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega
    · subst hq; omega
    · have : n * (q2 + 1) ≤ n * q1 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega

/-- One multiplication and one addition compare all kill counts with `c`. -/
theorem cand_bit {n : ℕ} (β U : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (c : ℕ) {i : ℕ} (hi : i < n) :
    ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - c) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)).testBit (8 * i) =
      decide (c ≤ killCount n β U i) := by
  obtain ⟨q, hq⟩ := enc_mul n (2 * n) U (fun k => β (k % n)) (by omega)
  set t : ℕ → ℕ := fun k => ((Finset.range n).filter
    fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card with ht
  have ht_le : ∀ k, t k ≤ 127 := fun k => (conv_le β U k).trans hβ
  have e1 : (128 - c) * (enc n (fun _ => true) * 256 ^ n) =
      pk (2 * n) (fun k => if n ≤ k then 128 - c else 0) := by
    have h0 : ∑ k ∈ Finset.range n, (if n ≤ k then 128 - c else 0) * 256 ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), Nat.zero_mul]
    unfold enc pk
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, h0, Nat.zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [if_pos (by omega), pow_add, Bool.toNat_true]; ring
  have e2 : t (i + n) = killCount n β U i := by
    simp only [ht, killCount]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have := Finset.mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  rw [hq, e1, Nat.add_right_comm, pk_add, Nat.testBit_shiftRight,
    show 8 * n + 7 + 8 * i = 8 * (i + n) + 7 by omega,
    pk_testBit _ q (by omega) (by omega)]
  · rw [if_pos (by omega)]
    change (t (i + n) + (128 - c)).testBit 7 = _
    have := ht_le (i + n)
    rw [testBit_seven (by omega), e2]
    rw [e2] at this
    congr 1
    apply propext
    omega
  · intro k _
    have := ht_le k
    change t k + (if n ≤ k then 128 - c else 0) < 256
    split <;> omega

/-- `M` lies in the set `V` of indices below `n` -/
def Sub (n : ℕ) (M : List ℕ) (V : ℕ → Bool) : Prop := ∀ y ∈ M, y < n ∧ V y = true

theorem flip_mod {n i j : ℕ} (hi : i < n) (hj : j < n) : (n - (j + n - i) % n) % n = (i + n - j) % n := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [Nat.mod_eq_of_lt (show j + n - i < n by omega), show n - (j + n - i) = i - j by omega,
      show i + n - j = (i - j) + n by omega, Nat.add_mod_right]
  · rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - i < n by omega),
      show n - (j - i) = i + n - j by omega]

/-- one row of a reflected complement -/
theorem row' {n : ℕ} (β U : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n U &&& ((per' n β * 256 ^ x) >>> (8 * n)) = enc n fun j => U j && !β ((x + n - j) % n) := by
  rw [enc_and, per'_eq]
  refine enc_congr fun j hj => ?_
  rw [shift_bit (fun k => !β ((n - k) % n)) hx hj, flip_mod hx hj]

theorem row {n : ℕ} (ν V : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n V &&& ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ x) >>> (8 * n)) =
      enc n fun j => V j && ν ((j + n - x) % n) := by
  rw [enc_and]
  exact enc_congr fun j hj => by rw [shift_bit ν hx hj]

/-- the loop over the candidates, with the child as a function -/
def loopF (P : ℕ) (child : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => Nat.beq c 0
  | f + 1, A, c => if c = 0 then true else
      if child (Nat.gcd c P) A = true then loopF P child f (A - Nat.gcd c P) (c - Nat.gcd c P) else false

theorem loopF_eq (G C P s : ℕ) (ih : ℕ → ℕ → List ℕ → Bool) (acc : List ℕ) (U : ℕ) (f : ℕ) : ∀ A c,
    (Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
      (fun _ _ _ _ c => Nat.beq c 0)
      (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
        (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
            (lp ih acc U (Nat.sub A b) (Nat.sub c b))
            (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
              (List.cons b acc))) (Nat.gcd c P)) c) f ih acc U A c : Bool) =
      loopF P (fun b A => ih (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc)) f A c := by
  induction f with
  | zero => intro A c; rfl
  | succ f IH =>
    intro A c
    rw [loopF, ← IH, ← br, ← nr0]; rfl

theorem loop_spec {n : ℕ} (child : Nat → Nat → Bool) (M : List ℕ) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → Sub n M V →
      loopF (256 ^ n) child fuel (enc n V) (enc n C) = true →
      (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ ∀ y ∈ M, C y = false := by
  induction fuel with
  | zero =>
    intro C V _ hM h
    right
    have h' : Nat.beq (enc n C) 0 = true := h
    rw [Nat.beq_eq, enc_eq_zero] at h'
    exact fun y hy => h' y (hM y hy).1
  | succ f ih =>
    intro C V hCV hM h
    by_cases h0 : enc n C = 0
    · right
      rw [enc_eq_zero] at h0
      exact fun y hy => h0 y (hM y hy).1
    · obtain ⟨b, hb, hCb, _, hg⟩ := enc_low h0
      rw [loopF, if_neg h0, hg] at h
      split at h
      · rename_i hc
        by_cases hbM : b ∈ M
        · exact Or.inl ⟨b, hbM, V, hc, hM⟩
        · rw [enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)] at h
          have hne : ∀ y ∈ M, y ≠ b := fun y hy e => hbM (e ▸ hy)
          rcases ih _ _ (fun i hi hC => by
              simp only [Bool.and_eq_true] at hC ⊢; exact ⟨hCV i hi hC.1, hC.2⟩)
            (fun y hy => ⟨(hM y hy).1, by simp [(hM y hy).2, hne y hy]⟩) h with h3 | h3
          · exact Or.inl h3
          · right
            intro y hy
            have := h3 y hy
            simpa [hne y hy] using this
      · exact absurd h (by decide)

def pickF (P O1 U T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => P
  | f + 1, m => if Nat.beq (Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P) P = true then pickF P O1 U T f (m + 2)
      else Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P

theorem pickF_eq (P O1 U T f : ℕ) : ∀ m,
    (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
      (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
        (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P)) f U T m : ℕ) =
      pickF P O1 U T f m := by
  induction f with
  | zero => intro m; rfl
  | succ f IH =>
    intro m
    rw [pickF, ← IH, ← br]; rfl

theorem pick_spec {n : ℕ} (O1 T : ℕ) (U : ℕ → Bool) (fuel : ℕ) : ∀ m,
    pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ n ∨
      ∃ b < n, U b = true ∧ pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ b := by
  induction fuel with
  | zero => intro m; exact Or.inl rfl
  | succ f ih =>
    intro m
    rw [pickF]
    split
    · exact ih _
    · rename_i hne
      rw [Nat.beq_eq] at hne
      rw [enc_and, enc_xor] at hne ⊢
      have h0 : enc n (fun i => U i ^^ (U i && ((T + (127 - m) * O1) >>> 7).testBit (8 * i))) ≠ 0 := by
        intro h0; rw [h0, Nat.gcd_zero_left] at hne; exact hne rfl
      obtain ⟨b, hb, hSb, _, hg⟩ := enc_low h0
      refine Or.inr ⟨b, hb, ?_, hg⟩
      cases hU : U b
      · rw [hU] at hSb; exact absurd hSb (by simp)
      · rfl

/-- some member of `M` kills at least the average number of open times -/
theorem heavy {n : ℕ} (β U : ℕ → Bool) (M : List ℕ)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ((Finset.range n).filter fun j => U j = true).card ≤ (M.map (killCount n β U)).sum := by
  induction M generalizing U with
  | nil =>
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.filter_eq_empty_iff]
      intro j hj hU
      obtain ⟨x, hx, _⟩ := hcov j (Finset.mem_range.mp hj) hU
      exact absurd hx (List.not_mem_nil)
  | cons a M ih =>
    let U' : ℕ → Bool := fun j => U j && !β ((a + n - j) % n)
    have h1 := ih U' (by
      intro j hj hU
      simp only [U', Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj hU.1
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩)
    have h2 : (M.map (killCount n β U')).sum ≤ (M.map (killCount n β U)).sum := by
      refine List.sum_le_sum fun x _ => Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, U', Bool.and_eq_true] at hj ⊢
      exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 : ((Finset.range n).filter fun j => U j = true).card ≤
        killCount n β U a + ((Finset.range n).filter fun j => U' j = true).card := by
      unfold killCount
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_filter, U', Bool.and_eq_true, Bool.not_eq_true'] at hj ⊢
      cases hb : β ((a + n - j) % n)
      · exact Or.inr ⟨hj.1, hj.2, rfl⟩
      · exact Or.inl ⟨hj.1, hj.2, rfl⟩
    rw [List.map_cons, List.sum_cons]
    omega

theorem heavy_ex {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length ≤ r + 1)
    (hU : 0 < ((Finset.range n).filter fun j => U j = true).card)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have h1 := heavy β U M hcov
  set N := ((Finset.range n).filter fun j => U j = true).card with hN
  set c := (N + r) / (r + 1) with hcdef
  have hc1 : 1 ≤ c := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x ≤ c - 1) → (L.map (killCount n β U)).sum ≤ L.length * (c - 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have h3 := hL a (List.mem_cons_self ..)
      have h4 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h3 := h2 M (fun x hx => by
    by_contra h
    exact hc ⟨x, hx, by omega⟩)
  have h4 : (r + 1) * c ≤ N + r := Nat.mul_div_le _ _
  have h5 : M.length * (c - 1) ≤ (r + 1) * (c - 1) := Nat.mul_le_mul_right _ hr
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [hc', Nat.add_sub_cancel] at h5 h3
  rw [hc', Nat.mul_add] at h4
  omega

/-- the search with named loops -/
theorem srch_succ (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) = 0 then Nat.ble 1 U else
      if U = 0 then false else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          ((if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) % 255)
          A
          (if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) := by
  rw [← loopF_eq, ← br, ← pickF_eq, ← nr0, ← nr0]
  rfl

theorem srch_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ) :
    ∀ (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      srch leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length ≤ r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      M.length = r ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  induction r with
  | zero =>
    intro U V A M hA h hM _ hcov _
    have hM0 : M = [] := List.length_eq_zero_iff.mp (by omega)
    subst hM0
    refine ⟨rfl, A, by rw [List.append_nil], ?_⟩
    have hU : enc n U = 0 := by
      rw [enc_eq_zero]
      intro j hj
      by_contra hU
      obtain ⟨x, hx, _⟩ := hcov j hj (by simpa using hU)
      exact absurd hx List.not_mem_nil
    have h' : (Nat.rec (motive := fun _ => Bool) (leaf (A.map fun i => 256 ^ i)) (fun _ _ => true) (enc n U) : Bool) = true := h
    rw [nr0, if_pos hU] at h'
    exact h'
  | succ r ih =>
    intro U V A M hA h hlen hMV hcov hν
    set B2 := enc (2 * n) fun k => β (k % n) with hB2
    set N2 := enc (2 * n) fun k => ν (k % n) with hN2
    set O1 := enc n (fun _ => true) with hO1
    have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card hn U
    rw [srch_succ, hcard] at h
    set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
    set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
    have hcand : enc n V &&& ((enc n U * B2 + (128 - c) * (O1 * 256 ^ n)) >>> (8 * n + 7)) = enc n Cs := by
      rw [enc_and]
      exact enc_congr fun i hi => by rw [cand_bit β U hβ c hi]
    rw [hcand] at h
    set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
      (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
    have hUpos : enc n U ≠ 0 := by
      intro h0
      rw [h0] at h
      split at h
      · exact absurd h (by decide)
      · rw [if_pos rfl] at h; exact absurd h (by decide)
    have hpos : 0 < ((Finset.range n).filter fun j => U j = true).card := by
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact hUpos (enc_eq_zero.mpr fun j hj => by simpa using hne (Finset.mem_range.mpr hj))
    -- a successful child for some member of `M` is enough
    have fin : (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) →
        M.length = r + 1 ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
      rintro ⟨x, hx, V1, h1, h2⟩
      have hxn := (hMV x hx).1
      rw [hchild] at h1
      beta_reduce at h1
      rw [row' β U hxn, hN2, row ν V1 hxn] at h1
      have hl : (M.erase x).length + 1 = M.length := by
        rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
      obtain ⟨hlen', L, hL, hl'⟩ := ih _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
        (by omega)
        (fun y hy => by
          have hy' := List.mem_of_mem_erase hy
          refine ⟨(h2 y hy').1, ?_⟩
          rw [(h2 y hy').2, hν x hx y hy]; rfl)
        (fun j hj hU => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
          obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
          rintro rfl
          rw [hU.2] at hb; exact absurd hb (by decide))
        (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
          rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
      refine ⟨by omega, L, hL.trans ?_, hl'⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    obtain ⟨x0, hx0, hheavy⟩ := heavy_ex β U M r hlen hpos hcov
    have hx0C : Cs x0 = true := by
      simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
    have hne : enc n Cs ≠ 0 := by
      intro h0
      rw [enc_eq_zero] at h0
      rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
    have hCV : ∀ i < n, Cs i = true → V i = true := by
      intro i _ hi; simp only [hCs, Bool.and_eq_true] at hi; exact hi.1
    rw [if_neg hne, if_neg hUpos] at h
    rcases pick_spec O1 ((enc n V * R2) >>> (8 * n)) U ((enc n Cs % 255 - 5) / 2) 1 with h3 | ⟨b, hbn, hUb, h3⟩
    · rw [h3, if_pos (Nat.beq_refl _)] at h
      rcases loop_spec child M _ _ V hCV hMV h with h4 | h4
      · exact fin h4
      · rw [h4 x0 hx0] at hx0C; exact absurd hx0C (by decide)
    · have hbP : (256 : ℕ) ^ b ≠ 256 ^ n := fun e => absurd (Nat.pow_right_injective (by norm_num : 2 ≤ 256) e) (by omega)
      rw [h3, if_neg (by rw [Nat.beq_eq]; exact hbP)] at h
      have e : enc n V &&& ((B2 * 256 ^ b) >>> (8 * n)) = enc n fun i => V i && β ((i + n - b) % n) := row β V hbn
      rw [e] at h
      rcases loop_spec child M _ _ V (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1) hMV h with h4 | h4
      · exact fin h4
      · obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
        have := h4 y hy
        rw [(hMV y hy).2, hby] at this; exact absurd this (by decide)

theorem enc_ne {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) : ∃ j < n, S j = true := by
  by_contra hc
  exact h (enc_eq_zero.mpr fun i hi => by
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩)

theorem suf_eq {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) =
      enc n fun j => l.all fun i => !b false ((i + n - j) % n) && !b true ((i + n - j) % n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) ((a :: l).map fun i => 256 ^ i) =
        (suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) &&&
          ((per' n (b false) * 256 ^ a) >>> (8 * n))) &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)) := rfl
    have ha := hl a (by simp)
    rw [e, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), row' _ _ ha, row' _ _ ha]
    refine enc_congr fun j _ => ?_
    rw [List.all_cons]
    cases b false ((a + n - j) % n) <;> cases b true ((a + n - j) % n) <;> simp

theorem lft_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil =>
    intro T h e
    have h' : Nat.ble 1 (enc n T) = true := h
    obtain ⟨j, hj, hT⟩ := enc_ne (n := n) (S := T) (by have := Nat.le_of_ble_eq_true h'; omega)
    exact ⟨j, hj, hT, by simp⟩
  | cons a l ih =>
    intro T h e
    have ha := hl a (by simp)
    have h' : (Nat.rec (motive := fun _ => Bool)
        (Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n))))
          (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)))))
        (fun _ _ => true) (enc n T &&& suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n)
          ((a :: l).map fun i => 256 ^ i)) : Bool) = true := h
    rw [nr0, suf_eq b (a :: l) hl, enc_and] at h'
    split at h'
    · rw [row' _ _ ha, row' _ _ ha] at h'
      obtain ⟨h0, h1⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
      have key : ∀ q : Bool, e a = q →
          lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n fun j => T j && !b q ((a + n - j) % n)) = true →
          ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
        intro q hq hk
        obtain ⟨j, hj, hT, hi⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ hk e
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
        refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
        rcases List.mem_cons.mp hi' with rfl | hi'
        · rw [hq]; exact hT.2
        · exact hi i hi'
      cases hq : e a
      · exact key false hq h0
      · exact key true hq h1
    · rename_i hne
      obtain ⟨j, hj, hS⟩ := enc_ne hne
      rw [enc_bit _ hj] at hS
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hS
      refine ⟨j, hj, hS.1, fun i hi => ?_⟩
      cases e i
      · exact (hS.2 i hi).1
      · exact (hS.2 i hi).2

theorem lfo_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, (∃ i ∈ l, e i = true) → ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil => intro T _ e he; obtain ⟨i, hi, _⟩ := he; exact absurd hi List.not_mem_nil
  | cons a l ih =>
    intro T h e he
    have ha := hl a (by simp)
    have hl' : ∀ i ∈ l, i < n := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    have h' : Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n))))
          (lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n)))) = true := h
    rw [row' _ _ ha, row' _ _ ha] at h'
    obtain ⟨h1, h0⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
    have fin : ∀ q : Bool, e a = q → (∃ j < n, (T j && !b q ((a + n - j) % n)) = true ∧
        ∀ i ∈ l, b (e i) ((i + n - j) % n) = false) →
        ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
      rintro q hq ⟨j, hj, hT, hi⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
      refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
      rcases List.mem_cons.mp hi' with rfl | hi'
      · rw [hq]; exact hT.2
      · exact hi i hi'
    cases hq : e a
    · refine fin false hq (ih hl' _ h0 e ?_)
      obtain ⟨i, hi, hei⟩ := he
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hq] at hei; exact absurd hei (by decide)
      · exact ⟨i, hi, hei⟩
    · exact fin true hq (lft_spec b l hl' _ h1 e)

/-! ### Ratio classes -/

theorem rm_eq (m : ℕ) (S : ℕ → Bool) (j : ℕ) : rm (enc m S) j = enc m fun k => S k && !decide (k = j) := by
  change enc m S ^^^ (enc m S &&& 256 ^ j) = _
  rw [enc_and, enc_xor]
  refine enc_congr fun k _ => ?_
  rw [pow256, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false (by omega)]; simp

theorem nxt_eq {h d : ℕ} (hd : 1 ≤ d) (hdh : d < h) (ν : ℕ → Bool) :
    nxt h (enc (2 * h) fun k => ν (k % h)) d =
      enc (2 * h) fun k => (fun i => ν i && !decide (i = d) && !decide (i = h - d)) (k % h) := by
  change rm (rm (rm (rm _ d) (h + d)) (h - d)) (2 * h - d) = _
  rw [rm_eq, rm_eq, rm_eq, rm_eq]
  refine enc_congr fun k hk => ?_
  have hm : k % h = k ∨ k % h = k - h ∧ h ≤ k := by
    rcases Nat.lt_or_ge k h with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right; rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
  have hlt := Nat.mod_lt k (show 0 < h by omega)
  beta_reduce
  generalize k % h = i at *
  cases ν i
  · simp
  · rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- both differences of `i` and `j` are still allowed -/
def Ap (h : ℕ) (ν : ℕ → Bool) (i j : ℕ) : Prop := ν ((j + h - i) % h) = true ∧ ν ((i + h - j) % h) = true

theorem Ap.symm {h : ℕ} {ν : ℕ → Bool} {i j : ℕ} (H : Ap h ν i j) : Ap h ν j i := ⟨H.2, H.1⟩

theorem exists_pair {R : ℕ → ℕ → Prop} : ∀ l : List ℕ, ¬ l.Pairwise R →
    ∃ a b rest, l.Perm (a :: b :: rest) ∧ ¬ R a b
  | [], h => absurd List.Pairwise.nil h
  | x :: l, h => by
    by_cases hx : ∀ y ∈ l, R x y
    · obtain ⟨a, b, rest, hp, hR⟩ := exists_pair l fun hl => h (List.pairwise_cons.mpr ⟨hx, hl⟩)
      refine ⟨a, b, x :: rest, ?_, hR⟩
      exact (hp.cons x).trans ((List.Perm.swap a x _).trans ((List.Perm.swap b x _).cons a))
    · push Not at hx
      obtain ⟨y, hy, hR⟩ := hx
      exact ⟨x, y, l.erase y, (List.perm_cons_erase hy).cons x, hR⟩

/-- Differences mod `h` do not change under a translation mod `h`. -/
theorem shift_diff {h i j c : ℕ} (hi : i < h) (hj : j < h) :
    ((j + c) % h + h - (i + c) % h) % h = (j + h - i) % h := by
  have h0 : 0 < h := by omega
  have a1 := Nat.mod_lt (j + c) h0
  have a2 := Nat.mod_lt (i + c) h0
  have e : (j + c) % h + h - (i + c) % h + (i + c) ≡ j + h - i + (i + c) [MOD h] := by
    have b1 : (j + c) % h + h - (i + c) % h + (i + c) =
        (j + c) % h + h * (1 + (i + c) / h) := by
      have := Nat.div_add_mod (i + c) h
      rw [Nat.mul_add]; omega
    have b2 : j + h - i + (i + c) = j + c + h * 1 := by omega
    rw [b1, b2]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod]
  exact Nat.ModEq.add_right_cancel' _ e

theorem diff_cases {h a b : ℕ} (ha : a < h) (hb : b < h) :
    (a = b ∧ (b + h - a) % h = 0 ∧ (a + h - b) % h = 0) ∨
      (a < b ∧ (b + h - a) % h = b - a ∧ (a + h - b) % h = h - (b - a)) ∨
      (b < a ∧ (b + h - a) % h = h - (a - b) ∧ (a + h - b) % h = a - b) := by
  have key : ∀ x y, x < y → y < h → (y + h - x) % h = y - x ∧ (x + h - y) % h = h - (y - x) := by
    intro x y hxy hy
    rw [show y + h - x = y - x + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact Or.inr (Or.inl ⟨hab, key a b hab hb⟩)
  · subst hab
    left
    rw [show a + h - a = h by omega, Nat.mod_self]; exact ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨hab, (key b a hab ha).2, (key b a hab ha).1⟩)

/-- the result of the search for a cover `l` -/
def Out (h K : ℕ) (leaf : List ℕ → Bool) (l : List ℕ) : Prop :=
  l.length = K + 2 ∧ ∃ (c : ℕ) (L : List ℕ), L.Perm (l.map fun i => (i + c) % h) ∧ leaf (L.map fun i => 256 ^ i) = true

theorem cls_spec {h : ℕ} (hh : h < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K d : ℕ) (hd : d < h)
    (hc : cls leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K
      (enc (2 * h) fun k => ν (k % h)) d = true)
    (rest : List ℕ) (hlen : rest.length ≤ K) (hlt : ∀ i ∈ rest, i < h)
    (hpw : (0 :: d :: rest).Pairwise (Ap h ν))
    (hcov : ∀ j < h, ∃ x ∈ 0 :: d :: rest, β ((x + h - j) % h) = true) :
    rest.length = K ∧ ∃ L : List ℕ, L.Perm (0 :: d :: rest) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  have h0 : 0 < h := by omega
  have hc' : srch leaf (enc (2 * h) fun k => β (k % h)) (per' h β) (enc (2 * h) fun k => ν (k % h)) R (256 ^ h)
      (enc h (fun _ => true) * 256 ^ h) (enc h fun _ => true) (8 * h) (8 * h + 7) K
      ((enc h (fun _ => true) &&& ((per' h β * 256 ^ 0) >>> (8 * h))) &&& ((per' h β * 256 ^ d) >>> (8 * h)))
      ((enc h (fun _ => true) &&& ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ 0) >>> (8 * h))) &&&
        ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ d) >>> (8 * h)))
      ([d, 0].map fun i => 256 ^ i) = true := hc
  rw [row' _ _ h0, row' _ _ hd, row _ _ h0, row _ _ hd] at hc'
  have p1 := List.pairwise_cons.mp hpw
  have p2 := List.pairwise_cons.mp p1.2
  obtain ⟨h1, L, hL, hl⟩ := srch_spec hh β ν hβ R leaf K _ _ [d, 0] rest
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega) hc' hlen
    (fun y hy => ⟨hlt y hy, by
      simp only [Bool.true_and, Bool.and_eq_true]
      exact ⟨(p1.1 y (List.mem_cons_of_mem _ hy)).1, (p2.1 y hy).1⟩⟩)
    (fun j hj hU => by
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.1] at hb; exact absurd hb (by decide)
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [hU.2] at hb; exact absurd hb (by decide)
        · exact ⟨x, hx, hb⟩)
    (fun x hx y hy => by
      have := ((List.perm_cons_erase hx).pairwise_iff Ap.symm).mp p2.2
      exact ((List.pairwise_cons.mp this).1 y hy).1)
  refine ⟨h1, L, hL.trans ?_, hl⟩
  exact List.Perm.swap 0 d rest

theorem walk_cons (leaf : List ℕ → Bool) (B2 G R P F s h K d : ℕ) (ds : List ℕ) (C : ℕ) :
    walk leaf B2 G R P F s h K (d :: ds) C = true ↔
      cls leaf B2 G R P F s h K C d = true ∧ walk leaf B2 G R P F s h K ds (nxt h C d) = true := by
  have e : walk leaf B2 G R P F s h K (d :: ds) C = (Bool.rec (motive := fun _ => Bool) false
    (walk leaf B2 G R P F s h K ds (nxt h C d)) (cls leaf B2 G R P F s h K C d) : Bool) := rfl
  rw [e, br]
  split <;> simp_all

theorem walk_append (leaf : List ℕ → Bool) (B2 G R P F s h K : ℕ) (l1 l2 : List ℕ) : ∀ C : ℕ,
    walk leaf B2 G R P F s h K (l1 ++ l2) C = true ↔
      walk leaf B2 G R P F s h K l1 C = true ∧ walk leaf B2 G R P F s h K l2 (l1.foldl (nxt h) C) = true := by
  induction l1 with
  | nil => intro C; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | cons d l1 ih => intro C; rw [List.cons_append, walk_cons, walk_cons, ih, List.foldl_cons, and_assoc]

theorem walk_spec {h : ℕ} (hh : h < 255) (β : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K : ℕ) (l : List ℕ) (hlen : l.length ≤ K + 2) (h2 : 2 ≤ l.length) (hlt : ∀ i ∈ l, i < h)
    (hcov : ∀ j < h, ∃ x ∈ l, β ((x + h - j) % h) = true) (ds : List ℕ) :
    ∀ ν : ℕ → Bool, (∀ d ∈ ds, 1 ≤ d ∧ d < h) → (∀ i < h, ν i = true → 1 ≤ i ∧ (i ∈ ds ∨ h - i ∈ ds)) →
      l.Pairwise (Ap h ν) →
      walk leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
        (enc (2 * h) fun k => ν (k % h)) = true → Out h K leaf l := by
  have h0 : 0 < h := by
    match l, h2 with
    | a :: _, _ => have := hlt a (by simp); omega
  induction ds with
  | nil =>
    intro ν _ hall hpw _
    exfalso
    match l, h2 with
    | a :: b :: rest, _ =>
      have := ((List.pairwise_cons.mp hpw).1 b (by simp)).1
      have := (hall _ (Nat.mod_lt _ h0) this).2
      simp at this
  | cons d ds ih =>
    intro ν hds hall hpw hw
    obtain ⟨hd1, hdh⟩ := hds d (by simp)
    rw [walk_cons, nxt_eq hd1 hdh] at hw
    set ν' : ℕ → Bool := fun i => ν i && !decide (i = d) && !decide (i = h - d) with hν'
    by_cases hp : l.Pairwise (Ap h ν')
    · refine ih ν' (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (fun i hi hν => ?_) hp hw.2
      simp only [hν', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hν
      obtain ⟨h1, h3⟩ := hall i hi hν.1.1
      refine ⟨h1, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl ((List.mem_cons.mp h3).resolve_left hν.1.2)
      · exact Or.inr ((List.mem_cons.mp h3).resolve_left (by omega))
    · obtain ⟨a, b, rest, hpm, hab⟩ := exists_pair l hp
      have hA : Ap h ν a b := (List.pairwise_cons.mp ((hpm.pairwise_iff Ap.symm).mp hpw)).1 b (by simp)
      have ha : a < h := hlt a (hpm.mem_iff.mpr (by simp))
      have hb : b < h := hlt b (hpm.mem_iff.mpr (by simp))
      -- one class: a pair with difference `d`
      have one : ∀ a b : ℕ, a < h → l.Perm (a :: b :: rest) → (b + h - a) % h = d → Out h K leaf l := by
        intro a b ha hpm hdiff
        have hmem : ∀ i ∈ a :: b :: rest, i < h := fun i hi => hlt i (hpm.mem_iff.mpr hi)
        let s : ℕ → ℕ := fun i => (i + (h - a)) % h
        have hsa : s a = 0 := by simp only [s]; rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]
        have hsb : s b = d := by simp only [s]; rw [← hdiff]; congr 1; omega
        have hmap : (a :: b :: rest).map s = 0 :: d :: rest.map s := by
          rw [List.map_cons, List.map_cons, hsa, hsb]
        have hl' : rest.length + 2 = l.length := by rw [hpm.length_eq]; rfl
        obtain ⟨e1, L, hL, hleaf⟩ := cls_spec hh β ν hβ R leaf K d hdh hw.1 (rest.map s)
          (by rw [List.length_map]; omega)
          (by intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact Nat.mod_lt _ h0)
          (by
            rw [← hmap, List.pairwise_map]
            refine ((hpm.pairwise_iff Ap.symm).mp hpw).imp_of_mem fun {i j} hi hj hij => ?_
            unfold Ap at *
            rw [shift_diff (hmem i hi) (hmem j hj), shift_diff (hmem j hj) (hmem i hi)]
            exact hij)
          (by
            intro j hj
            obtain ⟨x, hx, hbx⟩ := hcov ((j + a) % h) (Nat.mod_lt _ h0)
            refine ⟨s x, ?_, ?_⟩
            · rw [← hmap]; exact List.mem_map_of_mem (hpm.mem_iff.mp hx)
            · have hxh := hlt x hx
              have e : (s x + h - j) % h = (x + h - (j + a) % h) % h := by
                have e2 := shift_diff (h := h) (i := (j + a) % h) (j := x) (c := h - a) (Nat.mod_lt _ h0) hxh
                have e3 : ((j + a) % h + (h - a)) % h = j := by
                  rw [Nat.mod_add_mod, show j + a + (h - a) = j + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                rw [e3] at e2; exact e2
              rw [e]; exact hbx)
        rw [List.length_map] at e1
        refine ⟨by omega, h - a, L, hL.trans ?_, hleaf⟩
        rw [← hmap]; exact (hpm.map s).symm
      have hor : (b + h - a) % h = d ∨ (a + h - b) % h = d := by
        by_contra hne
        push Not at hne
        apply hab
        have a1 := hall _ (Nat.mod_lt _ h0) hA.1
        have a2 := hall _ (Nat.mod_lt _ h0) hA.2
        have := diff_cases ha hb
        constructor
        · simp only [hν', hA.1, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        · simp only [hν', hA.2, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
      rcases hor with h1 | h1
      · exact one a b ha hpm h1
      · exact one b a hb (hpm.trans (List.Perm.swap b a rest)) h1

/-! ### From speeds to indices -/

theorem mask_spec (f : ℕ → ℕ) (n r : ℕ) :
    (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ).testBit r = true →
      ∃ k < n, f k = r := by
  induction n with
  | zero => intro h; exact absurd h (by simp)
  | succ n ih =>
    intro h
    have h' : ((Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ) ||| 2 ^ f n).testBit r = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h'
    rcases h' with h' | h'
    · obtain ⟨k, hk, hr⟩ := ih h'; exact ⟨k, by omega, hr⟩
    · exact ⟨n, by omega, h'⟩

theorem mask_full {m r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ m) : (2 ^ (m + 1) - 2).testBit r = true := by
  have : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by rw [pow_succ]; omega
  rw [this]
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_two_pow_sub_one]
  simpa using h2

theorem bd_symm {n d N a b : ℕ} (hnd : n ≤ d) (h : a + b = N) : bd n d N a = bd n d N b := by
  have key : ∀ a b, a + b = N → (n * N ≤ d * a ↔ d * b ≤ (d - n) * N) := by
    intro a b hab
    obtain ⟨c, rfl⟩ : ∃ c, d = n + c := ⟨d - n, by omega⟩
    rw [Nat.add_sub_cancel_left, ← hab]
    constructor <;> intro h <;> nlinarith
  have e : ∀ x, bd n d N x = !(decide (n * N ≤ d * x) && decide (d * x ≤ (d - n) * N)) := by
    intro x
    unfold bd
    congr 1
    rw [Bool.eq_iff_iff]
    change ((Nat.ble (n * N) (d * x)) && (Nat.ble (d * x) ((d - n) * N))) = true ↔ _
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  rw [e, e, decide_eq_decide.mpr (key a b h), decide_eq_decide.mpr (key b a (by omega)).symm, Bool.and_comm]

theorem bd_false {n d N x : ℕ} (h : bd n d N x = false) : n * N ≤ d * x ∧ d * x ≤ (d - n) * N := by
  unfold bd at h
  have h' : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N)) = true := by
    cases hq : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N))
    · rw [show Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d x)) (Nat.ble (Nat.mul d x) (Nat.mul (Nat.sub d n) N)) = false from hq] at h
      exact absurd h (by decide)
    · rfl
  have h2 := (Bool.and_eq_true_iff (x := Nat.ble (n * N) (d * x))).mp h'
  exact ⟨Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩

/-- equal up to sign mod `p` -/
def Sg (p a b : ℕ) : Prop := a % p = b % p ∨ (a + b) % p = 0

theorem Sg.mul {p a b : ℕ} (h : Sg p a b) (c : ℕ) : Sg p (c * a) (c * b) := by
  rcases h with h | h
  · left; rw [Nat.mul_mod, h, ← Nat.mul_mod]
  · right; rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem Sg.trans {p a b c : ℕ} (h1 : Sg p a b) (h2 : Sg p b c) : Sg p a c := by
  unfold Sg at *
  simp only [← Nat.dvd_iff_mod_eq_zero] at *
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [h1, h2]
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h2
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← h2, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h1
  · left
    have : a + b ≡ b + c [MOD p] := ((Nat.modEq_zero_iff_dvd).mpr h1).trans ((Nat.modEq_zero_iff_dvd).mpr h2).symm
    rw [Nat.add_comm b c] at this
    exact Nat.ModEq.add_right_cancel' b this

structure Gok (n d p g h : ℕ) : Prop where
  hp : p = 2 * h + 1
  hg : g ^ h % p = p - 1
  hh : h < 255
  hs : ∀ r, 1 ≤ r → r ≤ h → ∃ k < h, min (g ^ k % p) (p - g ^ k % p) = r
  hb : ((Finset.range h).filter fun j => bA n d p g j = true).card ≤ 127
  hne : ∃ k < h, bA n d p g k = false

theorem gok_spec {n d p g h : ℕ} (H : gok n d p g h = true) : Gok n d p g h := by
  unfold gok at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := H
  have h3' : h < 255 := by simpa [Nat.blt_eq] using h3
  have hc := enc_card h3' (bA n d p g)
  rw [mkE_eq] at h5 h6
  have h5' : enc h (bA n d p g) % 255 ≤ 127 := Nat.le_of_ble_eq_true h5
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, h3', ?_, by rw [← hc]; exact h5', ?_⟩
  · intro r hr1 hr2
    have e := Nat.eq_of_beq_eq_true h4
    have hb := mask_full hr1 hr2
    rw [show (2 ^ (h + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add h 1)) 2 from rfl, ← e] at hb
    exact mask_spec (fun k => min (g ^ k % p) (p - g ^ k % p)) h r hb
  · by_contra hall
    push Not at hall
    have : ((Finset.range h).filter fun j => bA n d p g j = true) = Finset.range h :=
      Finset.filter_true_of_mem fun j hj => by simpa using hall j (Finset.mem_range.mp hj)
    rw [this, Finset.card_range] at hc
    have h6' : Nat.beq (enc h (bA n d p g) % 255) h = false := by
      rw [Bool.not_eq_true'] at h6; exact h6
    rw [hc] at h6'
    simp [Nat.beq_eq] at h6'

/-- the finished walk over all differences, for `K + 2` speeds -/
def Wk (n d p g h K : ℕ) (ds : List ℕ) : Prop :=
  walk (fun l => lfo (enc h fun _ => true) (per' h (bB n d p g false)) (per' h (bB n d p g true)) (8 * h) l (enc h fun _ => true))
    (enc (2 * h) fun k => bA n d p g (k % h)) (per' h (bA n d p g))
    (enc h (fun _ => true) * (256 ^ h + 1) - per' h (bA n d p g)) (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
    (enc (2 * h) fun k => (fun i => !Nat.beq i 0) (k % h)) = true

theorem Wk.start (n d p g h K : ℕ) (ds : List ℕ) : Wk n d p g h K (ds.take 0) := rfl

theorem Wk.next {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (m : ℕ) (h1 : Wk n d p g h K (ds.take a))
    (h2 : chk n d p g h K ds a m = true) : Wk n d p g h K (ds.take (a + m)) := by
  unfold Wk at *
  rw [List.take_add, walk_append]
  refine ⟨h1, ?_⟩
  unfold chk at h2
  simp only [fc_eq] at h2
  rw [mkE_eq, per_eq, per_eq] at h2
  exact h2

/-- `ds` holds every difference up to `h / 2` -/
def dok (h : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.ble 1 d && Nat.blt d h) &&
    Nat.beq (ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) (Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2)

theorem dok_spec {h : ℕ} {ds : List ℕ} (H : dok h ds = true) :
    (∀ d ∈ ds, 1 ≤ d ∧ d < h) ∧ ∀ i, 1 ≤ i → i ≤ h / 2 → i ∈ ds := by
  unfold dok at H
  rw [Bool.and_eq_true] at H
  refine ⟨fun d hd => ?_, fun i h1 h2 => ?_⟩
  · have := List.all_eq_true.mp H.1 d hd
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, by simpa [Nat.blt_eq] using this.2⟩
  · have hb := mask_full h1 h2
    have e := Nat.eq_of_beq_eq_true H.2
    rw [show (2 ^ (h / 2 + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2 from rfl, ← e] at hb
    clear e H
    induction ds with
    | nil => exact absurd hb (by simp)
    | cons d ds ih =>
      have hb' : ((ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) ||| 2 ^ d).testBit i = true := hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      rcases hb' with hb' | hb'
      · exact List.mem_cons_of_mem _ (ih hb')
      · rw [hb']; exact List.mem_cons_self ..

/-- A finished search: `p` divides one of `K + 2` speeds, or there is a good time. -/
theorem pok {n d p g h K : ℕ} {ds : List ℕ} (hnd : n ≤ d) (hG : gok n d p g h = true) (hD : dok h ds = true)
    (hW : Wk n d p g h K ds) : POK (K + 2) n d p := by
  obtain ⟨hp, hgh, hh, hs, hb, k0, hk0, hbk0⟩ := gok_spec hG
  obtain ⟨hd1, hd2⟩ := dok_spec hD
  intro y hy hodd
  have h0 : 0 < h := by omega
  have hpp : 0 < p := by omega
  -- indices of the speeds
  have hidx : ∀ i, ∃ x < h, Sg p (y i) (g ^ x) := by
    intro i
    have hne : y i % p ≠ 0 := fun e => hy i (Nat.dvd_of_mod_eq_zero e)
    have hlt := Nat.mod_lt (y i) hpp
    obtain ⟨k, hk, he⟩ := hs (min (y i % p) (p - y i % p)) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hlt' := Nat.mod_lt (g ^ k) hpp
    unfold Sg
    rw [Nat.add_mod]
    by_cases hc : y i % p = g ^ k % p
    · exact Or.inl hc
    · right
      rw [show y i % p + g ^ k % p = p by omega, Nat.mod_self]
  choose x hxh hx using hidx
  -- exponents may be reduced mod `h`
  have hred : ∀ a < h, ∀ t < h, Sg p (g ^ (a + t)) (g ^ ((a + t) % h)) := by
    intro a ha t ht
    rcases Nat.lt_or_ge (a + t) h with hlt | hge
    · left; rw [Nat.mod_eq_of_lt hlt]
    · right
      obtain ⟨r, hr⟩ : ∃ r, a + t = h + r := ⟨a + t - h, by omega⟩
      rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt (show r < h by omega), pow_add,
        show g ^ h * g ^ r + g ^ r = (g ^ h + 1) * g ^ r by ring, Nat.mul_mod, Nat.add_mod, hgh,
        Nat.mod_eq_of_lt (show 1 < p by omega), Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hsg : ∀ i, ∀ t < h, Sg p (g ^ t * y i) (g ^ ((x i + t) % h)) := fun i t ht =>
    ((hx i).mul (g ^ t)).trans (by rw [← pow_add, Nat.add_comm t]; exact hred _ (hxh i) t ht)
  by_cases hcov : ∀ t < h, ∃ i, bA n d p g ((x i + t) % h) = true
  swap
  · -- a time mod `p`
    push Not at hcov
    obtain ⟨t, ht, hgood⟩ := hcov
    refine ⟨p, g ^ t, hpp, fun i => ?_⟩
    have hbi : bd n d p (g ^ ((x i + t) % h) % p) = false := by
      exact Bool.eq_false_of_not_eq_true (hgood i)
    apply bd_false
    rcases hsg i t ht with e | e
    · rw [e]; exact hbi
    · have a1 := Nat.mod_lt (g ^ t * y i) hpp
      have a2 := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
      rw [Nat.add_mod] at e
      rcases Nat.eq_zero_or_pos (g ^ t * y i % p + g ^ ((x i + t) % h) % p) with e0 | e0
      · rw [show g ^ t * y i % p = g ^ ((x i + t) % h) % p by omega]; exact hbi
      · have e1 : g ^ t * y i % p + g ^ ((x i + t) % h) % p = p := by
          rcases Nat.lt_or_ge (g ^ t * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
          · rw [Nat.mod_eq_of_lt hl] at e; omega
          · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e; omega
        rw [bd_symm hnd e1]; exact hbi
  -- the indices cover all times: use an odd time mod `2p`
  let l : List ℕ := (Finset.univ.image x).toList
  have hmem : ∀ a, a ∈ l ↔ ∃ i, x i = a := by intro a; simp [l]
  have hnd' : l.Nodup := Finset.nodup_toList _
  have hlen : l.length ≤ K + 2 := by
    simp only [l, Finset.length_toList]
    exact Finset.card_image_le.trans (by simp)
  have hlt : ∀ a ∈ l, a < h := by intro a ha; obtain ⟨i, rfl⟩ := (hmem a).mp ha; exact hxh i
  have hcov' : ∀ j < h, ∃ a ∈ l, bA n d p g ((a + h - j) % h) = true := by
    intro j hj
    obtain ⟨i, hi⟩ := hcov ((h - j) % h) (Nat.mod_lt _ h0)
    refine ⟨x i, (hmem _).mpr ⟨i, rfl⟩, ?_⟩
    rw [Nat.add_mod_mod, ← Nat.add_sub_assoc (by omega)] at hi; exact hi
  have h2 : 2 ≤ l.length := by
    by_contra hlt2
    have : ∃ a < h, ∀ b ∈ l, b = a := by
      rcases hl : l with _ | ⟨a, l'⟩
      · exact ⟨0, h0, by simp⟩
      · have : l' = [] := by
          rw [hl, List.length_cons] at hlt2
          exact List.length_eq_zero_iff.mp (by omega)
        subst this
        exact ⟨a, hlt a (by rw [hl]; simp), by simp⟩
    obtain ⟨a, ha, hall⟩ := this
    obtain ⟨i, hi⟩ := hcov ((k0 + h - a) % h) (Nat.mod_lt _ h0)
    rw [hall (x i) ((hmem _).mpr ⟨i, rfl⟩), Nat.add_mod_mod, show a + (k0 + h - a) = k0 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk0, hbk0] at hi
    exact absurd hi (by decide)
  obtain ⟨hK, c, L, hL, hleaf⟩ := walk_spec hh (bA n d p g) hb _ _ K l hlen h2 hlt hcov' ds (fun i => !Nat.beq i 0) hd1
    (fun i hi hν => by
      have hi0 : i ≠ 0 := by rintro rfl; exact absurd hν (by decide)
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (h / 2) i with hc | hc
      · exact Or.inr (hd2 _ (by omega) (by omega))
      · exact Or.inl (hd2 _ (by omega) hc))
    (by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hnd'
      have := diff_cases (hlt a ha) (hlt b hb)
      have ha' := hlt a ha
      have hb' := hlt b hb
      constructor
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega) hW
  have hinj : Function.Injective x := by
    have hcard : (Finset.univ.image x).card = (Finset.univ : Finset (Fin (K + 2))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.length_toList _).symm.trans hK
    exact fun i j hij => Finset.card_image_iff.mp hcard (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  -- parities, moved along with the translation by `c`
  let e : ℕ → Bool := fun a => decide (∃ i, (x i + c) % h = a ∧ y i % 2 = 1)
  have hshift : ∀ i j, (x i + c) % h = (x j + c) % h → i = j := by
    intro i j hij
    have : x i ≡ x j [MOD h] := Nat.ModEq.add_right_cancel' c hij
    exact hinj (by rwa [Nat.ModEq, Nat.mod_eq_of_lt (hxh i), Nat.mod_eq_of_lt (hxh j)] at this)
  have he : ∀ i, e ((x i + c) % h) = decide (y i % 2 = 1) := by
    intro i
    simp only [e]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨j, hj, hjy⟩; rwa [hshift j i hj] at hjy
    · exact fun hi => ⟨i, rfl, hi⟩
  have hLmem : ∀ i, (x i + c) % h ∈ L := fun i =>
    hL.mem_iff.mpr (List.mem_map_of_mem (f := fun a => (a + c) % h) ((hmem _).mpr ⟨i, rfl⟩))
  obtain ⟨j, hj, _, hgood⟩ := lfo_spec (bB n d p g) L
    (by intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (hL.mem_iff.mp ha); exact Nat.mod_lt _ h0) (fun _ => true) hleaf e
    (by
      obtain ⟨i, hi⟩ := hodd
      exact ⟨_, hLmem i, by rw [he i, decide_eq_true_eq]; omega⟩)
  -- the time `t` in the old coordinates
  obtain ⟨t, ht, hti⟩ : ∃ t < h, ∀ i, ((x i + c) % h + h - j) % h = (x i + t) % h := by
    refine ⟨(c + (h - j)) % h, Nat.mod_lt _ h0, fun i => ?_⟩
    rw [Nat.add_sub_assoc hj.le, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  let m0 := g ^ t % p
  let s := if m0 % 2 = 1 then m0 else m0 + p
  have hs2 : s % 2 = 1 := by simp only [s]; split <;> omega
  have hsp : s % p = g ^ t % p := by
    simp only [s, m0]; split
    · exact Nat.mod_mod _ _
    · rw [Nat.add_mod_right, Nat.mod_mod]
  refine ⟨2 * p, s, by omega, fun i => ?_⟩
  have hbi := hgood _ (hLmem i)
  rw [he i, hti i] at hbi
  apply bd_false
  have hsy : Sg p (s * y i) (g ^ ((x i + t) % h)) := by
    have : Sg p (s * y i) (g ^ t * y i) := by left; rw [Nat.mul_mod, hsp, ← Nat.mul_mod]
    exact this.trans (hsg i t ht)
  have hmlt := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
  have hzlt := Nat.mod_lt (s * y i) (show 0 < 2 * p by omega)
  have hz2 : s * y i % (2 * p) % 2 = y i % 2 := by
    rw [Nat.mod_mul_right_mod, Nat.mul_mod, hs2, Nat.one_mul, Nat.mod_mod]
  have hzp : s * y i % (2 * p) % p = s * y i % p := Nat.mod_mul_left_mod _ _ _
  have hbi' : bd n d (2 * p) (if Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true
      then g ^ ((x i + t) % h) % p else g ^ ((x i + t) % h) % p + p) = false := by
    rw [← br]; exact hbi
  have ebeq : (Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true) ↔
      g ^ ((x i + t) % h) % p % 2 = y i % 2 := by
    rw [Nat.beq_eq]
    rcases Nat.mod_two_eq_zero_or_one (y i) with h1 | h1 <;> simp [h1]
  simp only [ebeq] at hbi'
  have hsy' : s * y i % p = g ^ ((x i + t) % h) % p ∨ s * y i % p + g ^ ((x i + t) % h) % p = 0 ∨
      s * y i % p + g ^ ((x i + t) % h) % p = p := by
    rcases hsy with e1 | e1
    · exact Or.inl e1
    · right
      have a1 := Nat.mod_lt (s * y i) hpp
      rw [Nat.add_mod] at e1
      rcases Nat.lt_or_ge (s * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at e1; exact Or.inl e1
      · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e1; right; omega
  rw [← hzp] at hsy'
  generalize s * y i % (2 * p) = z at *
  generalize g ^ ((x i + t) % h) % p = m at *
  have hzz : z % p = z ∧ z < p ∨ z % p = z - p ∧ p ≤ z := by
    rcases Nat.lt_or_ge z p with hl | hl
    · exact Or.inl ⟨Nat.mod_eq_of_lt hl, hl⟩
    · right; rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hl⟩
  split at hbi'
  · by_cases hzm : z = m
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m) hnd (by omega)]; exact hbi'
  · by_cases hzm : z = m + p
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m + p) hnd (by omega)]; exact hbi'
/-! ### Slices of one class: the first loop of the search runs over a window of its candidates -/

/-- the lanes of `X` below `k` -/
def lowL (X k : Nat) : Nat := Nat.land X (Nat.sub (Nat.pow 256 k) 1)

/-- the heavy candidates of a node with `r + 1` elements to choose -/
def hvy (B2 O s7 r U A : Nat) : Nat :=
  Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
    (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7)

/-- the branch set of that node: the heavy candidates, or the killers of an open time with few killers -/
def bset (B2 R P O O1 s s7 r U A : Nat) : Nat :=
  if Nat.beq (pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) P = true then hvy B2 O s7 r U A
  else A &&& ((B2 * pickF P O1 U ((A * R) >>> s) ((hvy B2 O s7 r U A % 255 - 5) / 2) 1) >>> s)

/-- the search with `r + 1` elements to choose, its first loop restricted to the candidates in `[lo, hi)` -/
def srchW (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 r lo hi U A : Nat) (acc : List Nat) : Bool :=
  if hvy B2 O s7 r U A = 0 then Nat.ble 1 U else if U = 0 then false else
    loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
      ((lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo) % 255)
      (A ^^^ lowL (bset B2 R P O O1 s s7 r U A) lo)
      (lowL (bset B2 R P O O1 s s7 r U A) hi ^^^ lowL (lowL (bset B2 R P O O1 s s7 r U A) hi) lo)

/-- the part `[lo, hi)` of the class of the difference number `a` of `ds`, for `K + 3` speeds -/
def slc (n d p g h K : Nat) (ds : List Nat) (a lo hi : Nat) : Bool :=
  fc (Nat.pow 256 h) fun P => fc (mkE h fun _ => true) fun F => fc (per h (bA n d p g)) fun B2 =>
  fc (per' h (bA n d p g)) fun G => fc (per h fun k => Bool.not (Nat.beq k 0)) fun C => fc (ds.getD a 0) fun e =>
  (fun C => srchW (fun l => lfo F (per' h (bB n d p g false)) (per' h (bB n d p g true)) (Nat.mul 8 h) l F)
    B2 G C (Nat.sub (Nat.mul F (Nat.succ P)) G) P (Nat.mul F P) F (Nat.mul 8 h) (Nat.add (Nat.mul 8 h) 7) K lo hi
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) (Nat.mul 8 h))) (Nat.shiftRight (Nat.mul G (Nat.pow 256 e)) (Nat.mul 8 h)))
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) (Nat.mul 8 h))) (Nat.shiftRight (Nat.mul C (Nat.pow 256 e)) (Nat.mul 8 h)))
    (List.cons (Nat.pow 256 e) (List.cons (Nat.pow 256 0) List.nil))) ((ds.take a).foldl (nxt h) C)

/-- `f` holds on the windows `[lo, w₁), [w₁, w₂), ...`, and the last bound is at least `n` -/
def Wins (f : ℕ → ℕ → Bool) (n : ℕ) : ℕ → List ℕ → Prop
  | lo, [] => n ≤ lo
  | lo, hi :: ws => f lo hi = true ∧ Wins f n hi ws

theorem lowL_enc {n : ℕ} (S : ℕ → Bool) (k : ℕ) : lowL (enc n S) k = enc n fun i => S i && decide (i < k) := by
  change enc n S &&& (256 ^ k - 1) = _
  rw [enc_and]
  refine enc_congr fun i _ => ?_
  rw [pow256, Nat.testBit_two_pow_sub_one]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem wins_ex {f : ℕ → ℕ → Bool} {n b : ℕ} (hb : b < n) :
    ∀ (ws : List ℕ) (lo : ℕ), Wins f n lo ws → lo ≤ b → ∃ lo' hi, f lo' hi = true ∧ lo' ≤ b ∧ b < hi
  | [], lo, h, hl => absurd (show n ≤ lo from h) (by omega)
  | hi :: ws, lo, h, hl => by
    rcases Nat.lt_or_ge b hi with h1 | h1
    · exact ⟨lo, hi, h.1, hl, h1⟩
    · exact wins_ex hb ws hi h.2 h1

/-- the loop succeeds iff every candidate does, each with the earlier candidates removed -/
theorem loop_iff {n : ℕ} (child : ℕ → ℕ → Bool) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → ((Finset.range n).filter fun i => C i = true).card ≤ fuel →
      (loopF (256 ^ n) child fuel (enc n V) (enc n C) = true ↔
        ∀ b < n, C b = true → child (256 ^ b) (enc n fun i => V i && !(C i && decide (i < b))) = true) := by
  induction fuel with
  | zero =>
    intro C V _ hc
    have h0 : ∀ i < n, C i = false := by
      have := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
      rw [Finset.filter_eq_empty_iff] at this
      exact fun i hi => by simpa using this (Finset.mem_range.mpr hi)
    refine ⟨fun _ b hb hC => ?_, fun _ => ?_⟩
    · rw [h0 b hb] at hC; exact absurd hC (by decide)
    · have e : enc n C = 0 := enc_eq_zero.mpr h0
      change Nat.beq (enc n C) 0 = true
      rw [Nat.beq_eq]; exact e
  | succ f ih =>
    intro C V hCV hc
    by_cases h0 : enc n C = 0
    · rw [loopF, if_pos h0]
      have h1 := enc_eq_zero.mp h0
      exact ⟨fun _ b hb hC => by rw [h1 b hb] at hC; exact absurd hC (by decide), fun _ => rfl⟩
    · obtain ⟨b, hb, hCb, hmin, hg⟩ := enc_low h0
      rw [loopF, if_neg h0, hg, enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)]
      have hc' : ((Finset.range n).filter fun i => (C i && !decide (i = b)) = true).card ≤ f := by
        have e : ((Finset.range n).filter fun i => (C i && !decide (i = b)) = true) =
            ((Finset.range n).filter fun i => C i = true).erase b := by
          ext i; simp only [Finset.mem_filter, Finset.mem_erase, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; tauto
        rw [e, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hCb⟩)]
        omega
      have IH := ih (fun i => C i && !decide (i = b)) (fun i => V i && !decide (i = b))
        (fun i hi h => by simp only [Bool.and_eq_true] at h ⊢; exact ⟨hCV i hi h.1, h.2⟩) hc'
      have e0 : (enc n fun i => V i && !(C i && decide (i < b))) = enc n V := by
        refine enc_congr fun i _ => ?_
        by_cases hib : i < b
        · simp [hmin i hib]
        · simp [hib]
      have e1 : ∀ x < n, C x = true → x ≠ b →
          (enc n fun i => (V i && !decide (i = b)) && !((C i && !decide (i = b)) && decide (i < x))) =
            enc n fun i => V i && !(C i && decide (i < x)) := by
        intro x _ hx hxb
        have hbx : b < x := by
          rcases Nat.lt_trichotomy b x with h | h | h
          · exact h
          · exact absurd h.symm hxb
          · rw [hmin x h] at hx; exact absurd hx (by decide)
        refine enc_congr fun i _ => ?_
        by_cases hib : i = b
        · subst hib; simp [hCb, hbx]
        · simp [hib]
      constructor
      · intro h x hx hCx
        split at h
        · rename_i hch
          by_cases hxb : x = b
          · subst hxb; rw [e0]; exact hch
          · rw [← e1 x hx hCx hxb]
            exact IH.mp h x hx (by simp [hCx, hxb])
        · exact absurd h (by decide)
      · intro h
        have h1 := h b hb hCb
        rw [e0] at h1
        rw [if_pos h1]
        refine IH.mpr fun x hx hCx => ?_
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hCx
        rw [e1 x hx hCx.1 hCx.2]
        exact h x hx hCx.1

theorem srch_bset (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if hvy B2 O s7 r U A = 0 then Nat.ble 1 U else if U = 0 then false else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          (bset B2 R P O O1 s s7 r U A % 255) A (bset B2 R P O O1 s s7 r U A) := srch_succ ..

theorem bset_enc {n : ℕ} (B2 R P O O1 s s7 r U : ℕ) (V : ℕ → Bool) :
    ∃ S : ℕ → Bool, bset B2 R P O O1 s s7 r U (enc n V) = enc n S ∧ ∀ i < n, S i = true → V i = true := by
  have key : ∀ X, ∃ S : ℕ → Bool, enc n V &&& X = enc n S ∧ ∀ i < n, S i = true → V i = true := fun X =>
    ⟨_, enc_and n V X, fun i _ h => by simp only [Bool.and_eq_true] at h; exact h.1⟩
  unfold bset
  split
  · exact key _
  · exact key _

/-- the windows together give the whole search -/
theorem srchW_ok {n : ℕ} (hn0 : 0 < n) (hn : n < 255) (leaf : List ℕ → Bool) (B2 G C R O O1 s s7 r U : ℕ) (V : ℕ → Bool)
    (acc : List ℕ) (ws : List ℕ)
    (hw : Wins (fun lo hi => srchW leaf B2 G C R (256 ^ n) O O1 s s7 r lo hi U (enc n V) acc) n 0 ws) :
    srch leaf B2 G C R (256 ^ n) O O1 s s7 (r + 1) U (enc n V) acc = true := by
  rw [srch_bset]
  have h1 : ∃ hi, srchW leaf B2 G C R (256 ^ n) O O1 s s7 r 0 hi U (enc n V) acc = true := by
    cases ws with
    | nil => exact absurd (show n ≤ 0 from hw) (by omega)
    | cons hi ws => exact ⟨hi, hw.1⟩
  obtain ⟨hi1, h1⟩ := h1
  unfold srchW at h1
  by_cases hH : hvy B2 O s7 r U (enc n V) = 0
  · rw [if_pos hH] at h1 ⊢; exact h1
  rw [if_neg hH] at h1 ⊢
  by_cases hU : U = 0
  · rw [if_pos hU] at h1; exact absurd h1 (by decide)
  rw [if_neg hU]
  obtain ⟨S, hS, hSV⟩ := bset_enc (n := n) B2 R (256 ^ n) O O1 s s7 r U V
  rw [hS, loop_iff _ _ S V hSV (enc_card hn S).ge]
  intro b hb hSb
  obtain ⟨lo, hi, h, hlo, hhi⟩ := wins_ex hb ws 0 hw (Nat.zero_le _)
  unfold srchW at h
  rw [if_neg hH, if_neg hU, hS, lowL_enc, lowL_enc, lowL_enc, enc_xor, enc_xor] at h
  rw [loop_iff _ _ _ _ (fun i hi' h => by
    have := hSV i hi'
    cases hs : S i <;> cases hv : V i <;> simp_all) (enc_card hn _).ge] at h
  have h2 := h b hb (by simp [hSb, hhi, show ¬ b < lo by omega])
  have e : (enc n fun i => (V i ^^ (S i && decide (i < lo))) &&
      !(((S i && decide (i < hi)) ^^ ((S i && decide (i < hi)) && decide (i < lo))) && decide (i < b))) =
      enc n fun i => V i && !(S i && decide (i < b)) := by
    refine enc_congr fun i hi' => ?_
    have h3 := hSV i hi'
    have d1 : decide (i < lo) = true → decide (i < b) = true := by simp only [decide_eq_true_eq]; omega
    have d2 : decide (i < b) = true → decide (i < hi) = true := by simp only [decide_eq_true_eq]; omega
    revert h3 d1 d2
    generalize decide (i < lo) = x1; generalize decide (i < b) = x2; generalize decide (i < hi) = x3
    generalize S i = x4; generalize V i = x5
    revert x1 x2 x3 x4 x5; decide
  rw [e] at h2
  exact h2

/-- a class checked in slices -/
theorem chk_of_slc {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (h0 : 0 < h) (hh : h < 255) (ha : a < ds.length) (ws : List ℕ)
    (hw : Wins (slc n d p g h K ds a) h 0 ws) : chk n d p g h (K + 1) ds a 1 = true := by
  have e1 : (ds.drop a).take 1 = [ds.getD a 0] := by
    rw [List.drop_eq_getElem_cons ha, List.take_succ_cons, List.take_zero, List.getD_eq_getElem _ _ ha]
  unfold chk
  simp only [fc_eq]
  rw [e1, walk_cons]
  refine ⟨?_, rfl⟩
  unfold cls
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Bool, Nat.land (Nat.land (mkE h fun _ => true)
      (Nat.shiftRight (Nat.mul ((ds.take a).foldl (nxt h) (per h fun k => Bool.not (Nat.beq k 0))) (Nat.pow 256 0)) (Nat.mul 8 h)))
      (Nat.shiftRight (Nat.mul ((ds.take a).foldl (nxt h) (per h fun k => Bool.not (Nat.beq k 0))) (Nat.pow 256 (ds.getD a 0))) (Nat.mul 8 h)) =
      enc h V := ⟨_, by rw [mkE_eq]; exact (congrArg (· &&& _) (enc_and h _ _)).trans (enc_and h _ _)⟩
  rw [hV]
  refine srchW_ok h0 hh _ _ _ _ _ _ _ _ _ _ _ V _ ws ?_
  rw [← hV]
  exact hw
/-- Ten coprime speeds with a small subset gcd sum: if the primes of `Ps` pass the sieve and `Q` lists divisors of speeds, the
product of the speeds is too large, so a time with separation `n / d` exists. -/
theorem bounded {K n d S : ℕ} (hK : 0 < K) (hn : 0 < n) (hnd : n ≤ d) (Q Ps : List ℕ) (hP : ∀ p ∈ Ps, POK K n d p)
    (hco : (Q ++ Ps).Pairwise Nat.Coprime) (hbig : S ^ K < K ^ K * (Q ++ Ps).prod)
    (w : Fin K → ℕ) (hw : ∀ i, 0 < w i) (hg : Finset.univ.gcd w = 1) (hQ : ∀ q ∈ Q, ∃ i, q ∣ w i)
    (hs : (∑ T ∈ (Finset.univ : Finset (Fin K)).powerset.erase ∅, T.gcd w) ≤ S) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ (n : ℝ) / d := by
  have hd : 0 < d := by omega
  by_contra hno
  have hodd : ∃ i, ¬ 2 ∣ w i := by
    by_contra h
    push Not at h
    have : 2 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => h i
    rw [hg] at this; omega
  have hdiv : ∀ q ∈ Q ++ Ps, q ∣ ∏ i, w i := by
    intro q hq
    suffices h : ∃ i, q ∣ w i by
      obtain ⟨i, hi⟩ := h
      exact hi.trans (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
    rcases List.mem_append.mp hq with hq | hq
    · exact hQ q hq
    · by_contra h
      push Not at h
      obtain ⟨N, s, hN, hs⟩ := hP q hq w h hodd
      exact hno ⟨(s : ℝ) / N, by positivity, fun i => dist_of_mod hN hd hnd (hs i).1 (hs i).2⟩
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun i _ => hw i) (list_prod_dvd _ hco hdiv)
  have h2 := amgm_nat K hK w
  have h3 : (∑ i, w i) ^ K ≤ S ^ K := Nat.pow_le_pow_left ((sum_le_gcd_sum_gen w).trans hs) K
  have h4 := Nat.mul_le_mul_left (K ^ K) h1
  omega

/-! ### The finite checks -/

theorem Wk.done {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (h1 : Wk n d p g h K (ds.take a)) (h2 : ds.length ≤ a) :
    Wk n d p g h K ds := by rwa [List.take_of_length_le h2] at h1

def ds103 : List ℕ := [6, 9, 10, 17, 21, 22, 24, 25, 1, 2, 3, 4, 8, 11, 13, 14, 15, 16, 18, 19, 20, 23, 5, 12, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c103_0 : PLift (chk 1 13 103 5 51 8 ds103 0 25 = true) := ⟨by decide +kernel⟩
def g103 : PLift (gok 1 13 103 5 51 = true ∧ dok 51 ds103 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p103 : POK 10 1 13 103 :=
  pok (n := 1) (d := 13) (p := 103) (g := 5) (h := 51) (K := 8) (ds := ds103) (by decide) g103.down.1 g103.down.2
    (Wk.done ((Wk.start _ _ _ _ _ _ _).next 25
    c103_0.down) (by decide))

def ds107 : List ℕ := [2, 14, 18, 19, 26, 1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 17, 20, 22, 23, 24, 7, 9, 21, 25, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c107_0 : PLift (chk 1 13 107 7 53 8 ds107 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c107_1 : PLift (chk 1 13 107 7 53 8 ds107 1 25 = true) := ⟨by decide +kernel⟩
def g107 : PLift (gok 1 13 107 7 53 = true ∧ dok 53 ds107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p107 : POK 10 1 13 107 :=
  pok (n := 1) (d := 13) (p := 107) (g := 7) (h := 53) (K := 8) (ds := ds107) (by decide) g107.down.1 g107.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c107_0.down).next 25
    c107_1.down) (by decide))

def ds113 : List ℕ := [2, 3, 6, 10, 11, 18, 22, 1, 4, 7, 8, 9, 13, 14, 15, 16, 19, 20, 21, 23, 25, 26, 5, 17, 24, 27, 28, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c113_0 : PLift (chk 1 13 113 5 56 8 ds113 0 28 = true) := ⟨by decide +kernel⟩
def g113 : PLift (gok 1 13 113 5 56 = true ∧ dok 56 ds113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p113 : POK 10 1 13 113 :=
  pok (n := 1) (d := 13) (p := 113) (g := 5) (h := 56) (K := 8) (ds := ds113) (by decide) g113.down.1 g113.down.2
    (Wk.done ((Wk.start _ _ _ _ _ _ _).next 28
    c113_0.down) (by decide))

def ds127 : List ℕ := [4, 5, 19, 30, 31, 2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 26, 27, 28, 29, 17, 18, 25, 1, 8, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c127_0 : PLift (chk 1 13 127 3 63 8 ds127 0 31 = true) := ⟨by decide +kernel⟩
def g127 : PLift (gok 1 13 127 3 63 = true ∧ dok 63 ds127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p127 : POK 10 1 13 127 :=
  pok (n := 1) (d := 13) (p := 127) (g := 3) (h := 63) (K := 8) (ds := ds127) (by decide) g127.down.1 g127.down.2
    (Wk.done ((Wk.start _ _ _ _ _ _ _).next 31
    c127_0.down) (by decide))

def ds131 : List ℕ := [15, 32, 1, 2, 3, 5, 6, 7, 8, 10, 11, 14, 16, 19, 20, 21, 23, 24, 26, 27, 28, 31, 9, 12, 13, 17, 25, 29, 30, 4, 22, 18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c131_0 : PLift (slc 1 13 131 10 65 7 ds131 0 0 37 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c131_1 : PLift (slc 1 13 131 10 65 7 ds131 0 37 65 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c131_2 : PLift (chk 1 13 131 10 65 8 ds131 1 31 = true) := ⟨by decide +kernel⟩
def g131 : PLift (gok 1 13 131 10 65 = true ∧ dok 65 ds131 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p131 : POK 10 1 13 131 :=
  pok (n := 1) (d := 13) (p := 131) (g := 10) (h := 65) (K := 8) (ds := ds131) (by decide) g131.down.1 g131.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [37, 65] ⟨c131_0.down, c131_1.down, Nat.le_refl _⟩)).next 31
    c131_2.down) (by decide))

def ds137 : List ℕ := [4, 26, 29, 34, 1, 2, 3, 6, 9, 10, 11, 12, 14, 15, 17, 19, 20, 21, 22, 24, 27, 28, 32, 33, 5, 8, 13, 16, 18, 23, 25, 7, 31, 30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c137_0 : PLift (chk 1 13 137 6 68 8 ds137 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c137_1 : PLift (chk 1 13 137 6 68 8 ds137 1 33 = true) := ⟨by decide +kernel⟩
def g137 : PLift (gok 1 13 137 6 68 = true ∧ dok 68 ds137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p137 : POK 10 1 13 137 :=
  pok (n := 1) (d := 13) (p := 137) (g := 6) (h := 68) (K := 8) (ds := ds137) (by decide) g137.down.1 g137.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c137_0.down).next 33
    c137_1.down) (by decide))

def ds139 : List ℕ := [2, 10, 18, 32, 1, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 22, 23, 26, 27, 30, 31, 33, 34, 3, 5, 19, 21, 24, 25, 29, 8, 28, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c139_0 : PLift (chk 1 13 139 17 69 8 ds139 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c139_1 : PLift (chk 1 13 139 17 69 8 ds139 2 32 = true) := ⟨by decide +kernel⟩
def g139 : PLift (gok 1 13 139 17 69 = true ∧ dok 69 ds139 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p139 : POK 10 1 13 139 :=
  pok (n := 1) (d := 13) (p := 139) (g := 17) (h := 69) (K := 8) (ds := ds139) (by decide) g139.down.1 g139.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 2
    c139_0.down).next 32
    c139_1.down) (by decide))

def ds149 : List ℕ := [5, 1, 2, 6, 7, 8, 9, 12, 13, 16, 17, 18, 20, 22, 27, 28, 30, 31, 32, 33, 35, 36, 3, 10, 11, 14, 15, 19, 21, 23, 24, 26, 34, 37, 4, 29, 25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c149_0 : PLift (chk 1 13 149 8 74 8 ds149 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c149_1 : PLift (chk 1 13 149 8 74 8 ds149 1 36 = true) := ⟨by decide +kernel⟩
def g149 : PLift (gok 1 13 149 8 74 = true ∧ dok 74 ds149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p149 : POK 10 1 13 149 :=
  pok (n := 1) (d := 13) (p := 149) (g := 8) (h := 74) (K := 8) (ds := ds149) (by decide) g149.down.1 g149.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c149_0.down).next 36
    c149_1.down) (by decide))

def ds151 : List ℕ := [37, 1, 3, 4, 5, 7, 9, 12, 13, 15, 16, 17, 19, 22, 23, 25, 26, 27, 28, 30, 31, 33, 36, 2, 6, 11, 14, 20, 21, 24, 29, 32, 34, 35, 8, 18, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c151_0 : PLift (chk 1 13 151 7 75 8 ds151 0 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c151_1 : PLift (chk 1 13 151 7 75 8 ds151 3 34 = true) := ⟨by decide +kernel⟩
def g151 : PLift (gok 1 13 151 7 75 = true ∧ dok 75 ds151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p151 : POK 10 1 13 151 :=
  pok (n := 1) (d := 13) (p := 151) (g := 7) (h := 75) (K := 8) (ds := ds151) (by decide) g151.down.1 g151.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 3
    c151_0.down).next 34
    c151_1.down) (by decide))

def ds157 : List ℕ := [2, 6, 7, 8, 9, 10, 13, 14, 18, 21, 22, 23, 25, 26, 28, 29, 32, 33, 35, 37, 38, 1, 3, 5, 11, 12, 16, 17, 20, 24, 27, 31, 36, 39, 30, 34, 4, 19, 15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c157_0 : PLift (slc 1 13 157 5 78 7 ds157 0 0 26 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c157_1 : PLift (slc 1 13 157 5 78 7 ds157 0 26 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c157_2 : PLift (slc 1 13 157 5 78 7 ds157 0 50 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c157_3 : PLift (chk 1 13 157 5 78 8 ds157 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c157_4 : PLift (chk 1 13 157 5 78 8 ds157 2 37 = true) := ⟨by decide +kernel⟩
def g157 : PLift (gok 1 13 157 5 78 = true ∧ dok 78 ds157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p157 : POK 10 1 13 157 :=
  pok (n := 1) (d := 13) (p := 157) (g := 5) (h := 78) (K := 8) (ds := ds157) (by decide) g157.down.1 g157.down.2
    (Wk.done ((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [26, 50, 78] ⟨c157_0.down, c157_1.down, c157_2.down, Nat.le_refl _⟩)).next 1
    c157_3.down).next 37
    c157_4.down) (by decide))

def ds163 : List ℕ := [1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 32, 34, 35, 37, 7, 10, 12, 14, 26, 28, 29, 30, 31, 33, 39, 4, 36, 38, 40, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c163_0 : PLift (slc 1 13 163 18 81 7 ds163 0 0 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c163_1 : PLift (slc 1 13 163 18 81 7 ds163 0 38 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c163_2 : PLift (chk 1 13 163 18 81 8 ds163 1 39 = true) := ⟨by decide +kernel⟩
def g163 : PLift (gok 1 13 163 18 81 = true ∧ dok 81 ds163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p163 : POK 10 1 13 163 :=
  pok (n := 1) (d := 13) (p := 163) (g := 18) (h := 81) (K := 8) (ds := ds163) (by decide) g163.down.1 g163.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [38, 81] ⟨c163_0.down, c163_1.down, Nat.le_refl _⟩)).next 39
    c163_2.down) (by decide))

def ds167 : List ℕ := [1, 3, 5, 6, 7, 10, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 35, 40, 8, 15, 29, 31, 33, 36, 37, 38, 39, 41, 4, 9, 11, 13, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c167_0 : PLift (chk 1 13 167 13 83 8 ds167 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c167_1 : PLift (chk 1 13 167 13 83 8 ds167 1 40 = true) := ⟨by decide +kernel⟩
def g167 : PLift (gok 1 13 167 13 83 = true ∧ dok 83 ds167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p167 : POK 10 1 13 167 :=
  pok (n := 1) (d := 13) (p := 167) (g := 13) (h := 83) (K := 8) (ds := ds167) (by decide) g167.down.1 g167.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c167_0.down).next 40
    c167_1.down) (by decide))

def ds173 : List ℕ := [2, 5, 6, 8, 9, 10, 13, 14, 16, 19, 25, 26, 29, 30, 33, 34, 37, 1, 3, 4, 7, 12, 15, 18, 20, 21, 23, 24, 27, 31, 32, 35, 36, 38, 40, 41, 42, 43, 17, 22, 28, 39, 11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c173_0 : PLift (slc 1 13 173 5 86 7 ds173 0 0 52 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c173_1 : PLift (slc 1 13 173 5 86 7 ds173 0 52 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c173_2 : PLift (chk 1 13 173 5 86 8 ds173 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c173_3 : PLift (chk 1 13 173 5 86 8 ds173 2 41 = true) := ⟨by decide +kernel⟩
def g173 : PLift (gok 1 13 173 5 86 = true ∧ dok 86 ds173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p173 : POK 10 1 13 173 :=
  pok (n := 1) (d := 13) (p := 173) (g := 5) (h := 86) (K := 8) (ds := ds173) (by decide) g173.down.1 g173.down.2
    (Wk.done ((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [52, 86] ⟨c173_0.down, c173_1.down, Nat.le_refl _⟩)).next 1
    c173_2.down).next 41
    c173_3.down) (by decide))

def ds179 : List ℕ := [1, 3, 5, 7, 8, 9, 16, 18, 20, 22, 23, 26, 33, 35, 37, 38, 39, 41, 42, 44, 2, 4, 10, 11, 14, 15, 17, 21, 24, 27, 28, 29, 30, 31, 32, 34, 36, 40, 43, 12, 13, 19, 25, 6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c179_0 : PLift (chk 1 13 179 11 89 8 ds179 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c179_1 : PLift (chk 1 13 179 11 89 8 ds179 1 43 = true) := ⟨by decide +kernel⟩
def g179 : PLift (gok 1 13 179 11 89 = true ∧ dok 89 ds179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p179 : POK 10 1 13 179 :=
  pok (n := 1) (d := 13) (p := 179) (g := 11) (h := 89) (K := 8) (ds := ds179) (by decide) g179.down.1 g179.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c179_0.down).next 43
    c179_1.down) (by decide))

def ds181 : List ℕ := [2, 3, 6, 7, 8, 10, 15, 16, 17, 19, 21, 27, 28, 30, 31, 37, 39, 40, 41, 42, 44, 1, 5, 9, 11, 12, 13, 14, 18, 20, 22, 23, 24, 26, 33, 34, 35, 38, 43, 45, 32, 36, 4, 25, 29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c181_0 : PLift (chk 1 13 181 24 90 8 ds181 0 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c181_1 : PLift (chk 1 13 181 24 90 8 ds181 2 43 = true) := ⟨by decide +kernel⟩
def g181 : PLift (gok 1 13 181 24 90 = true ∧ dok 90 ds181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p181 : POK 10 1 13 181 :=
  pok (n := 1) (d := 13) (p := 181) (g := 24) (h := 90) (K := 8) (ds := ds181) (by decide) g181.down.1 g181.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 2
    c181_0.down).next 43
    c181_1.down) (by decide))

def ds191 : List ℕ := [2, 12, 16, 21, 25, 26, 29, 31, 35, 36, 39, 42, 43, 46, 47, 1, 3, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 20, 22, 23, 27, 30, 33, 34, 37, 38, 40, 41, 44, 45, 8, 15, 32, 24, 28, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c191_0 : PLift (slc 1 13 191 33 95 7 ds191 0 0 79 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c191_1 : PLift (slc 1 13 191 33 95 7 ds191 0 79 95 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c191_2 : PLift (chk 1 13 191 33 95 8 ds191 1 46 = true) := ⟨by decide +kernel⟩
def g191 : PLift (gok 1 13 191 33 95 = true ∧ dok 95 ds191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p191 : POK 10 1 13 191 :=
  pok (n := 1) (d := 13) (p := 191) (g := 33) (h := 95) (K := 8) (ds := ds191) (by decide) g191.down.1 g191.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [79, 95] ⟨c191_0.down, c191_1.down, Nat.le_refl _⟩)).next 46
    c191_2.down) (by decide))

def ds193 : List ℕ := [6, 7, 8, 9, 11, 13, 17, 18, 24, 26, 28, 29, 32, 34, 37, 47, 1, 3, 5, 10, 15, 19, 20, 21, 22, 23, 25, 27, 30, 31, 33, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 48, 4, 16, 42, 12, 14, 2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c193_0 : PLift (chk 1 13 193 17 96 8 ds193 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c193_1 : PLift (chk 1 13 193 17 96 8 ds193 1 47 = true) := ⟨by decide +kernel⟩
def g193 : PLift (gok 1 13 193 17 96 = true ∧ dok 96 ds193 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p193 : POK 10 1 13 193 :=
  pok (n := 1) (d := 13) (p := 193) (g := 17) (h := 96) (K := 8) (ds := ds193) (by decide) g193.down.1 g193.down.2
    (Wk.done (((Wk.start _ _ _ _ _ _ _).next 1
    c193_0.down).next 47
    c193_1.down) (by decide))

def ds197 : List ℕ := [2, 6, 7, 11, 15, 16, 21, 24, 27, 28, 38, 39, 40, 3, 4, 5, 8, 9, 10, 14, 17, 22, 23, 29, 30, 33, 34, 35, 36, 37, 41, 42, 43, 46, 47, 48, 18, 19, 20, 25, 26, 31, 32, 44, 45, 49, 1, 12, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_0 : PLift (slc 1 13 197 3 98 7 ds197 0 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_1 : PLift (slc 1 13 197 3 98 7 ds197 0 24 37 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_2 : PLift (slc 1 13 197 3 98 7 ds197 0 37 97 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_3 : PLift (slc 1 13 197 3 98 7 ds197 0 97 98 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_4 : PLift (slc 1 13 197 3 98 7 ds197 1 0 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_5 : PLift (slc 1 13 197 3 98 7 ds197 1 70 98 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_6 : PLift (chk 1 13 197 3 98 8 ds197 2 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c197_7 : PLift (chk 1 13 197 3 98 8 ds197 5 44 = true) := ⟨by decide +kernel⟩
def g197 : PLift (gok 1 13 197 3 98 = true ∧ dok 98 ds197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p197 : POK 10 1 13 197 :=
  pok (n := 1) (d := 13) (p := 197) (g := 3) (h := 98) (K := 8) (ds := ds197) (by decide) g197.down.1 g197.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [24, 37, 97, 98] ⟨c197_0.down, c197_1.down, c197_2.down, c197_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [70, 98] ⟨c197_4.down, c197_5.down, Nat.le_refl _⟩)).next 3
    c197_6.down).next 44
    c197_7.down) (by decide))

def ds199 : List ℕ := [2, 5, 9, 12, 15, 16, 18, 20, 21, 22, 37, 45, 46, 3, 4, 8, 10, 11, 17, 19, 23, 24, 26, 27, 28, 29, 30, 31, 34, 35, 36, 41, 42, 43, 44, 47, 48, 13, 14, 25, 32, 33, 38, 39, 40, 49, 1, 6, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_0 : PLift (slc 1 13 199 3 99 7 ds199 0 0 13 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_1 : PLift (slc 1 13 199 3 99 7 ds199 0 13 48 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_2 : PLift (slc 1 13 199 3 99 7 ds199 0 48 99 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_3 : PLift (slc 1 13 199 3 99 7 ds199 1 0 87 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_4 : PLift (slc 1 13 199 3 99 7 ds199 1 87 99 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c199_5 : PLift (chk 1 13 199 3 99 8 ds199 2 47 = true) := ⟨by decide +kernel⟩
def g199 : PLift (gok 1 13 199 3 99 = true ∧ dok 99 ds199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p199 : POK 10 1 13 199 :=
  pok (n := 1) (d := 13) (p := 199) (g := 3) (h := 99) (K := 8) (ds := ds199) (by decide) g199.down.1 g199.down.2
    (Wk.done ((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [13, 48, 99] ⟨c199_0.down, c199_1.down, c199_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [87, 99] ⟨c199_3.down, c199_4.down, Nat.le_refl _⟩)).next 47
    c199_5.down) (by decide))

def ds211 : List ℕ := [14, 15, 19, 20, 21, 28, 45, 46, 48, 49, 50, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 22, 24, 29, 30, 32, 33, 34, 37, 38, 40, 44, 47, 51, 52, 4, 16, 23, 25, 26, 27, 31, 36, 39, 2, 35, 41, 42, 43, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_0 : PLift (slc 1 13 211 2 105 7 ds211 0 0 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_1 : PLift (slc 1 13 211 2 105 7 ds211 0 31 41 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_2 : PLift (slc 1 13 211 2 105 7 ds211 0 41 102 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_3 : PLift (slc 1 13 211 2 105 7 ds211 0 102 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_4 : PLift (slc 1 13 211 2 105 7 ds211 1 0 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_5 : PLift (slc 1 13 211 2 105 7 ds211 1 44 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_6 : PLift (chk 1 13 211 2 105 8 ds211 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c211_7 : PLift (chk 1 13 211 2 105 8 ds211 3 49 = true) := ⟨by decide +kernel⟩
def g211 : PLift (gok 1 13 211 2 105 = true ∧ dok 105 ds211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p211 : POK 10 1 13 211 :=
  pok (n := 1) (d := 13) (p := 211) (g := 2) (h := 105) (K := 8) (ds := ds211) (by decide) g211.down.1 g211.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [31, 41, 102, 105] ⟨c211_0.down, c211_1.down, c211_2.down, c211_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [44, 105] ⟨c211_4.down, c211_5.down, Nat.le_refl _⟩)).next 1
    c211_6.down).next 49
    c211_7.down) (by decide))

def ds223 : List ℕ := [2, 8, 10, 13, 14, 20, 29, 32, 9, 16, 17, 21, 22, 25, 26, 27, 28, 31, 33, 34, 35, 36, 38, 39, 40, 41, 44, 45, 46, 47, 50, 51, 52, 55, 1, 3, 4, 11, 15, 18, 23, 30, 37, 42, 43, 49, 53, 54, 6, 19, 24, 48, 5, 7, 12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_0 : PLift (slc 1 13 223 5 111 7 ds223 0 0 12 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_1 : PLift (slc 1 13 223 5 111 7 ds223 0 12 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_2 : PLift (slc 1 13 223 5 111 7 ds223 0 53 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_3 : PLift (slc 1 13 223 5 111 7 ds223 1 0 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_4 : PLift (slc 1 13 223 5 111 7 ds223 1 49 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_5 : PLift (slc 1 13 223 5 111 7 ds223 2 0 88 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_6 : PLift (slc 1 13 223 5 111 7 ds223 2 88 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c223_7 : PLift (chk 1 13 223 5 111 8 ds223 3 52 = true) := ⟨by decide +kernel⟩
def g223 : PLift (gok 1 13 223 5 111 = true ∧ dok 111 ds223 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p223 : POK 10 1 13 223 :=
  pok (n := 1) (d := 13) (p := 223) (g := 5) (h := 111) (K := 8) (ds := ds223) (by decide) g223.down.1 g223.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [12, 53, 111] ⟨c223_0.down, c223_1.down, c223_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [49, 111] ⟨c223_3.down, c223_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [88, 111] ⟨c223_5.down, c223_6.down, Nat.le_refl _⟩)).next 52
    c223_7.down) (by decide))

def ds227 : List ℕ := [5, 6, 18, 20, 27, 30, 33, 35, 44, 1, 3, 4, 8, 12, 14, 16, 17, 19, 23, 24, 28, 29, 31, 32, 34, 36, 37, 39, 42, 43, 45, 46, 49, 52, 54, 56, 2, 7, 9, 11, 15, 21, 22, 26, 38, 41, 48, 51, 55, 13, 25, 47, 53, 10, 40, 50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_0 : PLift (slc 1 13 227 13 113 7 ds227 0 0 25 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_1 : PLift (slc 1 13 227 13 113 7 ds227 0 25 85 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_2 : PLift (slc 1 13 227 13 113 7 ds227 0 85 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_3 : PLift (slc 1 13 227 13 113 7 ds227 1 0 75 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_4 : PLift (slc 1 13 227 13 113 7 ds227 1 75 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_5 : PLift (chk 1 13 227 13 113 8 ds227 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c227_6 : PLift (chk 1 13 227 13 113 8 ds227 3 53 = true) := ⟨by decide +kernel⟩
def g227 : PLift (gok 1 13 227 13 113 = true ∧ dok 113 ds227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p227 : POK 10 1 13 227 :=
  pok (n := 1) (d := 13) (p := 227) (g := 13) (h := 113) (K := 8) (ds := ds227) (by decide) g227.down.1 g227.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [25, 85, 113] ⟨c227_0.down, c227_1.down, c227_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [75, 113] ⟨c227_3.down, c227_4.down, Nat.le_refl _⟩)).next 1
    c227_5.down).next 53
    c227_6.down) (by decide))

def ds229 : List ℕ := [1, 5, 8, 35, 36, 50, 51, 52, 3, 7, 9, 10, 13, 14, 17, 18, 19, 21, 23, 24, 25, 28, 29, 32, 33, 37, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 55, 2, 6, 11, 12, 15, 16, 20, 22, 26, 30, 34, 38, 42, 53, 54, 56, 57, 4, 31, 27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_0 : PLift (slc 1 13 229 10 114 7 ds229 0 0 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_1 : PLift (slc 1 13 229 10 114 7 ds229 0 68 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_2 : PLift (slc 1 13 229 10 114 7 ds229 1 0 102 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_3 : PLift (slc 1 13 229 10 114 7 ds229 1 102 114 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_4 : PLift (chk 1 13 229 10 114 8 ds229 2 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c229_5 : PLift (chk 1 13 229 10 114 8 ds229 6 51 = true) := ⟨by decide +kernel⟩
def g229 : PLift (gok 1 13 229 10 114 = true ∧ dok 114 ds229 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p229 : POK 10 1 13 229 :=
  pok (n := 1) (d := 13) (p := 229) (g := 10) (h := 114) (K := 8) (ds := ds229) (by decide) g229.down.1 g229.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [68, 114] ⟨c229_0.down, c229_1.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [102, 114] ⟨c229_2.down, c229_3.down, Nat.le_refl _⟩)).next 4
    c229_4.down).next 51
    c229_5.down) (by decide))

def ds233 : List ℕ := [4, 7, 10, 18, 26, 29, 48, 49, 52, 57, 2, 12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 27, 28, 30, 31, 33, 34, 35, 36, 37, 40, 41, 42, 43, 47, 51, 56, 58, 1, 3, 5, 6, 9, 11, 17, 19, 32, 38, 39, 44, 46, 50, 54, 16, 55, 45, 53, 8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c233_0 : PLift (slc 1 13 233 5 116 7 ds233 0 0 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c233_1 : PLift (slc 1 13 233 5 116 7 ds233 0 90 116 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c233_2 : PLift (chk 1 13 233 5 116 8 ds233 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c233_3 : PLift (chk 1 13 233 5 116 8 ds233 2 56 = true) := ⟨by decide +kernel⟩
def g233 : PLift (gok 1 13 233 5 116 = true ∧ dok 116 ds233 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p233 : POK 10 1 13 233 :=
  pok (n := 1) (d := 13) (p := 233) (g := 5) (h := 116) (K := 8) (ds := ds233) (by decide) g233.down.1 g233.down.2
    (Wk.done ((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [90, 116] ⟨c233_0.down, c233_1.down, Nat.le_refl _⟩)).next 1
    c233_2.down).next 56
    c233_3.down) (by decide))

def ds239 : List ℕ := [21, 25, 29, 34, 38, 39, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 23, 27, 33, 35, 36, 37, 40, 44, 45, 49, 51, 53, 55, 58, 59, 1, 2, 15, 20, 22, 24, 26, 28, 30, 31, 41, 42, 43, 47, 48, 52, 56, 57, 8, 16, 32, 54, 46, 50, 4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_0 : PLift (slc 1 13 239 13 119 7 ds239 0 0 35 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_1 : PLift (slc 1 13 239 13 119 7 ds239 0 35 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_2 : PLift (slc 1 13 239 13 119 7 ds239 0 86 110 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_3 : PLift (slc 1 13 239 13 119 7 ds239 0 110 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_4 : PLift (slc 1 13 239 13 119 7 ds239 1 0 84 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_5 : PLift (slc 1 13 239 13 119 7 ds239 1 84 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_6 : PLift (chk 1 13 239 13 119 8 ds239 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c239_7 : PLift (chk 1 13 239 13 119 8 ds239 3 56 = true) := ⟨by decide +kernel⟩
def g239 : PLift (gok 1 13 239 13 119 = true ∧ dok 119 ds239 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p239 : POK 10 1 13 239 :=
  pok (n := 1) (d := 13) (p := 239) (g := 13) (h := 119) (K := 8) (ds := ds239) (by decide) g239.down.1 g239.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [35, 86, 110, 119] ⟨c239_0.down, c239_1.down, c239_2.down, c239_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [84, 119] ⟨c239_4.down, c239_5.down, Nat.le_refl _⟩)).next 1
    c239_6.down).next 56
    c239_7.down) (by decide))

def ds241 : List ℕ := [22, 32, 34, 35, 45, 55, 4, 5, 6, 7, 9, 11, 13, 15, 16, 17, 19, 21, 23, 24, 25, 27, 28, 29, 30, 31, 33, 36, 37, 43, 46, 47, 48, 53, 57, 60, 1, 3, 12, 14, 26, 38, 39, 42, 44, 49, 50, 51, 52, 54, 56, 58, 59, 18, 20, 40, 41, 2, 8, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_0 : PLift (slc 1 13 241 31 120 7 ds241 0 0 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_1 : PLift (slc 1 13 241 31 120 7 ds241 0 17 80 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_2 : PLift (slc 1 13 241 31 120 7 ds241 0 80 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_3 : PLift (slc 1 13 241 31 120 7 ds241 1 0 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_4 : PLift (slc 1 13 241 31 120 7 ds241 1 31 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_5 : PLift (chk 1 13 241 31 120 8 ds241 2 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c241_6 : PLift (chk 1 13 241 31 120 8 ds241 4 56 = true) := ⟨by decide +kernel⟩
def g241 : PLift (gok 1 13 241 31 120 = true ∧ dok 120 ds241 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p241 : POK 10 1 13 241 :=
  pok (n := 1) (d := 13) (p := 241) (g := 31) (h := 120) (K := 8) (ds := ds241) (by decide) g241.down.1 g241.down.2
    (Wk.done (((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [17, 80, 120] ⟨c241_0.down, c241_1.down, c241_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [31, 120] ⟨c241_3.down, c241_4.down, Nat.le_refl _⟩)).next 2
    c241_5.down).next 56
    c241_6.down) (by decide))

def ds251 : List ℕ := [1, 9, 26, 35, 41, 2, 3, 5, 7, 8, 11, 12, 13, 19, 24, 25, 30, 31, 32, 36, 38, 42, 46, 48, 50, 52, 56, 62, 15, 16, 17, 21, 23, 27, 28, 29, 33, 34, 37, 40, 43, 44, 45, 47, 51, 53, 54, 55, 57, 58, 59, 60, 61, 14, 18, 20, 22, 39, 49, 4, 6, 10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_0 : PLift (slc 1 13 251 11 125 7 ds251 0 0 21 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_1 : PLift (slc 1 13 251 11 125 7 ds251 0 21 79 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_2 : PLift (slc 1 13 251 11 125 7 ds251 0 79 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_3 : PLift (slc 1 13 251 11 125 7 ds251 1 0 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_4 : PLift (slc 1 13 251 11 125 7 ds251 1 58 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_5 : PLift (chk 1 13 251 11 125 8 ds251 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_6 : PLift (chk 1 13 251 11 125 8 ds251 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c251_7 : PLift (chk 1 13 251 11 125 8 ds251 5 57 = true) := ⟨by decide +kernel⟩
def g251 : PLift (gok 1 13 251 11 125 = true ∧ dok 125 ds251 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p251 : POK 10 1 13 251 :=
  pok (n := 1) (d := 13) (p := 251) (g := 11) (h := 125) (K := 8) (ds := ds251) (by decide) g251.down.1 g251.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [21, 79, 125] ⟨c251_0.down, c251_1.down, c251_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [58, 125] ⟨c251_3.down, c251_4.down, Nat.le_refl _⟩)).next 1
    c251_5.down).next 2
    c251_6.down).next 57
    c251_7.down) (by decide))

def ds257 : List ℕ := [20, 25, 26, 31, 60, 2, 10, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 27, 28, 30, 34, 36, 37, 38, 39, 42, 43, 44, 45, 46, 61, 62, 3, 4, 6, 7, 9, 14, 19, 24, 29, 35, 40, 41, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 63, 5, 8, 32, 33, 56, 64, 1, 47, 48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_0 : PLift (slc 1 13 257 3 128 7 ds257 0 0 62 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_1 : PLift (slc 1 13 257 3 128 7 ds257 0 62 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_2 : PLift (slc 1 13 257 3 128 7 ds257 1 0 118 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_3 : PLift (slc 1 13 257 3 128 7 ds257 1 118 128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_4 : PLift (chk 1 13 257 3 128 8 ds257 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_5 : PLift (chk 1 13 257 3 128 8 ds257 3 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c257_6 : PLift (chk 1 13 257 3 128 8 ds257 9 55 = true) := ⟨by decide +kernel⟩
def g257 : PLift (gok 1 13 257 3 128 = true ∧ dok 128 ds257 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p257 : POK 10 1 13 257 :=
  pok (n := 1) (d := 13) (p := 257) (g := 3) (h := 128) (K := 8) (ds := ds257) (by decide) g257.down.1 g257.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [62, 128] ⟨c257_0.down, c257_1.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [118, 128] ⟨c257_2.down, c257_3.down, Nat.le_refl _⟩)).next 1
    c257_4.down).next 6
    c257_5.down).next 55
    c257_6.down) (by decide))

def ds263 : List ℕ := [10, 13, 36, 2, 3, 4, 6, 7, 14, 15, 19, 22, 26, 27, 28, 30, 41, 43, 45, 48, 49, 51, 53, 57, 59, 61, 62, 65, 1, 5, 9, 11, 16, 18, 20, 24, 25, 31, 32, 33, 34, 35, 38, 39, 40, 42, 47, 50, 54, 58, 63, 8, 12, 17, 21, 37, 44, 55, 60, 64, 29, 46, 52, 56, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_0 : PLift (slc 1 13 263 19 131 7 ds263 0 0 17 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_1 : PLift (slc 1 13 263 19 131 7 ds263 0 17 40 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_2 : PLift (slc 1 13 263 19 131 7 ds263 0 40 72 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_3 : PLift (slc 1 13 263 19 131 7 ds263 0 72 119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_4 : PLift (slc 1 13 263 19 131 7 ds263 0 119 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_5 : PLift (slc 1 13 263 19 131 7 ds263 1 0 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_6 : PLift (slc 1 13 263 19 131 7 ds263 1 39 83 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_7 : PLift (slc 1 13 263 19 131 7 ds263 1 83 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_8 : PLift (slc 1 13 263 19 131 7 ds263 2 0 92 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_9 : PLift (slc 1 13 263 19 131 7 ds263 2 92 131 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_10 : PLift (chk 1 13 263 19 131 8 ds263 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c263_11 : PLift (chk 1 13 263 19 131 8 ds263 5 60 = true) := ⟨by decide +kernel⟩
def g263 : PLift (gok 1 13 263 19 131 = true ∧ dok 131 ds263 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p263 : POK 10 1 13 263 :=
  pok (n := 1) (d := 13) (p := 263) (g := 19) (h := 131) (K := 8) (ds := ds263) (by decide) g263.down.1 g263.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [17, 40, 72, 119, 131] ⟨c263_0.down, c263_1.down, c263_2.down, c263_3.down, c263_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [39, 83, 131] ⟨c263_5.down, c263_6.down, c263_7.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [92, 131] ⟨c263_8.down, c263_9.down, Nat.le_refl _⟩)).next 2
    c263_10.down).next 60
    c263_11.down) (by decide))

def ds269 : List ℕ := [2, 5, 27, 1, 8, 9, 11, 12, 15, 17, 19, 20, 21, 24, 26, 30, 33, 36, 38, 39, 40, 42, 43, 44, 45, 49, 50, 52, 56, 62, 64, 67, 3, 4, 10, 13, 16, 22, 29, 31, 34, 35, 37, 46, 47, 51, 53, 54, 57, 58, 60, 61, 63, 66, 6, 18, 23, 25, 28, 32, 59, 65, 14, 55, 41, 48, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_0 : PLift (slc 1 13 269 7 134 7 ds269 0 0 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_1 : PLift (slc 1 13 269 7 134 7 ds269 0 39 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_2 : PLift (slc 1 13 269 7 134 7 ds269 0 111 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_3 : PLift (slc 1 13 269 7 134 7 ds269 1 0 57 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_4 : PLift (slc 1 13 269 7 134 7 ds269 1 57 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_5 : PLift (chk 1 13 269 7 134 8 ds269 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_6 : PLift (chk 1 13 269 7 134 8 ds269 3 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c269_7 : PLift (chk 1 13 269 7 134 8 ds269 7 60 = true) := ⟨by decide +kernel⟩
def g269 : PLift (gok 1 13 269 7 134 = true ∧ dok 134 ds269 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p269 : POK 10 1 13 269 :=
  pok (n := 1) (d := 13) (p := 269) (g := 7) (h := 134) (K := 8) (ds := ds269) (by decide) g269.down.1 g269.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [39, 111, 134] ⟨c269_0.down, c269_1.down, c269_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [57, 134] ⟨c269_3.down, c269_4.down, Nat.le_refl _⟩)).next 1
    c269_5.down).next 4
    c269_6.down).next 60
    c269_7.down) (by decide))

def ds271 : List ℕ := [3, 14, 20, 25, 4, 6, 13, 15, 18, 21, 22, 23, 27, 30, 31, 32, 35, 36, 37, 39, 40, 41, 42, 46, 47, 48, 49, 51, 52, 56, 60, 65, 2, 5, 8, 11, 12, 16, 28, 29, 33, 38, 44, 50, 53, 54, 55, 57, 58, 59, 61, 63, 64, 66, 1, 7, 10, 19, 24, 45, 62, 67, 34, 43, 9, 26, 17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_0 : PLift (slc 1 13 271 15 135 7 ds271 0 0 43 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_1 : PLift (slc 1 13 271 15 135 7 ds271 0 43 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_2 : PLift (slc 1 13 271 15 135 7 ds271 1 0 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_3 : PLift (slc 1 13 271 15 135 7 ds271 1 60 135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_4 : PLift (chk 1 13 271 15 135 8 ds271 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_5 : PLift (chk 1 13 271 15 135 8 ds271 3 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c271_6 : PLift (chk 1 13 271 15 135 8 ds271 9 58 = true) := ⟨by decide +kernel⟩
def g271 : PLift (gok 1 13 271 15 135 = true ∧ dok 135 ds271 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p271 : POK 10 1 13 271 :=
  pok (n := 1) (d := 13) (p := 271) (g := 15) (h := 135) (K := 8) (ds := ds271) (by decide) g271.down.1 g271.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [43, 135] ⟨c271_0.down, c271_1.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [60, 135] ⟨c271_2.down, c271_3.down, Nat.le_refl _⟩)).next 1
    c271_4.down).next 6
    c271_5.down).next 58
    c271_6.down) (by decide))

def ds277 : List ℕ := [2, 7, 68, 6, 10, 11, 15, 16, 20, 23, 26, 27, 34, 38, 39, 40, 43, 47, 52, 56, 61, 69, 3, 4, 5, 13, 14, 19, 21, 22, 24, 25, 28, 29, 30, 33, 35, 37, 44, 45, 46, 48, 51, 54, 55, 57, 58, 59, 60, 62, 63, 64, 66, 67, 1, 8, 12, 17, 31, 36, 42, 49, 53, 65, 18, 32, 41, 50, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_0 : PLift (slc 1 13 277 5 138 7 ds277 0 0 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_1 : PLift (slc 1 13 277 5 138 7 ds277 0 18 50 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_2 : PLift (slc 1 13 277 5 138 7 ds277 0 50 137 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_3 : PLift (slc 1 13 277 5 138 7 ds277 0 137 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_4 : PLift (slc 1 13 277 5 138 7 ds277 1 0 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_5 : PLift (slc 1 13 277 5 138 7 ds277 1 27 99 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_6 : PLift (slc 1 13 277 5 138 7 ds277 1 99 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_7 : PLift (chk 1 13 277 5 138 8 ds277 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_8 : PLift (chk 1 13 277 5 138 8 ds277 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_9 : PLift (chk 1 13 277 5 138 8 ds277 4 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c277_10 : PLift (chk 1 13 277 5 138 8 ds277 7 62 = true) := ⟨by decide +kernel⟩
def g277 : PLift (gok 1 13 277 5 138 = true ∧ dok 138 ds277 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p277 : POK 10 1 13 277 :=
  pok (n := 1) (d := 13) (p := 277) (g := 5) (h := 138) (K := 8) (ds := ds277) (by decide) g277.down.1 g277.down.2
    (Wk.done (((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [18, 50, 137, 138] ⟨c277_0.down, c277_1.down, c277_2.down, c277_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [27, 99, 138] ⟨c277_4.down, c277_5.down, c277_6.down, Nat.le_refl _⟩)).next 1
    c277_7.down).next 1
    c277_8.down).next 3
    c277_9.down).next 62
    c277_10.down) (by decide))

def ds281 : List ℕ := [3, 21, 28, 61, 4, 14, 15, 19, 27, 30, 36, 37, 38, 39, 41, 45, 46, 50, 52, 53, 56, 62, 63, 68, 1, 6, 8, 9, 10, 11, 13, 16, 18, 20, 23, 25, 29, 32, 34, 35, 40, 42, 43, 44, 47, 49, 51, 54, 55, 59, 60, 64, 67, 69, 2, 5, 12, 22, 26, 33, 57, 58, 65, 66, 70, 17, 48, 7, 31, 24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_0 : PLift (slc 1 13 281 13 140 7 ds281 0 0 65 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_1 : PLift (slc 1 13 281 13 140 7 ds281 0 65 89 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_2 : PLift (slc 1 13 281 13 140 7 ds281 0 89 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_3 : PLift (slc 1 13 281 13 140 7 ds281 1 0 54 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_4 : PLift (slc 1 13 281 13 140 7 ds281 1 54 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_5 : PLift (slc 1 13 281 13 140 7 ds281 2 0 103 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_6 : PLift (slc 1 13 281 13 140 7 ds281 2 103 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_7 : PLift (chk 1 13 281 13 140 8 ds281 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c281_8 : PLift (chk 1 13 281 13 140 8 ds281 5 65 = true) := ⟨by decide +kernel⟩
def g281 : PLift (gok 1 13 281 13 140 = true ∧ dok 140 ds281 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p281 : POK 10 1 13 281 :=
  pok (n := 1) (d := 13) (p := 281) (g := 13) (h := 140) (K := 8) (ds := ds281) (by decide) g281.down.1 g281.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [65, 89, 140] ⟨c281_0.down, c281_1.down, c281_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [54, 140] ⟨c281_3.down, c281_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [103, 140] ⟨c281_5.down, c281_6.down, Nat.le_refl _⟩)).next 2
    c281_7.down).next 65
    c281_8.down) (by decide))

def ds283 : List ℕ := [5, 20, 29, 2, 4, 8, 11, 21, 27, 28, 30, 31, 38, 39, 43, 44, 45, 46, 50, 52, 53, 55, 61, 62, 64, 3, 6, 7, 12, 13, 14, 15, 17, 25, 26, 34, 35, 37, 42, 47, 48, 49, 51, 54, 56, 57, 58, 59, 60, 63, 65, 66, 67, 68, 69, 70, 1, 10, 16, 19, 22, 24, 33, 36, 40, 18, 41, 23, 32, 9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_0 : PLift (slc 1 13 283 5 141 7 ds283 0 0 44 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_1 : PLift (slc 1 13 283 5 141 7 ds283 0 44 139 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_2 : PLift (slc 1 13 283 5 141 7 ds283 0 139 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_3 : PLift (slc 1 13 283 5 141 7 ds283 1 0 124 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_4 : PLift (slc 1 13 283 5 141 7 ds283 1 124 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_5 : PLift (chk 1 13 283 5 141 8 ds283 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_6 : PLift (chk 1 13 283 5 141 8 ds283 3 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c283_7 : PLift (chk 1 13 283 5 141 8 ds283 6 64 = true) := ⟨by decide +kernel⟩
def g283 : PLift (gok 1 13 283 5 141 = true ∧ dok 141 ds283 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p283 : POK 10 1 13 283 :=
  pok (n := 1) (d := 13) (p := 283) (g := 5) (h := 141) (K := 8) (ds := ds283) (by decide) g283.down.1 g283.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [44, 139, 141] ⟨c283_0.down, c283_1.down, c283_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [124, 141] ⟨c283_3.down, c283_4.down, Nat.le_refl _⟩)).next 1
    c283_5.down).next 3
    c283_6.down).next 64
    c283_7.down) (by decide))

def ds293 : List ℕ := [13, 3, 8, 14, 17, 20, 21, 22, 24, 28, 31, 32, 50, 54, 60, 61, 5, 6, 7, 12, 15, 18, 23, 29, 30, 33, 34, 35, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 4, 16, 19, 25, 26, 27, 37, 38, 68, 72, 73, 2, 9, 10, 11, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_0 : PLift (slc 1 13 293 2 146 7 ds293 0 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_1 : PLift (slc 1 13 293 2 146 7 ds293 0 24 112 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_2 : PLift (slc 1 13 293 2 146 7 ds293 0 112 146 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_3 : PLift (slc 1 13 293 2 146 7 ds293 1 0 84 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_4 : PLift (slc 1 13 293 2 146 7 ds293 1 84 146 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_5 : PLift (chk 1 13 293 2 146 8 ds293 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_6 : PLift (chk 1 13 293 2 146 8 ds293 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_7 : PLift (chk 1 13 293 2 146 8 ds293 4 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c293_8 : PLift (chk 1 13 293 2 146 8 ds293 8 65 = true) := ⟨by decide +kernel⟩
def g293 : PLift (gok 1 13 293 2 146 = true ∧ dok 146 ds293 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p293 : POK 10 1 13 293 :=
  pok (n := 1) (d := 13) (p := 293) (g := 2) (h := 146) (K := 8) (ds := ds293) (by decide) g293.down.1 g293.down.2
    (Wk.done (((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [24, 112, 146] ⟨c293_0.down, c293_1.down, c293_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [84, 146] ⟨c293_3.down, c293_4.down, Nat.le_refl _⟩)).next 1
    c293_5.down).next 1
    c293_6.down).next 4
    c293_7.down).next 65
    c293_8.down) (by decide))

def ds307 : List ℕ := [75, 15, 18, 26, 45, 46, 47, 48, 54, 59, 63, 67, 73, 76, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 19, 22, 23, 25, 28, 31, 32, 34, 35, 37, 38, 39, 40, 42, 43, 49, 50, 55, 56, 64, 65, 69, 70, 71, 72, 13, 17, 20, 21, 27, 29, 30, 36, 41, 44, 51, 52, 53, 58, 60, 61, 68, 74, 57, 62, 66, 9, 24, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_0 : PLift (slc 1 13 307 23 153 7 ds307 0 0 36 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_1 : PLift (slc 1 13 307 23 153 7 ds307 0 36 91 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_2 : PLift (slc 1 13 307 23 153 7 ds307 0 91 153 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_3 : PLift (slc 1 13 307 23 153 7 ds307 1 0 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_4 : PLift (slc 1 13 307 23 153 7 ds307 1 68 153 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_5 : PLift (slc 1 13 307 23 153 7 ds307 2 0 90 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_6 : PLift (slc 1 13 307 23 153 7 ds307 2 90 153 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_7 : PLift (chk 1 13 307 23 153 8 ds307 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_8 : PLift (chk 1 13 307 23 153 8 ds307 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c307_9 : PLift (chk 1 13 307 23 153 8 ds307 6 70 = true) := ⟨by decide +kernel⟩
def g307 : PLift (gok 1 13 307 23 153 = true ∧ dok 153 ds307 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p307 : POK 10 1 13 307 :=
  pok (n := 1) (d := 13) (p := 307) (g := 23) (h := 153) (K := 8) (ds := ds307) (by decide) g307.down.1 g307.down.2
    (Wk.done (((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [36, 91, 153] ⟨c307_0.down, c307_1.down, c307_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [68, 153] ⟨c307_3.down, c307_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [90, 153] ⟨c307_5.down, c307_6.down, Nat.le_refl _⟩)).next 1
    c307_7.down).next 2
    c307_8.down).next 70
    c307_9.down) (by decide))

def ds311 : List ℕ := [12, 7, 21, 25, 26, 36, 37, 46, 48, 52, 53, 55, 68, 70, 75, 76, 2, 3, 4, 6, 8, 10, 11, 13, 14, 18, 19, 20, 23, 24, 29, 30, 31, 32, 35, 39, 40, 41, 42, 44, 45, 47, 49, 51, 54, 56, 57, 61, 62, 65, 66, 67, 71, 1, 9, 15, 16, 17, 22, 27, 28, 33, 34, 50, 58, 59, 60, 63, 64, 72, 73, 77, 5, 69, 38, 74, 43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_0 : PLift (slc 1 13 311 29 155 7 ds311 0 0 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_1 : PLift (slc 1 13 311 29 155 7 ds311 0 55 152 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_2 : PLift (slc 1 13 311 29 155 7 ds311 0 152 155 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_3 : PLift (slc 1 13 311 29 155 7 ds311 1 0 134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_4 : PLift (slc 1 13 311 29 155 7 ds311 1 134 155 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_5 : PLift (chk 1 13 311 29 155 8 ds311 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_6 : PLift (chk 1 13 311 29 155 8 ds311 3 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c311_7 : PLift (chk 1 13 311 29 155 8 ds311 5 72 = true) := ⟨by decide +kernel⟩
def g311 : PLift (gok 1 13 311 29 155 = true ∧ dok 155 ds311 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p311 : POK 10 1 13 311 :=
  pok (n := 1) (d := 13) (p := 311) (g := 29) (h := 155) (K := 8) (ds := ds311) (by decide) g311.down.1 g311.down.2
    (Wk.done ((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [55, 152, 155] ⟨c311_0.down, c311_1.down, c311_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [134, 155] ⟨c311_3.down, c311_4.down, Nat.le_refl _⟩)).next 1
    c311_5.down).next 2
    c311_6.down).next 72
    c311_7.down) (by decide))

def ds313 : List ℕ := [4, 16, 31, 42, 54, 56, 59, 68, 78, 1, 2, 3, 5, 6, 7, 8, 10, 17, 18, 20, 21, 22, 24, 25, 27, 29, 32, 33, 36, 38, 41, 44, 45, 46, 48, 50, 53, 55, 60, 61, 62, 64, 65, 66, 69, 74, 75, 9, 11, 13, 14, 15, 19, 26, 30, 34, 35, 37, 39, 43, 47, 49, 51, 52, 57, 63, 67, 71, 72, 73, 76, 77, 23, 12, 40, 28, 70, 58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_0 : PLift (slc 1 13 313 20 156 7 ds313 0 0 27 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_1 : PLift (slc 1 13 313 20 156 7 ds313 0 27 58 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_2 : PLift (slc 1 13 313 20 156 7 ds313 0 58 82 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_3 : PLift (slc 1 13 313 20 156 7 ds313 0 82 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_4 : PLift (slc 1 13 313 20 156 7 ds313 0 125 155 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_5 : PLift (slc 1 13 313 20 156 7 ds313 0 155 156 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_6 : PLift (slc 1 13 313 20 156 7 ds313 1 0 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_7 : PLift (slc 1 13 313 20 156 7 ds313 1 33 82 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_8 : PLift (slc 1 13 313 20 156 7 ds313 1 82 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_9 : PLift (slc 1 13 313 20 156 7 ds313 1 140 156 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_10 : PLift (slc 1 13 313 20 156 7 ds313 2 0 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_11 : PLift (slc 1 13 313 20 156 7 ds313 2 55 132 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_12 : PLift (slc 1 13 313 20 156 7 ds313 2 132 156 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_13 : PLift (slc 1 13 313 20 156 7 ds313 3 0 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_14 : PLift (slc 1 13 313 20 156 7 ds313 3 81 156 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_15 : PLift (chk 1 13 313 20 156 8 ds313 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_16 : PLift (chk 1 13 313 20 156 8 ds313 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c313_17 : PLift (chk 1 13 313 20 156 8 ds313 7 71 = true) := ⟨by decide +kernel⟩
def g313 : PLift (gok 1 13 313 20 156 = true ∧ dok 156 ds313 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p313 : POK 10 1 13 313 :=
  pok (n := 1) (d := 13) (p := 313) (g := 20) (h := 156) (K := 8) (ds := ds313) (by decide) g313.down.1 g313.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [27, 58, 82, 125, 155, 156] ⟨c313_0.down, c313_1.down, c313_2.down, c313_3.down, c313_4.down, c313_5.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [33, 82, 140, 156] ⟨c313_6.down, c313_7.down, c313_8.down, c313_9.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [55, 132, 156] ⟨c313_10.down, c313_11.down, c313_12.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [81, 156] ⟨c313_13.down, c313_14.down, Nat.le_refl _⟩)).next 1
    c313_15.down).next 2
    c313_16.down).next 71
    c313_17.down) (by decide))

def ds317 : List ℕ := [5, 12, 22, 23, 24, 28, 29, 39, 65, 72, 79, 3, 8, 9, 10, 11, 13, 15, 19, 20, 21, 25, 26, 27, 30, 32, 33, 34, 35, 38, 40, 41, 42, 45, 46, 48, 49, 50, 56, 57, 58, 59, 61, 63, 64, 70, 76, 77, 78, 4, 6, 7, 14, 16, 17, 18, 31, 36, 37, 43, 44, 47, 52, 53, 54, 55, 60, 62, 66, 71, 73, 74, 75, 51, 2, 69, 67, 68, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_0 : PLift (slc 1 13 317 2 158 7 ds317 0 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_1 : PLift (slc 1 13 317 2 158 7 ds317 0 30 87 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_2 : PLift (slc 1 13 317 2 158 7 ds317 0 87 141 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_3 : PLift (slc 1 13 317 2 158 7 ds317 0 141 158 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_4 : PLift (slc 1 13 317 2 158 7 ds317 1 0 39 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_5 : PLift (slc 1 13 317 2 158 7 ds317 1 39 110 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_6 : PLift (slc 1 13 317 2 158 7 ds317 1 110 158 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_7 : PLift (slc 1 13 317 2 158 7 ds317 2 0 87 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_8 : PLift (slc 1 13 317 2 158 7 ds317 2 87 158 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_9 : PLift (slc 1 13 317 2 158 7 ds317 3 0 155 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_10 : PLift (slc 1 13 317 2 158 7 ds317 3 155 158 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_11 : PLift (chk 1 13 317 2 158 8 ds317 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_12 : PLift (chk 1 13 317 2 158 8 ds317 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c317_13 : PLift (chk 1 13 317 2 158 8 ds317 7 72 = true) := ⟨by decide +kernel⟩
def g317 : PLift (gok 1 13 317 2 158 = true ∧ dok 158 ds317 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p317 : POK 10 1 13 317 :=
  pok (n := 1) (d := 13) (p := 317) (g := 2) (h := 158) (K := 8) (ds := ds317) (by decide) g317.down.1 g317.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [30, 87, 141, 158] ⟨c317_0.down, c317_1.down, c317_2.down, c317_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [39, 110, 158] ⟨c317_4.down, c317_5.down, c317_6.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [87, 158] ⟨c317_7.down, c317_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [155, 158] ⟨c317_9.down, c317_10.down, Nat.le_refl _⟩)).next 1
    c317_11.down).next 2
    c317_12.down).next 72
    c317_13.down) (by decide))

def ds331 : List ℕ := [16, 28, 34, 48, 59, 60, 62, 63, 76, 2, 5, 6, 7, 8, 9, 17, 19, 21, 22, 24, 25, 31, 32, 33, 35, 36, 37, 38, 39, 46, 47, 49, 50, 51, 52, 53, 56, 61, 65, 66, 71, 73, 75, 79, 80, 82, 1, 11, 12, 13, 15, 18, 20, 27, 29, 41, 42, 43, 45, 54, 55, 57, 58, 64, 67, 68, 69, 70, 72, 78, 3, 4, 10, 23, 26, 40, 81, 74, 77, 14, 30, 44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_0 : PLift (slc 1 13 331 29 165 7 ds331 0 0 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_1 : PLift (slc 1 13 331 29 165 7 ds331 0 33 93 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_2 : PLift (slc 1 13 331 29 165 7 ds331 0 93 151 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_3 : PLift (slc 1 13 331 29 165 7 ds331 0 151 165 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_4 : PLift (slc 1 13 331 29 165 7 ds331 1 0 62 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_5 : PLift (slc 1 13 331 29 165 7 ds331 1 62 120 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_6 : PLift (slc 1 13 331 29 165 7 ds331 1 120 165 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_7 : PLift (slc 1 13 331 29 165 7 ds331 2 0 113 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_8 : PLift (slc 1 13 331 29 165 7 ds331 2 113 165 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_9 : PLift (slc 1 13 331 29 165 7 ds331 3 0 142 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_10 : PLift (slc 1 13 331 29 165 7 ds331 3 142 165 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_11 : PLift (chk 1 13 331 29 165 8 ds331 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_12 : PLift (chk 1 13 331 29 165 8 ds331 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c331_13 : PLift (chk 1 13 331 29 165 8 ds331 7 75 = true) := ⟨by decide +kernel⟩
def g331 : PLift (gok 1 13 331 29 165 = true ∧ dok 165 ds331 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p331 : POK 10 1 13 331 :=
  pok (n := 1) (d := 13) (p := 331) (g := 29) (h := 165) (K := 8) (ds := ds331) (by decide) g331.down.1 g331.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [33, 93, 151, 165] ⟨c331_0.down, c331_1.down, c331_2.down, c331_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [62, 120, 165] ⟨c331_4.down, c331_5.down, c331_6.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [113, 165] ⟨c331_7.down, c331_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [142, 165] ⟨c331_9.down, c331_10.down, Nat.le_refl _⟩)).next 1
    c331_11.down).next 2
    c331_12.down).next 75
    c331_13.down) (by decide))

def ds337 : List ℕ := [7, 11, 20, 33, 36, 49, 52, 61, 62, 83, 1, 2, 3, 6, 8, 12, 14, 15, 17, 19, 22, 24, 25, 26, 28, 30, 35, 38, 39, 40, 41, 44, 48, 54, 56, 57, 60, 65, 66, 70, 71, 72, 73, 75, 77, 79, 80, 81, 82, 4, 5, 9, 10, 13, 18, 21, 23, 29, 31, 34, 37, 45, 46, 50, 51, 53, 55, 63, 64, 68, 69, 76, 78, 84, 27, 43, 47, 59, 67, 32, 42, 58, 74, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_0 : PLift (slc 1 13 337 23 168 7 ds337 0 0 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_1 : PLift (slc 1 13 337 23 168 7 ds337 0 68 159 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_2 : PLift (slc 1 13 337 23 168 7 ds337 0 159 168 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_3 : PLift (slc 1 13 337 23 168 7 ds337 1 0 111 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_4 : PLift (slc 1 13 337 23 168 7 ds337 1 111 168 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_5 : PLift (chk 1 13 337 23 168 8 ds337 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_6 : PLift (chk 1 13 337 23 168 8 ds337 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_7 : PLift (chk 1 13 337 23 168 8 ds337 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_8 : PLift (chk 1 13 337 23 168 8 ds337 6 16 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c337_9 : PLift (chk 1 13 337 23 168 8 ds337 22 62 = true) := ⟨by decide +kernel⟩
def g337 : PLift (gok 1 13 337 23 168 = true ∧ dok 168 ds337 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p337 : POK 10 1 13 337 :=
  pok (n := 1) (d := 13) (p := 337) (g := 23) (h := 168) (K := 8) (ds := ds337) (by decide) g337.down.1 g337.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [68, 159, 168] ⟨c337_0.down, c337_1.down, c337_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [111, 168] ⟨c337_3.down, c337_4.down, Nat.le_refl _⟩)).next 1
    c337_5.down).next 1
    c337_6.down).next 2
    c337_7.down).next 16
    c337_8.down).next 62
    c337_9.down) (by decide))

def ds347 : List ℕ := [6, 24, 29, 37, 38, 42, 47, 62, 78, 2, 7, 11, 12, 14, 15, 19, 25, 30, 34, 35, 41, 44, 51, 52, 53, 54, 55, 56, 57, 60, 61, 65, 70, 75, 80, 81, 83, 86, 3, 8, 13, 16, 17, 20, 21, 22, 23, 26, 27, 28, 31, 32, 33, 36, 39, 40, 43, 45, 46, 49, 50, 59, 64, 69, 71, 72, 73, 74, 76, 77, 79, 82, 84, 85, 1, 4, 9, 18, 48, 66, 67, 10, 58, 63, 68, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_0 : PLift (slc 1 13 347 5 173 7 ds347 0 0 18 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_1 : PLift (slc 1 13 347 5 173 7 ds347 0 18 71 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_2 : PLift (slc 1 13 347 5 173 7 ds347 0 71 152 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_3 : PLift (slc 1 13 347 5 173 7 ds347 0 152 173 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_4 : PLift (slc 1 13 347 5 173 7 ds347 1 0 66 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_5 : PLift (slc 1 13 347 5 173 7 ds347 1 66 173 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_6 : PLift (slc 1 13 347 5 173 7 ds347 2 0 129 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_7 : PLift (slc 1 13 347 5 173 7 ds347 2 129 173 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_8 : PLift (chk 1 13 347 5 173 8 ds347 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_9 : PLift (chk 1 13 347 5 173 8 ds347 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_10 : PLift (chk 1 13 347 5 173 8 ds347 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c347_11 : PLift (chk 1 13 347 5 173 8 ds347 7 79 = true) := ⟨by decide +kernel⟩
def g347 : PLift (gok 1 13 347 5 173 = true ∧ dok 173 ds347 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p347 : POK 10 1 13 347 :=
  pok (n := 1) (d := 13) (p := 347) (g := 5) (h := 173) (K := 8) (ds := ds347) (by decide) g347.down.1 g347.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [18, 71, 152, 173] ⟨c347_0.down, c347_1.down, c347_2.down, c347_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [66, 173] ⟨c347_4.down, c347_5.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [129, 173] ⟨c347_6.down, c347_7.down, Nat.le_refl _⟩)).next 1
    c347_8.down).next 1
    c347_9.down).next 2
    c347_10.down).next 79
    c347_11.down) (by decide))

def ds349 : List ℕ := [22, 35, 39, 45, 52, 62, 63, 68, 3, 7, 15, 19, 20, 25, 29, 34, 36, 37, 38, 40, 43, 47, 48, 50, 51, 56, 57, 59, 60, 61, 64, 69, 70, 71, 73, 79, 80, 81, 83, 85, 1, 2, 4, 5, 6, 8, 9, 11, 13, 14, 16, 17, 21, 24, 26, 27, 28, 31, 32, 33, 41, 44, 49, 54, 55, 58, 66, 67, 72, 74, 75, 77, 78, 82, 84, 87, 10, 12, 18, 42, 65, 86, 30, 46, 53, 76, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_0 : PLift (slc 1 13 349 18 174 7 ds349 0 0 86 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_1 : PLift (slc 1 13 349 18 174 7 ds349 0 86 147 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_2 : PLift (slc 1 13 349 18 174 7 ds349 0 147 174 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_3 : PLift (slc 1 13 349 18 174 7 ds349 1 0 55 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_4 : PLift (slc 1 13 349 18 174 7 ds349 1 55 174 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_5 : PLift (slc 1 13 349 18 174 7 ds349 2 0 167 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_6 : PLift (slc 1 13 349 18 174 7 ds349 2 167 174 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_7 : PLift (chk 1 13 349 18 174 8 ds349 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_8 : PLift (chk 1 13 349 18 174 8 ds349 4 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_9 : PLift (chk 1 13 349 18 174 8 ds349 6 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c349_10 : PLift (chk 1 13 349 18 174 8 ds349 13 74 = true) := ⟨by decide +kernel⟩
def g349 : PLift (gok 1 13 349 18 174 = true ∧ dok 174 ds349 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p349 : POK 10 1 13 349 :=
  pok (n := 1) (d := 13) (p := 349) (g := 18) (h := 174) (K := 8) (ds := ds349) (by decide) g349.down.1 g349.down.2
    (Wk.done ((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [86, 147, 174] ⟨c349_0.down, c349_1.down, c349_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [55, 174] ⟨c349_3.down, c349_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [167, 174] ⟨c349_5.down, c349_6.down, Nat.le_refl _⟩)).next 1
    c349_7.down).next 2
    c349_8.down).next 7
    c349_9.down).next 74
    c349_10.down) (by decide))

def ds353 : List ℕ := [1, 28, 33, 56, 72, 3, 11, 13, 15, 19, 20, 22, 25, 29, 30, 34, 38, 42, 46, 51, 52, 58, 61, 66, 70, 75, 78, 81, 87, 2, 4, 5, 7, 8, 10, 12, 16, 17, 18, 21, 26, 27, 31, 32, 35, 36, 37, 39, 40, 41, 43, 45, 48, 49, 50, 54, 55, 60, 62, 63, 64, 68, 73, 74, 77, 79, 80, 82, 83, 84, 88, 6, 9, 14, 44, 57, 59, 65, 67, 69, 71, 85, 86, 24, 47, 23, 53, 76]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_0 : PLift (slc 1 13 353 12 176 7 ds353 0 0 32 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_1 : PLift (slc 1 13 353 12 176 7 ds353 0 32 53 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_2 : PLift (slc 1 13 353 12 176 7 ds353 0 53 106 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_3 : PLift (slc 1 13 353 12 176 7 ds353 0 106 152 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_4 : PLift (slc 1 13 353 12 176 7 ds353 0 152 176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_5 : PLift (slc 1 13 353 12 176 7 ds353 1 0 34 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_6 : PLift (slc 1 13 353 12 176 7 ds353 1 34 92 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_7 : PLift (slc 1 13 353 12 176 7 ds353 1 92 125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_8 : PLift (slc 1 13 353 12 176 7 ds353 1 125 176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_9 : PLift (slc 1 13 353 12 176 7 ds353 2 0 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_10 : PLift (slc 1 13 353 12 176 7 ds353 2 69 129 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_11 : PLift (slc 1 13 353 12 176 7 ds353 2 129 176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_12 : PLift (slc 1 13 353 12 176 7 ds353 3 0 97 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_13 : PLift (slc 1 13 353 12 176 7 ds353 3 97 176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_14 : PLift (slc 1 13 353 12 176 7 ds353 4 0 153 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_15 : PLift (slc 1 13 353 12 176 7 ds353 4 153 176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_16 : PLift (chk 1 13 353 12 176 8 ds353 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_17 : PLift (chk 1 13 353 12 176 8 ds353 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_18 : PLift (chk 1 13 353 12 176 8 ds353 8 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c353_19 : PLift (chk 1 13 353 12 176 8 ds353 13 75 = true) := ⟨by decide +kernel⟩
def g353 : PLift (gok 1 13 353 12 176 = true ∧ dok 176 ds353 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p353 : POK 10 1 13 353 :=
  pok (n := 1) (d := 13) (p := 353) (g := 12) (h := 176) (K := 8) (ds := ds353) (by decide) g353.down.1 g353.down.2
    (Wk.done ((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [32, 53, 106, 152, 176] ⟨c353_0.down, c353_1.down, c353_2.down, c353_3.down, c353_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [34, 92, 125, 176] ⟨c353_5.down, c353_6.down, c353_7.down, c353_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [69, 129, 176] ⟨c353_9.down, c353_10.down, c353_11.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [97, 176] ⟨c353_12.down, c353_13.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [153, 176] ⟨c353_14.down, c353_15.down, Nat.le_refl _⟩)).next 1
    c353_16.down).next 2
    c353_17.down).next 5
    c353_18.down).next 75
    c353_19.down) (by decide))

def ds359 : List ℕ := [2, 20, 24, 56, 60, 64, 3, 7, 8, 15, 18, 19, 23, 25, 28, 29, 31, 39, 44, 50, 51, 55, 57, 61, 65, 69, 73, 74, 77, 78, 83, 6, 9, 10, 11, 13, 14, 16, 17, 21, 27, 30, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 45, 46, 47, 49, 53, 54, 58, 59, 62, 63, 66, 68, 70, 72, 76, 79, 80, 81, 82, 84, 85, 87, 88, 1, 5, 12, 41, 67, 71, 75, 86, 89, 48, 52, 4, 22, 26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_0 : PLift (slc 1 13 359 14 179 7 ds359 0 0 24 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_1 : PLift (slc 1 13 359 14 179 7 ds359 0 24 80 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_2 : PLift (slc 1 13 359 14 179 7 ds359 0 80 179 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_3 : PLift (slc 1 13 359 14 179 7 ds359 1 0 49 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_4 : PLift (slc 1 13 359 14 179 7 ds359 1 49 144 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_5 : PLift (slc 1 13 359 14 179 7 ds359 1 144 179 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_6 : PLift (slc 1 13 359 14 179 7 ds359 2 0 71 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_7 : PLift (slc 1 13 359 14 179 7 ds359 2 71 179 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_8 : PLift (chk 1 13 359 14 179 8 ds359 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_9 : PLift (chk 1 13 359 14 179 8 ds359 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_10 : PLift (chk 1 13 359 14 179 8 ds359 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_11 : PLift (chk 1 13 359 14 179 8 ds359 7 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c359_12 : PLift (chk 1 13 359 14 179 8 ds359 16 73 = true) := ⟨by decide +kernel⟩
def g359 : PLift (gok 1 13 359 14 179 = true ∧ dok 179 ds359 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p359 : POK 10 1 13 359 :=
  pok (n := 1) (d := 13) (p := 359) (g := 14) (h := 179) (K := 8) (ds := ds359) (by decide) g359.down.1 g359.down.2
    (Wk.done (((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [24, 80, 179] ⟨c359_0.down, c359_1.down, c359_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [49, 144, 179] ⟨c359_3.down, c359_4.down, c359_5.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [71, 179] ⟨c359_6.down, c359_7.down, Nat.le_refl _⟩)).next 1
    c359_8.down).next 1
    c359_9.down).next 2
    c359_10.down).next 9
    c359_11.down).next 73
    c359_12.down) (by decide))

def ds367 : List ℕ := [1, 21, 49, 86, 91, 3, 23, 24, 34, 40, 41, 43, 45, 51, 53, 55, 62, 63, 66, 71, 73, 75, 78, 84, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 26, 28, 30, 32, 33, 35, 36, 37, 38, 39, 50, 52, 54, 56, 59, 60, 61, 64, 65, 67, 68, 70, 74, 76, 77, 81, 82, 83, 85, 87, 88, 90, 11, 13, 25, 27, 29, 31, 46, 47, 48, 57, 69, 72, 79, 80, 89, 58, 2, 44, 20, 42, 22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_0 : PLift (slc 1 13 367 11 183 7 ds367 0 0 30 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_1 : PLift (slc 1 13 367 11 183 7 ds367 0 30 56 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_2 : PLift (slc 1 13 367 11 183 7 ds367 0 56 78 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_3 : PLift (slc 1 13 367 11 183 7 ds367 0 78 104 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_4 : PLift (slc 1 13 367 11 183 7 ds367 0 104 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_5 : PLift (slc 1 13 367 11 183 7 ds367 1 0 33 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_6 : PLift (slc 1 13 367 11 183 7 ds367 1 33 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_7 : PLift (slc 1 13 367 11 183 7 ds367 1 69 97 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_8 : PLift (slc 1 13 367 11 183 7 ds367 1 97 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_9 : PLift (slc 1 13 367 11 183 7 ds367 2 0 60 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_10 : PLift (slc 1 13 367 11 183 7 ds367 2 60 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_11 : PLift (slc 1 13 367 11 183 7 ds367 3 0 93 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_12 : PLift (slc 1 13 367 11 183 7 ds367 3 93 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_13 : PLift (chk 1 13 367 11 183 8 ds367 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_14 : PLift (chk 1 13 367 11 183 8 ds367 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_15 : PLift (chk 1 13 367 11 183 8 ds367 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_16 : PLift (chk 1 13 367 11 183 8 ds367 7 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c367_17 : PLift (chk 1 13 367 11 183 8 ds367 10 81 = true) := ⟨by decide +kernel⟩
def g367 : PLift (gok 1 13 367 11 183 = true ∧ dok 183 ds367 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p367 : POK 10 1 13 367 :=
  pok (n := 1) (d := 13) (p := 367) (g := 11) (h := 183) (K := 8) (ds := ds367) (by decide) g367.down.1 g367.down.2
    (Wk.done ((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [30, 56, 78, 104, 183] ⟨c367_0.down, c367_1.down, c367_2.down, c367_3.down, c367_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [33, 69, 97, 183] ⟨c367_5.down, c367_6.down, c367_7.down, c367_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [60, 183] ⟨c367_9.down, c367_10.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [93, 183] ⟨c367_11.down, c367_12.down, Nat.le_refl _⟩)).next 1
    c367_13.down).next 1
    c367_14.down).next 1
    c367_15.down).next 3
    c367_16.down).next 81
    c367_17.down) (by decide))

def ds373 : List ℕ := [4, 10, 36, 77, 80, 91, 6, 7, 16, 17, 19, 28, 33, 34, 37, 47, 48, 51, 56, 59, 64, 66, 67, 69, 78, 88, 2, 5, 9, 18, 20, 21, 24, 25, 26, 27, 29, 35, 38, 39, 40, 41, 45, 46, 49, 50, 52, 53, 54, 55, 57, 58, 60, 61, 62, 63, 65, 68, 71, 72, 74, 75, 76, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 1, 12, 13, 15, 23, 30, 31, 32, 42, 44, 70, 73, 43, 8, 22, 3, 14, 11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_0 : PLift (slc 1 13 373 5 186 7 ds373 0 0 80 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_1 : PLift (slc 1 13 373 5 186 7 ds373 0 80 140 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_2 : PLift (slc 1 13 373 5 186 7 ds373 0 140 169 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_3 : PLift (slc 1 13 373 5 186 7 ds373 0 169 186 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_4 : PLift (slc 1 13 373 5 186 7 ds373 1 0 61 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_5 : PLift (slc 1 13 373 5 186 7 ds373 1 61 157 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_6 : PLift (slc 1 13 373 5 186 7 ds373 1 157 186 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_7 : PLift (slc 1 13 373 5 186 7 ds373 2 0 117 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_8 : PLift (slc 1 13 373 5 186 7 ds373 2 117 186 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_9 : PLift (chk 1 13 373 5 186 8 ds373 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_10 : PLift (chk 1 13 373 5 186 8 ds373 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_11 : PLift (chk 1 13 373 5 186 8 ds373 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_12 : PLift (chk 1 13 373 5 186 8 ds373 7 5 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c373_13 : PLift (chk 1 13 373 5 186 8 ds373 12 81 = true) := ⟨by decide +kernel⟩
def g373 : PLift (gok 1 13 373 5 186 = true ∧ dok 186 ds373 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p373 : POK 10 1 13 373 :=
  pok (n := 1) (d := 13) (p := 373) (g := 5) (h := 186) (K := 8) (ds := ds373) (by decide) g373.down.1 g373.down.2
    (Wk.done (((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [80, 140, 169, 186] ⟨c373_0.down, c373_1.down, c373_2.down, c373_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [61, 157, 186] ⟨c373_4.down, c373_5.down, c373_6.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [117, 186] ⟨c373_7.down, c373_8.down, Nat.le_refl _⟩)).next 1
    c373_9.down).next 1
    c373_10.down).next 2
    c373_11.down).next 5
    c373_12.down).next 81
    c373_13.down) (by decide))

def ds379 : List ℕ := [14, 54, 58, 59, 79, 2, 13, 15, 27, 30, 42, 68, 69, 75, 78, 82, 7, 8, 9, 11, 12, 16, 17, 18, 19, 20, 22, 23, 25, 26, 31, 33, 34, 35, 36, 37, 38, 39, 47, 48, 51, 53, 55, 56, 57, 60, 61, 62, 63, 65, 66, 70, 71, 72, 73, 74, 76, 77, 83, 84, 85, 86, 87, 88, 92, 94, 4, 5, 6, 10, 21, 24, 28, 29, 32, 43, 44, 45, 46, 49, 50, 52, 64, 67, 89, 90, 91, 93, 3, 80, 81, 1, 41, 40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_0 : PLift (slc 1 13 379 3 189 7 ds379 0 0 22 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_1 : PLift (slc 1 13 379 3 189 7 ds379 0 22 62 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_2 : PLift (slc 1 13 379 3 189 7 ds379 0 62 102 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_3 : PLift (slc 1 13 379 3 189 7 ds379 0 102 143 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_4 : PLift (slc 1 13 379 3 189 7 ds379 0 143 184 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_5 : PLift (slc 1 13 379 3 189 7 ds379 0 184 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_6 : PLift (slc 1 13 379 3 189 7 ds379 1 0 77 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_7 : PLift (slc 1 13 379 3 189 7 ds379 1 77 124 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_8 : PLift (slc 1 13 379 3 189 7 ds379 1 124 169 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_9 : PLift (slc 1 13 379 3 189 7 ds379 1 169 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_10 : PLift (slc 1 13 379 3 189 7 ds379 2 0 96 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_11 : PLift (slc 1 13 379 3 189 7 ds379 2 96 181 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_12 : PLift (slc 1 13 379 3 189 7 ds379 2 181 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_13 : PLift (slc 1 13 379 3 189 7 ds379 3 0 54 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_14 : PLift (slc 1 13 379 3 189 7 ds379 3 54 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_15 : PLift (slc 1 13 379 3 189 7 ds379 4 0 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_16 : PLift (slc 1 13 379 3 189 7 ds379 4 183 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_17 : PLift (chk 1 13 379 3 189 8 ds379 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_18 : PLift (chk 1 13 379 3 189 8 ds379 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_19 : PLift (chk 1 13 379 3 189 8 ds379 7 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_20 : PLift (chk 1 13 379 3 189 8 ds379 9 9 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c379_21 : PLift (chk 1 13 379 3 189 8 ds379 18 76 = true) := ⟨by decide +kernel⟩
def g379 : PLift (gok 1 13 379 3 189 = true ∧ dok 189 ds379 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p379 : POK 10 1 13 379 :=
  pok (n := 1) (d := 13) (p := 379) (g := 3) (h := 189) (K := 8) (ds := ds379) (by decide) g379.down.1 g379.down.2
    (Wk.done (((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [22, 62, 102, 143, 184, 189] ⟨c379_0.down, c379_1.down, c379_2.down, c379_3.down, c379_4.down, c379_5.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [77, 124, 169, 189] ⟨c379_6.down, c379_7.down, c379_8.down, c379_9.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [96, 181, 189] ⟨c379_10.down, c379_11.down, c379_12.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [54, 189] ⟨c379_13.down, c379_14.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [183, 189] ⟨c379_15.down, c379_16.down, Nat.le_refl _⟩)).next 1
    c379_17.down).next 1
    c379_18.down).next 2
    c379_19.down).next 9
    c379_20.down).next 76
    c379_21.down) (by decide))

def ds383 : List ℕ := [1, 6, 7, 25, 42, 4, 15, 34, 50, 62, 70, 75, 80, 89, 94, 2, 3, 8, 9, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 28, 29, 30, 33, 36, 37, 38, 39, 41, 43, 44, 46, 48, 49, 51, 53, 54, 56, 59, 60, 61, 64, 65, 67, 69, 71, 72, 73, 76, 77, 79, 81, 83, 84, 85, 88, 90, 91, 92, 95, 12, 26, 27, 31, 32, 47, 52, 55, 57, 63, 66, 68, 74, 78, 82, 86, 87, 93, 58, 10, 45, 35, 40, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_0 : PLift (slc 1 13 383 11 191 7 ds383 0 0 31 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_1 : PLift (slc 1 13 383 11 191 7 ds383 0 31 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_2 : PLift (slc 1 13 383 11 191 7 ds383 0 68 154 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_3 : PLift (slc 1 13 383 11 191 7 ds383 0 154 191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_4 : PLift (slc 1 13 383 11 191 7 ds383 1 0 74 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_5 : PLift (slc 1 13 383 11 191 7 ds383 1 74 133 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_6 : PLift (slc 1 13 383 11 191 7 ds383 1 133 191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_7 : PLift (slc 1 13 383 11 191 7 ds383 2 0 100 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_8 : PLift (slc 1 13 383 11 191 7 ds383 2 100 191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_9 : PLift (slc 1 13 383 11 191 7 ds383 3 0 132 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_10 : PLift (slc 1 13 383 11 191 7 ds383 3 132 191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_11 : PLift (chk 1 13 383 11 191 8 ds383 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_12 : PLift (chk 1 13 383 11 191 8 ds383 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_13 : PLift (chk 1 13 383 11 191 8 ds383 6 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_14 : PLift (chk 1 13 383 11 191 8 ds383 8 7 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c383_15 : PLift (chk 1 13 383 11 191 8 ds383 15 80 = true) := ⟨by decide +kernel⟩
def g383 : PLift (gok 1 13 383 11 191 = true ∧ dok 191 ds383 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p383 : POK 10 1 13 383 :=
  pok (n := 1) (d := 13) (p := 383) (g := 11) (h := 191) (K := 8) (ds := ds383) (by decide) g383.down.1 g383.down.2
    (Wk.done ((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [31, 68, 154, 191] ⟨c383_0.down, c383_1.down, c383_2.down, c383_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [74, 133, 191] ⟨c383_4.down, c383_5.down, c383_6.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [100, 191] ⟨c383_7.down, c383_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [132, 191] ⟨c383_9.down, c383_10.down, Nat.le_refl _⟩)).next 1
    c383_11.down).next 1
    c383_12.down).next 2
    c383_13.down).next 7
    c383_14.down).next 80
    c383_15.down) (by decide))

def ds389 : List ℕ := [10, 15, 53, 71, 76, 3, 4, 16, 27, 28, 30, 39, 44, 50, 51, 57, 58, 59, 62, 69, 77, 80, 5, 7, 9, 11, 13, 14, 18, 20, 22, 26, 29, 32, 34, 35, 36, 37, 38, 40, 41, 42, 43, 45, 47, 48, 49, 52, 55, 56, 60, 63, 64, 65, 68, 70, 72, 74, 78, 79, 81, 82, 84, 85, 89, 90, 91, 93, 94, 95, 96, 97, 6, 8, 12, 17, 19, 24, 31, 33, 54, 61, 66, 67, 73, 75, 83, 86, 87, 88, 92, 1, 21, 46, 2, 25, 23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_0 : PLift (slc 1 13 389 14 194 7 ds389 0 0 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_1 : PLift (slc 1 13 389 14 194 7 ds389 0 38 103 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_2 : PLift (slc 1 13 389 14 194 7 ds389 0 103 194 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_3 : PLift (slc 1 13 389 14 194 7 ds389 1 0 69 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_4 : PLift (slc 1 13 389 14 194 7 ds389 1 69 189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_5 : PLift (slc 1 13 389 14 194 7 ds389 1 189 194 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_6 : PLift (slc 1 13 389 14 194 7 ds389 2 0 105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_7 : PLift (slc 1 13 389 14 194 7 ds389 2 105 194 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_8 : PLift (chk 1 13 389 14 194 8 ds389 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_9 : PLift (chk 1 13 389 14 194 8 ds389 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_10 : PLift (chk 1 13 389 14 194 8 ds389 5 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_11 : PLift (chk 1 13 389 14 194 8 ds389 7 4 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c389_12 : PLift (chk 1 13 389 14 194 8 ds389 11 86 = true) := ⟨by decide +kernel⟩
def g389 : PLift (gok 1 13 389 14 194 = true ∧ dok 194 ds389 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p389 : POK 10 1 13 389 :=
  pok (n := 1) (d := 13) (p := 389) (g := 14) (h := 194) (K := 8) (ds := ds389) (by decide) g389.down.1 g389.down.2
    (Wk.done (((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [38, 103, 194] ⟨c389_0.down, c389_1.down, c389_2.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [69, 189, 194] ⟨c389_3.down, c389_4.down, c389_5.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [105, 194] ⟨c389_6.down, c389_7.down, Nat.le_refl _⟩)).next 1
    c389_8.down).next 1
    c389_9.down).next 2
    c389_10.down).next 4
    c389_11.down).next 86
    c389_12.down) (by decide))

def ds397 : List ℕ := [58, 74, 95, 14, 25, 32, 42, 46, 47, 50, 59, 62, 63, 64, 76, 77, 79, 80, 2, 3, 4, 5, 7, 8, 9, 11, 13, 19, 20, 24, 26, 27, 33, 34, 35, 36, 37, 40, 41, 43, 49, 51, 52, 53, 54, 56, 57, 65, 66, 67, 68, 70, 72, 73, 75, 81, 82, 83, 84, 85, 86, 87, 88, 91, 94, 96, 97, 99, 6, 10, 12, 18, 21, 23, 28, 29, 30, 31, 38, 39, 48, 55, 69, 71, 78, 93, 98, 1, 15, 17, 22, 44, 60, 89, 90, 92, 16, 61, 45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_0 : PLift (slc 1 13 397 5 198 7 ds397 0 0 20 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_1 : PLift (slc 1 13 397 5 198 7 ds397 0 20 81 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_2 : PLift (slc 1 13 397 5 198 7 ds397 0 81 130 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_3 : PLift (slc 1 13 397 5 198 7 ds397 0 130 188 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_4 : PLift (slc 1 13 397 5 198 7 ds397 0 188 198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_5 : PLift (slc 1 13 397 5 198 7 ds397 1 0 37 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_6 : PLift (slc 1 13 397 5 198 7 ds397 1 37 126 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_7 : PLift (slc 1 13 397 5 198 7 ds397 1 126 198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_8 : PLift (slc 1 13 397 5 198 7 ds397 2 0 104 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_9 : PLift (slc 1 13 397 5 198 7 ds397 2 104 198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_10 : PLift (slc 1 13 397 5 198 7 ds397 3 0 138 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_11 : PLift (slc 1 13 397 5 198 7 ds397 3 138 198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_12 : PLift (slc 1 13 397 5 198 7 ds397 4 0 191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_13 : PLift (slc 1 13 397 5 198 7 ds397 4 191 198 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_14 : PLift (chk 1 13 397 5 198 8 ds397 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_15 : PLift (chk 1 13 397 5 198 8 ds397 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_16 : PLift (chk 1 13 397 5 198 8 ds397 7 2 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_17 : PLift (chk 1 13 397 5 198 8 ds397 9 6 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c397_18 : PLift (chk 1 13 397 5 198 8 ds397 15 84 = true) := ⟨by decide +kernel⟩
def g397 : PLift (gok 1 13 397 5 198 = true ∧ dok 198 ds397 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p397 : POK 10 1 13 397 :=
  pok (n := 1) (d := 13) (p := 397) (g := 5) (h := 198) (K := 8) (ds := ds397) (by decide) g397.down.1 g397.down.2
    (Wk.done (((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [20, 81, 130, 188, 198] ⟨c397_0.down, c397_1.down, c397_2.down, c397_3.down, c397_4.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [37, 126, 198] ⟨c397_5.down, c397_6.down, c397_7.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [104, 198] ⟨c397_8.down, c397_9.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [138, 198] ⟨c397_10.down, c397_11.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [191, 198] ⟨c397_12.down, c397_13.down, Nat.le_refl _⟩)).next 1
    c397_14.down).next 1
    c397_15.down).next 2
    c397_16.down).next 6
    c397_17.down).next 84
    c397_18.down) (by decide))

def ds401 : List ℕ := [6, 7, 32, 53, 2, 11, 19, 24, 30, 33, 50, 54, 58, 73, 74, 77, 78, 79, 90, 91, 95, 5, 8, 9, 10, 12, 14, 15, 16, 20, 28, 29, 31, 34, 35, 36, 37, 38, 39, 42, 44, 45, 46, 55, 56, 57, 59, 61, 62, 63, 64, 65, 67, 68, 70, 71, 76, 80, 81, 82, 83, 84, 87, 93, 94, 96, 98, 99, 100, 3, 13, 17, 18, 21, 27, 40, 41, 43, 60, 66, 69, 72, 75, 85, 86, 89, 92, 97, 4, 22, 23, 47, 48, 49, 88, 51, 52, 1, 25, 26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_0 : PLift (slc 1 13 401 3 200 7 ds401 0 0 38 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_1 : PLift (slc 1 13 401 3 200 7 ds401 0 38 68 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_2 : PLift (slc 1 13 401 3 200 7 ds401 0 68 183 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_3 : PLift (slc 1 13 401 3 200 7 ds401 0 183 200 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_4 : PLift (slc 1 13 401 3 200 7 ds401 1 0 61 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_5 : PLift (slc 1 13 401 3 200 7 ds401 1 61 170 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_6 : PLift (slc 1 13 401 3 200 7 ds401 1 170 200 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_7 : PLift (slc 1 13 401 3 200 7 ds401 2 0 70 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_8 : PLift (slc 1 13 401 3 200 7 ds401 2 70 200 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_9 : PLift (slc 1 13 401 3 200 7 ds401 3 0 155 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_10 : PLift (slc 1 13 401 3 200 7 ds401 3 155 200 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_11 : PLift (chk 1 13 401 3 200 8 ds401 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_12 : PLift (chk 1 13 401 3 200 8 ds401 5 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_13 : PLift (chk 1 13 401 3 200 8 ds401 6 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_14 : PLift (chk 1 13 401 3 200 8 ds401 7 3 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c401_15 : PLift (chk 1 13 401 3 200 8 ds401 10 90 = true) := ⟨by decide +kernel⟩
def g401 : PLift (gok 1 13 401 3 200 = true ∧ dok 200 ds401 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p401 : POK 10 1 13 401 :=
  pok (n := 1) (d := 13) (p := 401) (g := 3) (h := 200) (K := 8) (ds := ds401) (by decide) g401.down.1 g401.down.2
    (Wk.done ((((((((((Wk.start _ _ _ _ _ _ _).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [38, 68, 183, 200] ⟨c401_0.down, c401_1.down, c401_2.down, c401_3.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [61, 170, 200] ⟨c401_4.down, c401_5.down, c401_6.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [70, 200] ⟨c401_7.down, c401_8.down, Nat.le_refl _⟩)).next 1
    (chk_of_slc (K := 7) (by decide) (by decide) (by decide) [155, 200] ⟨c401_9.down, c401_10.down, Nat.le_refl _⟩)).next 1
    c401_11.down).next 1
    c401_12.down).next 1
    c401_13.down).next 3
    c401_14.down).next 90
    c401_15.down) (by decide))

/-- Ten coprime positive speeds with subset gcd sum at most `36 ^ 9`, every `d ≤ 13` and `23` dividing a speed: some time has
separation `1 / 13`. -/
theorem ten (w : Fin 10 → ℕ) (hw : ∀ i, 0 < w i) (hg : Finset.univ.gcd w = 1) (hd : ∀ d, 2 ≤ d → d ≤ 13 → ∃ i, d ∣ w i)
    (h23 : ∃ i, 23 ∣ w i)
    (hs : (∑ T ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, T.gcd w) ≤ 36 ^ 9) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ ((1 : ℕ) : ℝ) / ((13 : ℕ) : ℝ) := by
  refine bounded (S := 36 ^ 9) (by decide) (by decide) (by decide) [8, 9, 5, 7, 11, 13, 23]
    [103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401] ?_ (by decide +kernel) (by decide +kernel) w hw hg ?_ hs
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p103
    · exact p107
    · exact p113
    · exact p127
    · exact p131
    · exact p137
    · exact p139
    · exact p149
    · exact p151
    · exact p157
    · exact p163
    · exact p167
    · exact p173
    · exact p179
    · exact p181
    · exact p191
    · exact p193
    · exact p197
    · exact p199
    · exact p211
    · exact p223
    · exact p227
    · exact p229
    · exact p233
    · exact p239
    · exact p241
    · exact p251
    · exact p257
    · exact p263
    · exact p269
    · exact p271
    · exact p277
    · exact p281
    · exact p283
    · exact p293
    · exact p307
    · exact p311
    · exact p313
    · exact p317
    · exact p331
    · exact p337
    · exact p347
    · exact p349
    · exact p353
    · exact p359
    · exact p367
    · exact p373
    · exact p379
    · exact p383
    · exact p389
    · exact p397
    · exact p401
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hd _ (by decide) (by decide)
    · exact hd _ (by decide) (by decide)
    · exact hd _ (by decide) (by decide)
    · exact hd _ (by decide) (by decide)
    · exact hd _ (by decide) (by decide)
    · exact hd _ (by decide) (by decide)
    · exact h23

end LW

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1.H2 := by
  intro k hk z p C E S hpos _ hgcd _ hdiv _ _ _ _ hprime _ _ _ _ _ _ _ hsum
  have h23 : ∃ r, 23 ∣ z r := by
    refine hprime 23 (by norm_num) ?_ ?_
    · rcases hk with rfl | rfl <;> decide
    · rcases hk with rfl | rfl <;> decide
  have hs : (∑ T ∈ (Finset.univ : Finset (Fin 10)).powerset.erase ∅, T.gcd z) ≤ 36 ^ 9 := by
    refine hsum.trans ?_
    rcases hk with rfl | rfl <;> decide
  obtain ⟨t, h0, h1⟩ := LW.ten z hpos hgcd (fun d h2 h13 => hdiv d h2 (by rcases hk with rfl | rfl <;> omega)) h23 hs
  refine ⟨t, h0, fun r => le_trans ?_ (h1 r)⟩
  rcases hk with rfl | rfl <;> norm_num [p]
