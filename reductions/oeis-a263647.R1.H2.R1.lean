-- Credit: @MBimrose
import OMAReductions.R_oeis_a263647_R1

/-!
# Clean-room reduction of `OMA.R_oeis_a263647_R1.H2` to two sub-window hypotheses

The imported module `OMAReductions.R_oeis_a263647_R1` is used only for the
target proposition `OMA.R_oeis_a263647_R1.H2`.

Let `s = Nat.sqrt power`.  The target forbids a common prime divisor
`divisor` of `2^power - 1` and `3^power - 1` in the window
`power^2 < divisor ≤ 6^s`.  We split this window at `3^s`:

* `H1`: the short window `power^2 < divisor ≤ 3^s`;
* `H2`: the region `power^2 < divisor`, `3^s < divisor`, together with our
  sharpened bound `2^s * divisor ≤ 7^s`.

Both are strictly smaller sub-windows of the target window, because
`3^s ≤ 6^s` and `2^s * divisor ≤ 7^s` implies `divisor ≤ (7/2)^s ≤ 6^s`
for `s ≥ 0`.  The reduction uses our own proof of the sharpened bound
`divisor * 2^s ≤ 7^s` for `s ≥ 34` (adapted from the sharp-bound lemma
already recorded for this problem).  It proceeds by counting the
rational-slope region `{(i,j) ∈ ℕ^2 : 5 i + 8 j ≤ 9 s + 1}` of exponent
pairs whose smooth values are all `< divisor`, and injecting it into the
`power`-th roots of unity modulo `divisor`.
-/

namespace OMA.R_oeis_a263647_R1_H2_R1

/-! ## Sharpened elementary bound on a common prime divisor -/

/-- Distinct exponent pairs give distinct values of `2^i * 3^j`.
We cancel prime powers directly: a positive excess exponent of `2` on one
side would force `2 ∣ 3^m`, which is impossible. -/
theorem exp_pair_injective :
    Function.Injective (fun pair : ℕ × ℕ => 2 ^ pair.1 * 3 ^ pair.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have h2not3 : ¬ 2 ∣ 3 ^ b := by
    intro hd
    have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at h23
  have hac : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc : c = a + (c - a) := by omega
      rw [hc, pow_add] at h
      have h' : 2 ^ a * 3 ^ b = 2 ^ a * (2 ^ (c - a) * 3 ^ d) := by
        rw [← Nat.mul_assoc]
        exact h
      have hcancel : 3 ^ b = 2 ^ (c - a) * 3 ^ d :=
        mul_left_cancel₀ (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) h'
      have hdvd : 2 ∣ 3 ^ b := by
        rw [hcancel]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1 ≤ c - a by omega)) _
      exact h2not3 hdvd
    · have ha : a = c + (a - c) := by omega
      rw [ha, pow_add] at h
      rw [Nat.mul_assoc] at h
      have hcancel : 2 ^ (a - c) * 3 ^ b = 3 ^ d :=
        mul_left_cancel₀ (pow_ne_zero c (by decide : (2 : ℕ) ≠ 0)) h
      have hdvd : 2 ∣ 3 ^ d := by
        rw [← hcancel]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 1 ≤ a - c by omega)) _
      have h23 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
      norm_num at h23
  rw [hac] at h
  have h3 : 3 ^ b = 3 ^ d :=
    mul_left_cancel₀ (pow_ne_zero c (by decide : (2 : ℕ) ≠ 0)) h
  exact Prod.ext hac ((Nat.pow_right_injective (by decide : 2 ≤ 3)) h3)

/-- If `divisor` divides `base ^ power - 1`, then `base` is a `power`-th
root of unity in `ZMod divisor`. -/
theorem pow_eq_one_of_dvd_sub_one {base power divisor : ℕ} (pos : 0 < base)
    (div : divisor ∣ base ^ power - 1) : (base : ZMod divisor) ^ power = 1 := by
  obtain ⟨k, hk⟩ := div
  have hpow : base ^ power = divisor * k + 1 := by
    have hpos : 0 < base ^ power := pow_pos pos power
    omega
  rw [← Nat.cast_pow, hpow]
  simp

/-- Arithmetic progression identity with truncated subtraction, under the
natural non-negativity condition. -/
lemma sum_slope_aux (t K : ℕ) (hK : 8 * K ≤ t) :
    ∑ k ∈ Finset.range (K + 1), (t - 8 * k + 1) =
      (K + 1) * (t + 1 - 4 * K) := by
  induction K with
  | zero => simp
  | succ K ih =>
      have hK' : 8 * K ≤ t := by omega
      rw [Finset.sum_range_succ, ih hK']
      have h1 : 4 * K ≤ t + 1 := by omega
      have h2 : 4 * (K + 1) ≤ t + 1 := by omega
      have h3 : 8 * (K + 1) ≤ t := hK
      zify [h1, h2, h3, show 8 * K ≤ t by omega]
      ring

/-- Pointwise lower bound for each block size. -/
lemma term_ge (t : ℕ) :
    (t + 8) * (t + 2) ≤ 16 * ((t / 8 + 1) * (t + 1 - 4 * (t / 8))) + 7 := by
  set k := t / 8 with hk
  have ht : t = 8 * k + t % 8 := by rw [hk]; omega
  have hmod : t % 8 < 8 := Nat.mod_lt t (by decide)
  have hsub : t + 1 - 4 * k = 4 * k + t % 8 + 1 := by omega
  rw [hsub]
  conv_lhs => rw [ht]
  have hcases : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨
      t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨ t % 8 = 7 := by omega
  rcases hcases with h|h|h|h|h|h|h|h <;> rw [h] <;> ring_nf <;> omega

/-- Five-residue-class quadratic estimate for `s ≥ 34`. -/
lemma sum_cap_ineq (s : ℕ) (hs : 34 ≤ s) :
    16 * (s + 1)^2 + 35 ≤
      ∑ r ∈ Finset.range 5,
        (((9*s + 1 - 8*r)/5 + 8) * ((9*s + 1 - 8*r)/5 + 2)) := by
  set q := s / 5 - 1 with hqdef
  set a := s % 5 + 5 with hadef
  have hs_eq : s = 5*q + a := by
    have hdiv := Nat.div_add_mod s 5
    have hmodlt := Nat.mod_lt s (by decide : 0 < 5)
    omega
  have ha5 : 5 ≤ a := by omega
  have ha9 : a ≤ 9 := by omega
  have htr : ∀ r < 5, (9*s + 1 - 8*r)/5 = 9*q + (9*a + 1 - 8*r)/5 := by
    intro r hr
    have hnum : 9*s + 1 - 8*r = 5*(9*q) + (9*a + 1 - 8*r) := by omega
    rw [hnum, Nat.mul_add_div (by decide : 0 < 5)]
  have hsum : (∑ r ∈ Finset.range 5,
        (((9*s + 1 - 8*r)/5 + 8) * ((9*s + 1 - 8*r)/5 + 2))) =
      ∑ r ∈ Finset.range 5,
        (((9*q + (9*a + 1 - 8*r)/5 + 8) * (9*q + (9*a + 1 - 8*r)/5 + 2))) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [htr r (Finset.mem_range.mp hr)]
  rw [hsum, hs_eq]
  interval_cases a <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;>
    norm_num <;> nlinarith [hs, hs_eq]

/-- The weighted cap `(9 s + 1 - 8 r) / 5` for residue class `r`. -/
private def cap (s r : ℕ) : ℕ := (9 * s + 1 - 8 * r) / 5

/-- One residue class `j = 5 k + r` of the rational-slope region. -/
private def block (s r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (cap s r / 8 + 1)).biUnion fun k =>
    (Finset.range (cap s r - 8 * k + 1)).image fun i => (i, 5 * k + r)

/-- The rational-slope region `{(i,j) : 5i + 8j ≤ 9s + 1}`. -/
private def region (s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range 5).biUnion (block s)

/-- Membership characterization of the rational-slope region. -/
theorem mem_region {s : ℕ} (hs : 34 ≤ s) {pair : ℕ × ℕ} :
    pair ∈ region s ↔ 5 * pair.1 + 8 * pair.2 ≤ 9 * s + 1 := by
  constructor
  · intro h
    unfold region at h
    rw [Finset.mem_biUnion] at h
    obtain ⟨r, hr, hpair⟩ := h
    unfold block at hpair
    rw [Finset.mem_biUnion] at hpair
    obtain ⟨k, hk, hpair⟩ := hpair
    rw [Finset.mem_image] at hpair
    obtain ⟨i, hi, rfl⟩ := hpair
    simp only [Finset.mem_range] at hr hk hi
    unfold cap at hk hi
    have h8r : 8 * r ≤ 9 * s + 1 := by omega
    have hdiv : 5 * ((9 * s + 1 - 8 * r) / 5) ≤ 9 * s + 1 - 8 * r := by
      have hdm := Nat.div_add_mod (9 * s + 1 - 8 * r) 5
      omega
    have h8k : 8 * k ≤ (9 * s + 1 - 8 * r) / 5 := by omega
    have hik : i + 8 * k ≤ (9 * s + 1 - 8 * r) / 5 := by omega
    have h5 : 5 * (i + 8 * k) ≤ 9 * s + 1 - 8 * r :=
      le_trans (Nat.mul_le_mul_left 5 hik) hdiv
    omega
  · intro h
    unfold region
    rw [Finset.mem_biUnion]
    set r := pair.2 % 5 with hrdef
    set k := pair.2 / 5 with hkdef
    have hr : r < 5 := Nat.mod_lt pair.2 (by decide : 0 < 5)
    have hj : 5 * k + r = pair.2 := by
      have hdm := Nat.div_add_mod pair.2 5
      omega
    refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
    unfold block
    rw [Finset.mem_biUnion]
    have hcap_le : (pair.1 + 8 * k) * 5 ≤ 9 * s + 1 - 8 * r := by
      have h8r : 8 * r ≤ 9 * s + 1 := by omega
      omega
    have hik : pair.1 + 8 * k ≤ cap s r := by
      unfold cap
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr hcap_le
    have hk8 : k * 8 ≤ cap s r := by omega
    have hkle : k ≤ cap s r / 8 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr hk8
    have hkr : k < cap s r / 8 + 1 := by omega
    have hir : pair.1 < cap s r - 8 * k + 1 := by omega
    refine ⟨k, Finset.mem_range.mpr hkr, ?_⟩
    rw [Finset.mem_image]
    refine ⟨pair.1, Finset.mem_range.mpr hir, ?_⟩
    exact Prod.ext rfl hj

/-- Exact cardinality of one residue block `j = 5 k + r`. -/
theorem card_block (s r : ℕ) :
    (block s r).card = (cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8)) := by
  classical
  unfold block
  rw [Finset.card_biUnion]
  · have hterm : ∀ k ∈ Finset.range (cap s r / 8 + 1),
        ((Finset.range (cap s r - 8 * k + 1)).image fun i => (i, 5 * k + r)).card =
          cap s r - 8 * k + 1 := by
      intro k _
      rw [Finset.card_image_of_injective]
      · simp
      · intro x x' h
        exact congrArg Prod.fst h
    rw [Finset.sum_congr rfl hterm]
    apply sum_slope_aux
    have hdm := Nat.div_add_mod (cap s r) 8
    omega
  · intro k _ k' _ hne
    change Disjoint
      ((Finset.range (cap s r - 8 * k + 1)).image fun i => (i, 5 * k + r))
      ((Finset.range (cap s r - 8 * k' + 1)).image fun i => (i, 5 * k' + r))
    rw [Finset.disjoint_left]
    intro pair hp hp'
    rw [Finset.mem_image] at hp hp'
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨i', _, hpair⟩ := hp'
    have hsecond : 5 * k' + r = 5 * k + r := congrArg Prod.snd hpair
    have hkk : k = k' := by omega
    exact hne hkk

/-- Exact cardinality of the rational-slope region. -/
theorem card_region (s : ℕ) :
    (region s).card =
      ∑ r ∈ Finset.range 5,
        ((cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8))) := by
  classical
  unfold region
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r hr
    exact card_block s r
  · intro r hr r' hr' hne
    change Disjoint (block s r) (block s r')
    rw [Finset.disjoint_left]
    intro pair hp hp'
    unfold block at hp hp'
    rw [Finset.mem_biUnion] at hp hp'
    obtain ⟨k, _, hp⟩ := hp
    obtain ⟨k', _, hp'⟩ := hp'
    rw [Finset.mem_image] at hp hp'
    obtain ⟨i, _, rfl⟩ := hp
    obtain ⟨i', _, hpair⟩ := hp'
    have hsecond : 5 * k' + r' = 5 * k + r := congrArg Prod.snd hpair
    have hrlt : r < 5 := Finset.mem_range.mp hr
    have hr'lt : r' < 5 := Finset.mem_range.mp hr'
    have hrr : r = r' := by omega
    exact hne hrr

/-- The rational-slope region has at least `(s + 1)^2` points for `s ≥ 34`. -/
theorem card_region_ge (s : ℕ) (hs : 34 ≤ s) :
    (s + 1)^2 ≤ (region s).card := by
  rw [card_region s]
  have hterm : ∀ r ∈ Finset.range 5,
      (cap s r + 8) * (cap s r + 2) ≤
        16 * ((cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8))) + 7 := by
    intro r _
    exact term_ge (cap s r)
  have hsumle := Finset.sum_le_sum hterm
  have hsum7 : (∑ r ∈ Finset.range 5,
      (16 * ((cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8))) + 7)) =
      16 * (∑ r ∈ Finset.range 5,
        ((cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8)))) + 35 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  rw [hsum7] at hsumle
  have hlow : 16 * (s + 1)^2 + 35 ≤
      ∑ r ∈ Finset.range 5, (cap s r + 8) * (cap s r + 2) := by
    simpa [cap] using sum_cap_ineq s hs
  have hcomb : 16 * (s + 1)^2 + 35 ≤
      16 * (∑ r ∈ Finset.range 5,
        ((cap s r / 8 + 1) * (cap s r + 1 - 4 * (cap s r / 8)))) + 35 :=
    le_trans hlow hsumle
  omega

/-- Key exponential comparison: for `s ≥ 34`,
`2 ^ (14 s + 1) < 7 ^ (5 s)`. -/
theorem two_pow_lt_seven_pow (s : ℕ) (hs : 34 ≤ s) :
    2 ^ (14 * s + 1) < 7 ^ (5 * s) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = 34 + t := ⟨s - 34, by omega⟩
  have hexp1 : 14 * (34 + t) + 1 = (14 * 34 + 1) + 14 * t := by ring
  have hexp2 : 5 * (34 + t) = 5 * 34 + 5 * t := by ring
  have hA : 2 ^ (14 * 34 + 1) < 7 ^ (5 * 34) := by
    have h32 : 2 * (2 ^ 14) ^ 32 < (7 ^ 5) ^ 32 := by decide
    have h14sq : (2 ^ 14) ^ 2 < (7 ^ 5) ^ 2 := by decide
    calc
      2 ^ (14 * 34 + 1) = 2 * (2 ^ 14) ^ 34 := by
        rw [pow_add, pow_one, ← pow_mul]
        rw [mul_comm]
      _ = (2 * (2 ^ 14) ^ 32) * (2 ^ 14) ^ 2 := by
        rw [show 34 = 32 + 2 by norm_num, pow_add]
        ring
      _ < (7 ^ 5) ^ 32 * (2 ^ 14) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right h32 (pow_pos (by norm_num) 2)
      _ < (7 ^ 5) ^ 32 * (7 ^ 5) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left h14sq (pow_pos (by norm_num) 32)
      _ = 7 ^ (5 * 34) := by
        rw [← pow_add, pow_mul]
  have hB : 2 ^ (14 * t) ≤ 7 ^ (5 * t) := by
    calc
      2 ^ (14 * t) = (2 ^ 14) ^ t := by rw [pow_mul]
      _ ≤ (7 ^ 5) ^ t := Nat.pow_le_pow_left (by norm_num : 2 ^ 14 ≤ 7 ^ 5) t
      _ = 7 ^ (5 * t) := by rw [pow_mul]
  have h1 : 2 ^ (14 * 34 + 1) * 2 ^ (14 * t) <
      7 ^ (5 * 34) * 2 ^ (14 * t) :=
    Nat.mul_lt_mul_of_pos_right hA (pow_pos (by decide) _)
  have h2 : 7 ^ (5 * 34) * 2 ^ (14 * t) ≤ 7 ^ (5 * 34) * 7 ^ (5 * t) :=
    Nat.mul_le_mul_left _ hB
  calc
    2 ^ (14 * (34 + t) + 1) = 2 ^ ((14 * 34 + 1) + 14 * t) := by rw [hexp1]
    _ = 2 ^ (14 * 34 + 1) * 2 ^ (14 * t) := by rw [pow_add]
    _ < 7 ^ (5 * 34) * 2 ^ (14 * t) := h1
    _ ≤ 7 ^ (5 * 34) * 7 ^ (5 * t) := h2
    _ = 7 ^ (5 * 34 + 5 * t) := by rw [pow_add]
    _ = 7 ^ (5 * (34 + t)) := by rw [hexp2]

/-- Root-counting step: if every smooth value `2^i 3^j` in the region is
smaller than `divisor`, then the region injects into the `power`-th roots of
unity modulo `divisor`, so its cardinality is at most `power`. -/
theorem region_card_le_power {power divisor : ℕ} (positive : 0 < power)
    (prime : divisor.Prime) (two : divisor ∣ 2 ^ power - 1)
    (three : divisor ∣ 3 ^ power - 1) (s : ℕ)
    (hsmall : ∀ pair ∈ region s, 2 ^ pair.1 * 3 ^ pair.2 < divisor) :
    (region s).card ≤ power := by
  classical
  let _ : Fact divisor.Prime := ⟨prime⟩
  let smoothValue : ℕ × ℕ → ℕ := fun pair => 2 ^ pair.1 * 3 ^ pair.2
  let modValue : ℕ × ℕ → ZMod divisor := fun pair => (smoothValue pair : ZMod divisor)
  have modValue_inj : Set.InjOn modValue (region s) := by
    intro u hu v hv hEq
    have hmod : smoothValue u % divisor = smoothValue v % divisor :=
      (ZMod.natCast_eq_natCast_iff (smoothValue u) (smoothValue v) divisor).mp hEq
    rw [Nat.mod_eq_of_lt (hsmall u hu), Nat.mod_eq_of_lt (hsmall v hv)] at hmod
    exact exp_pair_injective (by simpa [smoothValue] using hmod)
  have rootTwo : (2 : ZMod divisor) ^ power = 1 :=
    pow_eq_one_of_dvd_sub_one (by decide : 0 < 2) two
  have rootThree : (3 : ZMod divisor) ^ power = 1 :=
    pow_eq_one_of_dvd_sub_one (by decide : 0 < 3) three
  have modValue_root (pair : ℕ × ℕ) : modValue pair ^ power = 1 := by
    have h2 : ((2 : ZMod divisor) ^ pair.1) ^ power = 1 := by
      rw [← pow_mul, Nat.mul_comm pair.1 power, pow_mul, rootTwo, one_pow]
    have h3 : ((3 : ZMod divisor) ^ pair.2) ^ power = 1 := by
      rw [← pow_mul, Nat.mul_comm pair.2 power, pow_mul, rootThree, one_pow]
    simp only [modValue, smoothValue, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow, h2, h3, one_mul]
  have imageSubset :
      (region s).image modValue ⊆ Polynomial.nthRootsFinset power (1 : ZMod divisor) := by
    intro value hvalue
    rw [Finset.mem_image] at hvalue
    obtain ⟨pair, _, rfl⟩ := hvalue
    exact (Polynomial.mem_nthRootsFinset positive _).mpr (modValue_root pair)
  have hcard := Finset.card_le_card imageSubset
  rw [Finset.card_image_of_injOn modValue_inj] at hcard
  have rootBound : (Polynomial.nthRootsFinset power (1 : ZMod divisor)).card ≤ power := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  exact le_trans hcard rootBound

/-- Sharpened elementary bound: for `s = Nat.sqrt power ≥ 34`, a common prime
divisor `divisor` of `2 ^ power - 1` and `3 ^ power - 1` satisfies
`2 ^ s * divisor ≤ 7 ^ s`. -/
theorem common_prime_bound_seven_halves {power divisor : ℕ} (positive : 0 < power)
    (prime : divisor.Prime) (two : divisor ∣ 2 ^ power - 1)
    (three : divisor ∣ 3 ^ power - 1) (hs : 34 ≤ Nat.sqrt power) :
    2 ^ Nat.sqrt power * divisor ≤ 7 ^ Nat.sqrt power := by
  set s := Nat.sqrt power
  by_contra notSmall
  have big0 : 7 ^ s < 2 ^ s * divisor := Nat.lt_of_not_ge notSmall
  have big : 7 ^ s < divisor * 2 ^ s := by simpa [Nat.mul_comm] using big0
  have hsmall : ∀ pair ∈ region s, 2 ^ pair.1 * 3 ^ pair.2 < divisor := by
    intro pair mem
    have hweight : 5 * pair.1 + 8 * pair.2 ≤ 9 * s + 1 :=
      (mem_region hs).mp mem
    have hpow5 : (2 ^ pair.1 * 3 ^ pair.2) ^ 5 ≤ 2 ^ (9 * s + 1) := by
      have h3pow : 3 ^ (5 * pair.2) ≤ 2 ^ (8 * pair.2) := by
        calc
          3 ^ (5 * pair.2) = (3 ^ 5) ^ pair.2 := by rw [pow_mul]
          _ ≤ (2 ^ 8) ^ pair.2 := Nat.pow_le_pow_left (by norm_num : 3 ^ 5 ≤ 2 ^ 8) _
          _ = 2 ^ (8 * pair.2) := by rw [pow_mul]
      have hpowEq : (2 ^ pair.1 * 3 ^ pair.2) ^ 5 =
          2 ^ (5 * pair.1) * 3 ^ (5 * pair.2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        simp [Nat.mul_comm]
      calc
        (2 ^ pair.1 * 3 ^ pair.2) ^ 5 =
            2 ^ (5 * pair.1) * 3 ^ (5 * pair.2) := hpowEq
        _ ≤ 2 ^ (5 * pair.1) * 2 ^ (8 * pair.2) :=
          Nat.mul_le_mul_left _ h3pow
        _ = 2 ^ (5 * pair.1 + 8 * pair.2) := by rw [← pow_add]
        _ ≤ 2 ^ (9 * s + 1) := Nat.pow_le_pow_right (by decide) hweight
    have hmul5 : (2 ^ pair.1 * 3 ^ pair.2 * 2 ^ s) ^ 5 < 7 ^ (5 * s) := by
      have heq : (2 ^ pair.1 * 3 ^ pair.2 * 2 ^ s) ^ 5 =
          (2 ^ pair.1 * 3 ^ pair.2) ^ 5 * 2 ^ (5 * s) := by
        rw [mul_pow, ← pow_mul]
        simp [Nat.mul_comm]
      calc
        (2 ^ pair.1 * 3 ^ pair.2 * 2 ^ s) ^ 5 =
            (2 ^ pair.1 * 3 ^ pair.2) ^ 5 * 2 ^ (5 * s) := heq
        _ ≤ 2 ^ (9 * s + 1) * 2 ^ (5 * s) :=
          Nat.mul_le_mul_right _ hpow5
        _ = 2 ^ (14 * s + 1) := by
          rw [← pow_add]
          congr 1
          omega
        _ < 7 ^ (5 * s) := two_pow_lt_seven_pow s hs
    have hlt7 : 2 ^ pair.1 * 3 ^ pair.2 * 2 ^ s < 7 ^ s := by
      have h7eq : 7 ^ (5 * s) = (7 ^ s) ^ 5 := by
        rw [← pow_mul]
        congr 1
        omega
      rw [h7eq] at hmul5
      exact (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp hmul5
    have hsm : 2 ^ pair.1 * 3 ^ pair.2 * 2 ^ s < divisor * 2 ^ s :=
      lt_trans hlt7 big
    exact Nat.lt_of_mul_lt_mul_right hsm
  have upper : (region s).card ≤ power :=
    region_card_le_power positive prime two three s hsmall
  have middle : (s + 1) ^ 2 ≤ (region s).card := card_region_ge s hs
  have lower : power < (s + 1) ^ 2 := by
    simpa [s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' power
  omega

/-! ## The two strictly weaker sub-window hypotheses -/

/-- Short sub-window: no common prime divisor below `3 ^ sqrt power`
(above `power ^ 2`), eventually in `power`. -/
def H1 : Prop := ∃ threshold : ℕ, ∀ power : ℕ, power.Prime → threshold < power →
  ∀ divisor : ℕ, divisor.Prime → power ∣ divisor - 1 → power ^ 2 < divisor →
    divisor ≤ 3 ^ Nat.sqrt power →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

/-- Middle sub-window: no common prime divisor strictly between `3 ^ sqrt power`
and `(7 / 2) ^ sqrt power` (expressed integrally as `2 ^ sqrt power * divisor ≤
7 ^ sqrt power`), above `power ^ 2`, eventually in `power`. -/
def H2 : Prop := ∃ threshold : ℕ, ∀ power : ℕ, power.Prime → threshold < power →
  ∀ divisor : ℕ, divisor.Prime → power ∣ divisor - 1 → power ^ 2 < divisor →
    3 ^ Nat.sqrt power < divisor → 2 ^ Nat.sqrt power * divisor ≤ 7 ^ Nat.sqrt power →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

/-- Each of `H1`, `H2` is implied by the target `OMA.R_oeis_a263647_R1.H2`
(with the same threshold), certifying that they are weakenings of the target. -/
theorem target_implies_H1 : OMA.R_oeis_a263647_R1.H2 → H1 := by
  rintro ⟨threshold, h⟩
  refine ⟨threshold, ?_⟩
  intro power powerPrime bigger divisor divisorPrime order square small hboth
  exact h power powerPrime bigger divisor divisorPrime order square
    (le_trans small (Nat.pow_le_pow_left (by norm_num : 3 ≤ 6) _)) hboth

theorem target_implies_H2 : OMA.R_oeis_a263647_R1.H2 → H2 := by
  rintro ⟨threshold, h⟩
  refine ⟨threshold, ?_⟩
  intro power powerPrime bigger divisor divisorPrime order square large bound hboth
  have hbound12 : 2 ^ Nat.sqrt power * divisor ≤ 2 ^ Nat.sqrt power * 6 ^ Nat.sqrt power := by
    calc
      2 ^ Nat.sqrt power * divisor ≤ 7 ^ Nat.sqrt power := bound
      _ ≤ 12 ^ Nat.sqrt power := Nat.pow_le_pow_left (by norm_num : 7 ≤ 12) _
      _ = 2 ^ Nat.sqrt power * 6 ^ Nat.sqrt power := by
        rw [← mul_pow]
        norm_num
  have small : divisor ≤ 6 ^ Nat.sqrt power :=
    Nat.le_of_mul_le_mul_left hbound12 (pow_pos (by decide) _)
  exact h power powerPrime bigger divisor divisorPrime order square small hboth

/-- Main clean-room reduction: `H1 → H2 → OMA.R_oeis_a263647_R1.H2`.

Given `H1` with threshold `T1` and `H2` with threshold `T2`, take
`max T1 (max T2 1156)`.  For `power > 1156 = 34^2` we have
`34 ≤ Nat.sqrt power`, so our sharpened bound gives
`2 ^ sqrt power * divisor ≤ 7 ^ sqrt power`.  Splitting on
`divisor ≤ 3 ^ sqrt power` applies `H1` in the short window and `H2` in the
remaining window `3 ^ sqrt power < divisor`.  The target hypothesis
`divisor ≤ 6 ^ sqrt power` is not needed in either case. -/
theorem main : H1 → H2 → OMA.R_oeis_a263647_R1.H2 := by
  intro h1 h2
  obtain ⟨T1, h1⟩ := h1
  obtain ⟨T2, h2⟩ := h2
  refine ⟨max T1 (max T2 1156), ?_⟩
  intro power powerPrime bigger divisor divisorPrime order square sixth hboth
  have h1156 : 1156 < power :=
    lt_of_le_of_lt ((le_max_right T2 1156).trans (le_max_right T1 _)) bigger
  have hsq34 : 34 * 34 ≤ power := by
    have : 34 * 34 < power := by norm_num at h1156 ⊢; exact h1156
    omega
  have hs : 34 ≤ Nat.sqrt power := Nat.le_sqrt.mpr hsq34
  have bound :=
    common_prime_bound_seven_halves powerPrime.pos divisorPrime hboth.1 hboth.2 hs
  by_cases short : divisor ≤ 3 ^ Nat.sqrt power
  · exact h1 power powerPrime (lt_of_le_of_lt (le_max_left T1 _) bigger)
      divisor divisorPrime order square short hboth
  · exact h2 power powerPrime
      (lt_of_le_of_lt ((le_max_left T2 1156).trans (le_max_right T1 _)) bigger)
      divisor divisorPrime order square (Nat.lt_of_not_ge short) bound hboth

end OMA.R_oeis_a263647_R1_H2_R1
