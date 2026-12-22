import OMAReductions.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1

/-!
Finite check of every odd number in (1, 2^24 + 1] via kernel-evaluated big-number bitmasks.

Index i stands for the odd number 2 i + 1. A sieve over the odd numbers below 2^24 + 2 is
computed in the kernel (GMP accelerated Nat operations): for every odd q < 4096 that is 3, 5
or prime to 30, the bits of the odd multiples q t (t at least 3) are cleared. A surviving bit
is then prime because its least prime factor would be at most 4096. A union of shifted copies
of the prime mask (shift by half a sum of at most two powers of two) covers all indices
1 .. 2^23, which the kernel checks as one bitmask equality.
-/

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1Proof

/-- Number of index bits: indices 0 .. 2^23 stand for odd numbers up to 2^24 + 1. -/
def NO : ℕ := 8388609

/-- Bits at multiples of q below q k (computed by one division). -/
def rep (q k : ℕ) : ℕ := (Nat.shiftLeft 1 (q * k) - 1) / (Nat.shiftLeft 1 q - 1)

/-- Indices of the odd multiples q t with t at least 3. -/
def pat (q : ℕ) : ℕ := Nat.shiftLeft (rep q (NO / q)) ((3 * q - 1) / 2)

/-- One sieve step. -/
def clr (S q : ℕ) : ℕ := Nat.land S (Nat.xor (Nat.shiftLeft 1 NO - 1) (pat q))

/-- All indices 1 .. NO - 1. -/
def S0 : ℕ := Nat.shiftLeft (Nat.shiftLeft 1 (NO - 1) - 1) 1

/-- Sieving numbers. -/
def qs : List ℕ := (List.range 4096).filter
  (fun q => decide (3 ≤ q ∧ q % 2 = 1 ∧ (q % 3 ≠ 0 ∨ q = 3) ∧ (q % 5 ≠ 0 ∨ q = 5)))

/-- The odd prime mask. -/
def SP : ℕ := qs.foldl clr S0

/-- Union of shifted copies. -/
def cov (S : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | l :: L => Nat.lor (Nat.shiftLeft S (l.map (2 ^ ·)).sum) (cov S L)

/-- Half shifts: exponent lists, the real shift is twice the sum. -/
def LH : List (List ℕ) := [[],[4],[3],[3,4],[5],[3,5],[4,5],[6],[4,6],[3,6],[8],[8,12],[5,6],[1,5],[7],[4,7],[5,7],[0,16],[2,5],[2,4],[3,7],[5,8],[2],[2,6],[6,7],[0,18],[9,11],[9],[1,4],[10],[9,18],[2,10],[2,7],[3,11],[7,9],[11,12],[11],[4,8],[8,11],[0],[6,8],[1,9],[7,10],[9,12],[4,10],[7,11],[10,18],[2,3],[13],[5,11],[7,8],[3,19],[15],[5,9],[9,10],[8,13],[17],[4,14],[12],[0,3],[7,13],[6,14],[4,12],[11,20],[16],[1,18],[5,12],[9,17],[11,14],[1,13],[6,21],[1,17],[10,12],[18],[4,9],[3,21],[14],[2,9],[8,10],[3,9],[4,20],[0,9],[5,13],[0,2],[15,17],[6,10],[9,16],[1],[0,8]]

/-- Target indices 1 .. 2^23. -/
def OM : ℕ := Nat.shiftLeft (Nat.shiftLeft 1 (NO - 1) - 1) 1

theorem chk : Nat.land (cov SP LH) OM = OM := by decide +kernel

theorem LH_len : ∀ l ∈ LH, l.length ≤ 2 := by decide

theorem tb_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_land a b i

theorem tb_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_lor a b i

theorem tb_xor (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

theorem tb_shl (x n i : ℕ) :
    (Nat.shiftLeft x n).testBit i = (decide (i ≥ n) && x.testBit (i - n)) :=
  Nat.testBit_shiftLeft x

theorem one_shl (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := Nat.one_shiftLeft n

theorem mask_bit (n i : ℕ) : (Nat.shiftLeft 1 n - 1).testBit i = decide (i < n) := by
  rw [one_shl, Nat.testBit_two_pow_sub_one]

/-- Geometric sum of powers 2^(q j), j < k. -/
def R (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ (q * k) + R q k

theorem R_mul (q k : ℕ) : R q k * (2 ^ q - 1) + 1 = 2 ^ (q * k) := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    obtain ⟨a, ha⟩ : ∃ a, 2 ^ q = a + 1 := ⟨2 ^ q - 1, by omega⟩
    rw [ha, Nat.add_sub_cancel] at ih ⊢
    rw [show q * (k + 1) = q * k + q by ring, pow_add, ha]
    simp only [R]
    nlinarith [ih]

theorem rep_eq (q k : ℕ) (hq : 1 ≤ q) : rep q k = R q k := by
  unfold rep
  rw [one_shl, one_shl, ← R_mul q k, Nat.add_sub_cancel]
  have : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  exact Nat.mul_div_cancel _ (by omega)

theorem R_lt (q k : ℕ) (hq : 1 ≤ q) : R q k < 2 ^ (q * k) := by
  have h := R_mul q k
  have : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have h2 : R q k ≤ R q k * (2 ^ q - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem testBit_R (q k j : ℕ) (hq : 1 ≤ q) (hj : j < k) : (R q k).testBit (q * j) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [R]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have : q * j < q * k := Nat.mul_lt_mul_of_pos_left h (by omega)
      rw [Nat.testBit_two_pow_add_gt this]
      exact ih h
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt (R_lt q j hq)]
      rfl

theorem pat_bit (q i : ℕ) (hq3 : 3 ≤ q) (hq2 : q % 2 = 1) (hi : i < NO)
    (hd : q ∣ 2 * i + 1) (hne : 2 * i + 1 ≠ q) : (pat q).testBit i = true := by
  obtain ⟨t, ht⟩ := hd
  have todd : t % 2 = 1 := by
    by_contra h0
    have : t = 2 * (t / 2) := by omega
    rw [this] at ht
    have : 2 * i + 1 = 2 * (q * (t / 2)) := by rw [ht]; ring
    omega
  have tne : t ≠ 1 := by
    rintro rfl
    exact hne (by rw [ht, mul_one])
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
  have hu : 1 ≤ u := by omega
  have h2 : 2 * i + 1 = 2 * (q * u) + q := by rw [ht]; ring
  have hsub : q * (u - 1) = q * u - q := Nat.mul_sub_one q u
  have hqu : q ≤ q * u := Nat.le_mul_of_pos_right q hu
  unfold pat
  rw [tb_shl, rep_eq q _ (by omega)]
  have hc : (3 * q - 1) / 2 ≤ i := by omega
  have hidx : i - (3 * q - 1) / 2 = q * (u - 1) := by omega
  rw [hidx]
  have hlt : u - 1 < NO / q := by
    have : (u - 1 + 1) * q ≤ NO := by
      rw [show u - 1 + 1 = u by omega, mul_comm]
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  simp only [hc, decide_true, Bool.true_and]
  exact testBit_R q _ _ (by omega) hlt

theorem clr_bit (S q i : ℕ) (hq3 : 3 ≤ q) (hq2 : q % 2 = 1) (h : (clr S q).testBit i = true) :
    S.testBit i = true ∧ (i < NO → q ∣ 2 * i + 1 → 2 * i + 1 = q) := by
  unfold clr at h
  rw [tb_land, tb_xor, mask_bit, Bool.and_eq_true] at h
  refine ⟨h.1, fun hi hd => ?_⟩
  by_contra hne
  have hp := pat_bit q i hq3 hq2 hi hd hne
  have h2 := h.2
  rw [hp, decide_eq_true hi] at h2
  exact absurd h2 (by decide)

theorem fold_bit (i : ℕ) : ∀ (l : List ℕ) (S : ℕ), (∀ q ∈ l, 3 ≤ q ∧ q % 2 = 1) →
    (l.foldl clr S).testBit i = true →
    S.testBit i = true ∧ (i < NO → ∀ q ∈ l, q ∣ 2 * i + 1 → 2 * i + 1 = q) := by
  intro l
  induction l with
  | nil => intro S _ h; exact ⟨h, fun _ q hq => by simp at hq⟩
  | cons q l ih =>
    intro S hl h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih (clr S q) (fun q' hq' => hl q' (List.mem_cons_of_mem q hq')) h
    have hq := hl q List.mem_cons_self
    obtain ⟨h3, h4⟩ := clr_bit S q i hq.1 hq.2 h1
    refine ⟨h3, fun hi q' hq' hd => ?_⟩
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact h4 hi hd
    · exact h2 hi q' hq' hd

theorem S0_bit (i : ℕ) (h : S0.testBit i = true) : 1 ≤ i ∧ i < NO := by
  unfold S0 at h
  rw [tb_shl, mask_bit, Bool.and_eq_true] at h
  have h1 := of_decide_eq_true h.1
  have h2 := of_decide_eq_true h.2
  unfold NO at h2 ⊢
  omega

theorem qs_mem (q : ℕ) (h : q ∈ qs) : 3 ≤ q ∧ q % 2 = 1 := by
  unfold qs at h
  rw [List.mem_filter] at h
  have := of_decide_eq_true h.2
  exact ⟨this.1, this.2.1⟩

theorem SP_prime (i : ℕ) (h : SP.testBit i = true) : 1 ≤ i ∧ (2 * i + 1).Prime := by
  obtain ⟨h1, h2⟩ := fold_bit i qs S0 qs_mem h
  obtain ⟨hi1, hi2⟩ := S0_bit i h1
  refine ⟨hi1, ?_⟩
  by_contra hp
  set m := 2 * i + 1 with hm
  have hm2 : 2 ≤ m := by omega
  have hmle : m ≤ 16777217 := by unfold NO at hi2; omega
  have hr : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
  have hrd : Nat.minFac m ∣ m := Nat.minFac_dvd m
  have hlt : Nat.minFac m < m := (Nat.not_prime_iff_minFac_lt hm2).mp hp
  have hsq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hp
  set r := Nat.minFac m with hrdef
  have hr2 := hr.two_le
  have hr4 : r ≤ 4096 := by nlinarith
  have hodd : r % 2 = 1 := by
    by_contra h0
    have : 2 ∣ m := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hrd
    omega
  have h3 : r % 3 ≠ 0 ∨ r = 3 := by
    by_cases h0 : r % 3 = 0
    · right
      rcases hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · omega
    · left; exact h0
  have h5 : r % 5 ≠ 0 ∨ r = 5 := by
    by_cases h0 : r % 5 = 0
    · right
      rcases hr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h
      · omega
      · omega
    · left; exact h0
  have hmem : r ∈ qs := by
    unfold qs
    rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, decide_eq_true ⟨by omega, hodd, h3, h5⟩⟩
  have := h2 hi2 r hmem hrd
  omega

theorem cov_bit (S : ℕ) : ∀ (L : List (List ℕ)) (i : ℕ), (cov S L).testBit i = true →
    ∃ l ∈ L, (l.map (2 ^ ·)).sum ≤ i ∧ S.testBit (i - (l.map (2 ^ ·)).sum) = true := by
  intro L
  induction L with
  | nil => intro i h; simp [cov] at h
  | cons l L ih =>
    intro i h
    simp only [cov] at h
    rw [tb_lor, Bool.or_eq_true, tb_shl, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨l, List.mem_cons_self, of_decide_eq_true h1, h2⟩
    · obtain ⟨l', hl', h3⟩ := ih i h
      exact ⟨l', List.mem_cons_of_mem l hl', h3⟩

theorem sum_succ (l : List ℕ) :
    ((l.map (· + 1)).map (2 ^ ·)).sum = 2 * (l.map (2 ^ ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, pow_succ]
    ring

theorem OM_bit (i : ℕ) (h1 : 1 ≤ i) (h2 : i < NO) : OM.testBit i = true := by
  unfold OM
  rw [tb_shl, mask_bit]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1Proof

open OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1Proof in
theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R1_H1_R1.H1 := by
  intro n hodd h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hi1 : 1 ≤ i := by omega
  have hi2 : i < NO := by unfold NO; omega
  have hb : (cov SP LH).testBit i = true := by
    have h := congrArg (fun x => x.testBit i) chk
    simp only [tb_land, OM_bit i hi1 hi2, Bool.and_true] at h
    exact h
  obtain ⟨l, hl, hle, hS⟩ := cov_bit SP LH i hb
  obtain ⟨-, hp⟩ := SP_prime _ hS
  refine ⟨2 * (i - (l.map (2 ^ ·)).sum) + 1, ↑(l.map (· + 1)), hp, ?_, ?_⟩
  · rw [Multiset.coe_card, List.length_map]
    exact LH_len l hl
  · rw [Multiset.map_coe, Multiset.sum_coe, sum_succ]
    omega
