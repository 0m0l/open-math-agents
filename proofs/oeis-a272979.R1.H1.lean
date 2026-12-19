import OMAReductions.R_oeis_a272979_R1

open OMA.S_oeis_a272979
open OMA.R_oeis_a272979_R1

private def stepGo (c e m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (m <<< (c * k ^ e)) ||| stepGo c e m k

private lemma testBit_stepGo (c e m K n : ℕ) :
    (stepGo c e m K).testBit n = true ↔
      ∃ k < K, c * k ^ e ≤ n ∧ m.testBit (n - c * k ^ e) = true := by
  induction K with
  | zero => simp [stepGo]
  | succ K ih =>
    simp only [stepGo, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft]
    constructor
    · rintro (h | ⟨k, hk, hle, hbit⟩)
      · by_cases hge : c * K ^ e ≤ n
        · simp only [ge_iff_le, hge, decide_true, Bool.true_and] at h
          exact ⟨K, Nat.lt_succ_self K, hge, h⟩
        · simp [hge] at h
      · exact ⟨k, Nat.lt_succ_of_lt hk, hle, hbit⟩
    · rintro ⟨k, hk, hle, hbit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
      · exact Or.inr ⟨k, hklt, hle, hbit⟩
      · left
        simp only [ge_iff_le, hle, decide_true, Bool.true_and]
        exact hbit

private def coverMask (B1 B2 B3 B4 a b c d : ℕ) : ℕ :=
  let m1 := stepGo a 2 1 B1
  let m2 := stepGo b 2 m1 B2
  let m3 := stepGo c 3 m2 B3
  stepGo d 4 m3 B4

private lemma testBit_coverMask (B1 B2 B3 B4 a b c d n : ℕ) :
    (coverMask B1 B2 B3 B4 a b c d).testBit n = true ↔
      ∃ x < B1, ∃ y < B2, ∃ z < B3, ∃ w < B4,
        n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4 := by
  dsimp [coverMask]
  rw [testBit_stepGo]
  constructor
  · rintro ⟨w, hw, hdw, hm3⟩
    rw [testBit_stepGo] at hm3
    rcases hm3 with ⟨z, hz, hcz, hm2⟩
    rw [testBit_stepGo] at hm2
    rcases hm2 with ⟨y, hy, hby, hm1⟩
    rw [testBit_stepGo] at hm1
    rcases hm1 with ⟨x, hx, hax, h1⟩
    have h0 : n - d * w ^ 4 - c * z ^ 3 - b * y ^ 2 - a * x ^ 2 = 0 := by
      by_contra hnz
      have hpos : 0 < n - d * w ^ 4 - c * z ^ 3 - b * y ^ 2 - a * x ^ 2 := Nat.pos_of_ne_zero hnz
      have hbt := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h1
      omega
    exact ⟨x, hx, y, hy, z, hz, w, hw, by omega⟩
  · rintro ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩
    refine ⟨w, hw, by omega, ?_⟩
    rw [testBit_stepGo]
    refine ⟨z, hz, by omega, ?_⟩
    rw [testBit_stepGo]
    refine ⟨y, hy, by omega, ?_⟩
    rw [testBit_stepGo]
    refine ⟨x, hx, by omega, ?_⟩
    have hz0 : a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4 - d * w ^ 4 -
        c * z ^ 3 - b * y ^ 2 - a * x ^ 2 = 0 := by omega
    rw [hz0]
    rfl

private lemma testBit_two_pow_sub_one (k n : ℕ) :
    (2 ^ k - 1).testBit n = decide (n < k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_lt_succ, decide_true]
      have hodd : (2 ^ (k + 1) - 1) % 2 = 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [pow_succ']
        omega
      simp [Nat.testBit_zero, hodd]
    | succ n =>
      simp only [Nat.succ_lt_succ_iff]
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [pow_succ']
        omega
      rw [Nat.testBit_succ, hdiv, ih n]

private lemma full_cover_iff (m B : ℕ) :
    (m &&& (2 ^ (B + 1) - 1) == 2 ^ (B + 1) - 1) = true ↔ ∀ n ≤ B, m.testBit n = true := by
  rw [beq_iff_eq]
  constructor
  · intro h n hn
    have ht := congrArg (fun t => t.testBit n) h
    rw [Nat.testBit_and, testBit_two_pow_sub_one, decide_eq_true (by omega)] at ht
    simpa using ht
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, testBit_two_pow_sub_one]
    by_cases hi : i < B + 1
    · simp [hi, h i (by omega)]
    · simp [hi]

private lemma pow_bound_le {c x B n : ℕ} (hc : 0 < c) (hx : B ≤ x) (hpow : c * x ^ e ≤ n)
    (he : B ^ e > n) : False := by
  have h1 : B ^ e ≤ x ^ e := Nat.pow_le_pow_left hx e
  have h2 : B ^ e ≤ c * x ^ e := Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hc)
  omega

private lemma rep_15_iff (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ n ≤ 15, ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4) ↔
      (coverMask 4 4 3 2 a b c d &&& 65535 == 65535) = true := by
  have h65535 : (65535 : ℕ) = 2 ^ (15 + 1) - 1 := by norm_num
  rw [h65535, full_cover_iff _ 15]
  constructor
  · intro h n hn
    obtain ⟨x, y, z, w, heq⟩ := h n hn
    rw [testBit_coverMask]
    have hx : x < 4 := by
      by_contra hx4
      exact pow_bound_le ha (by omega : 4 ≤ x) (by omega : a * x ^ 2 ≤ n) (by omega : 4 ^ 2 > n)
    have hy : y < 4 := by
      by_contra hy4
      exact pow_bound_le hb (by omega : 4 ≤ y) (by omega : b * y ^ 2 ≤ n) (by omega : 4 ^ 2 > n)
    have hz : z < 3 := by
      by_contra hz3
      exact pow_bound_le hc (by omega : 3 ≤ z) (by omega : c * z ^ 3 ≤ n) (by omega : 3 ^ 3 > n)
    have hw : w < 2 := by
      by_contra hw2
      exact pow_bound_le hd (by omega : 2 ≤ w) (by omega : d * w ^ 4 ≤ n) (by omega : 2 ^ 4 > n)
    exact ⟨x, hx, y, hy, z, hz, w, hw, heq⟩
  · intro h n hn
    obtain ⟨x, _, y, _, z, _, w, _, heq⟩ := (testBit_coverMask 4 4 3 2 a b c d n).mp (h n hn)
    exact ⟨x, y, z, w, heq⟩

private def mask825 : ℕ := (1 <<< 825) - 1

private lemma mask825_eq : mask825 = 2 ^ (824 + 1) - 1 := by
  simp [mask825, Nat.shiftLeft_eq]

private lemma rep_824_iff (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ n ≤ 824, ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4) ↔
      (coverMask 29 29 10 6 a b c d &&& mask825 == mask825) = true := by
  rw [mask825_eq, full_cover_iff _ 824]
  constructor
  · intro h n hn
    obtain ⟨x, y, z, w, heq⟩ := h n hn
    rw [testBit_coverMask]
    have hx : x < 29 := by
      by_contra hx29
      exact pow_bound_le ha (by omega : 29 ≤ x) (by omega : a * x ^ 2 ≤ n) (by omega : 29 ^ 2 > n)
    have hy : y < 29 := by
      by_contra hy29
      exact pow_bound_le hb (by omega : 29 ≤ y) (by omega : b * y ^ 2 ≤ n) (by omega : 29 ^ 2 > n)
    have hz : z < 10 := by
      by_contra hz10
      exact pow_bound_le hc (by omega : 10 ≤ z) (by omega : c * z ^ 3 ≤ n) (by omega : 10 ^ 3 > n)
    have hw : w < 6 := by
      by_contra hw6
      exact pow_bound_le hd (by omega : 6 ≤ w) (by omega : d * w ^ 4 ≤ n) (by omega : 6 ^ 4 > n)
    exact ⟨x, hx, y, hy, z, hz, w, hw, heq⟩
  · intro h n hn
    obtain ⟨x, _, y, _, z, _, w, _, heq⟩ := (testBit_coverMask 29 29 10 6 a b c d n).mp (h n hn)
    exact ⟨x, y, z, w, heq⟩

private lemma has_one_of_rep15 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : ∀ n ≤ 15, ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4) :
    a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 := by
  obtain ⟨x, y, z, w, h1⟩ := h 1 (by decide)
  by_contra hne
  push Not at hne
  rcases hne with ⟨ha1, hb1, hc1, hd1⟩
  have hx : x = 0 := by
    by_contra hx0
    have ha2 : 2 ≤ a := by omega
    have hpow : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x (Nat.pos_of_ne_zero hx0)
    have hmul : 2 ≤ a * x ^ 2 := by nlinarith
    omega
  have hy : y = 0 := by
    by_contra hy0
    have hb2 : 2 ≤ b := by omega
    have hpow : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y (Nat.pos_of_ne_zero hy0)
    have hmul : 2 ≤ b * y ^ 2 := by nlinarith
    omega
  have hz : z = 0 := by
    by_contra hz0
    have hc2 : 2 ≤ c := by omega
    have hpow : 1 ≤ z ^ 3 := Nat.one_le_pow 3 z (Nat.pos_of_ne_zero hz0)
    have hmul : 2 ≤ c * z ^ 3 := by nlinarith
    omega
  have hw : w = 0 := by
    by_contra hw0
    have hd2 : 2 ≤ d := by omega
    have hpow : 1 ≤ w ^ 4 := Nat.one_le_pow 4 w (Nat.pos_of_ne_zero hw0)
    have hmul : 2 ≤ d * w ^ 4 := by nlinarith
    omega
  simp [hx, hy, hz, hw] at h1

private def check16B (a b c d : ℕ) : Bool :=
  if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ b ∧
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) ∧
      (a = 16 ∨ b = 16 ∨ c = 16 ∨ d = 16) then
    !(coverMask 4 4 3 2 a b c d &&& 65535 == 65535)
  else true

private def check16Range : Bool :=
  (List.range 17).all fun a =>
    (List.range 17).all fun b =>
      (List.range 17).all fun c =>
        (List.range 17).all fun d => check16B a b c d

private lemma check16Range_ok : check16Range = true := by
  decide +kernel

private lemma check15_none16 :
    ∀ a b c d : Fin 17, 0 < a.val → 0 < b.val → 0 < c.val → 0 < d.val → a.val ≤ b.val →
      (a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1) →
      (a.val = 16 ∨ b.val = 16 ∨ c.val = 16 ∨ d.val = 16) →
      (coverMask 4 4 3 2 a.val b.val c.val d.val &&& 65535 == 65535) = false := by
  intro a b c d ha hb hc hd hab h1 h16
  have h0 := check16Range_ok
  simp only [check16Range, List.all_eq_true, List.mem_range] at h0
  have hcheck := h0 a.val a.isLt b.val b.isLt c.val c.isLt d.val d.isLt
  dsimp only [check16B] at hcheck
  rw [if_pos ⟨ha, hb, hc, hd, hab, h1, h16⟩, Bool.not_eq_true'] at hcheck
  exact hcheck

private def fastCheck824 (a b c d : ℕ) : Bool :=
  (coverMask 4 4 3 2 a b c d &&& 65535 == 65535) &&
  (coverMask 29 29 10 6 a b c d &&& mask825 == mask825)

private lemma fastCheck824_iff (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∀ n ≤ 824, ∃ x y z w : ℕ, n = a * x ^ 2 + b * y ^ 2 + c * z ^ 3 + d * w ^ 4) ↔
      fastCheck824 a b c d = true := by
  unfold fastCheck824
  rw [Bool.and_eq_true, ← rep_15_iff a b c d ha hb hc hd, ← rep_824_iff a b c d ha hb hc hd]
  exact ⟨fun h => ⟨fun n hn => h n (by omega), h⟩, fun h => h.2⟩

private def knownList : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 1, 1), (1, 3, 1, 1), (1, 6, 1, 1), (2, 3, 1, 1), (2, 4, 1, 1), (1, 1, 2, 1),
   (1, 4, 2, 1), (1, 2, 3, 1), (1, 2, 4, 1), (1, 2, 12, 1), (1, 1, 1, 2), (1, 2, 1, 2),
   (1, 3, 1, 2), (1, 4, 1, 2), (1, 5, 1, 2), (1, 11, 1, 2), (1, 12, 1, 2), (2, 4, 1, 2),
   (3, 5, 1, 2), (1, 1, 4, 2), (1, 1, 1, 3), (1, 2, 1, 3), (1, 3, 1, 3), (1, 2, 4, 3),
   (1, 2, 1, 4), (1, 3, 1, 4), (2, 3, 1, 4), (1, 1, 2, 4), (1, 2, 2, 4), (1, 8, 2, 4),
   (1, 2, 3, 4), (1, 1, 1, 5), (1, 2, 1, 5), (2, 3, 1, 5), (2, 4, 1, 5), (1, 3, 2, 5),
   (1, 1, 1, 6), (1, 3, 1, 6), (1, 1, 2, 6), (1, 2, 1, 8), (1, 2, 4, 8), (1, 2, 1, 10),
   (1, 1, 2, 10), (1, 2, 1, 11), (2, 4, 1, 11), (1, 2, 1, 12), (1, 1, 2, 13), (1, 2, 1, 14),
   (1, 2, 1, 15)]

private def check824Row (a : ℕ) : Bool :=
  (List.range 16).all fun b =>
    (List.range 16).all fun c =>
      (List.range 16).all fun d =>
        if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ≤ b ∧ (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) then
          fastCheck824 a b c d == knownList.contains (a, b, c, d)
        else true

private lemma check824Row_1 : check824Row 1 = true := by decide +kernel
private lemma check824Row_2 : check824Row 2 = true := by decide +kernel
private lemma check824Row_3 : check824Row 3 = true := by decide +kernel
private lemma check824Row_4 : check824Row 4 = true := by decide +kernel
private lemma check824Row_5 : check824Row 5 = true := by decide +kernel
private lemma check824Row_6 : check824Row 6 = true := by decide +kernel
private lemma check824Row_7 : check824Row 7 = true := by decide +kernel
private lemma check824Row_8 : check824Row 8 = true := by decide +kernel
private lemma check824Row_9 : check824Row 9 = true := by decide +kernel
private lemma check824Row_10 : check824Row 10 = true := by decide +kernel
private lemma check824Row_11 : check824Row 11 = true := by decide +kernel
private lemma check824Row_12 : check824Row 12 = true := by decide +kernel
private lemma check824Row_13 : check824Row 13 = true := by decide +kernel
private lemma check824Row_14 : check824Row 14 = true := by decide +kernel
private lemma check824Row_15 : check824Row 15 = true := by decide +kernel

private lemma check824_part (a b c d : Fin 16) (ha : 0 < a.val) (hb : 0 < b.val)
    (hc : 0 < c.val) (hd : 0 < d.val) (hab : a.val ≤ b.val)
    (h1 : a.val = 1 ∨ b.val = 1 ∨ c.val = 1 ∨ d.val = 1) :
    fastCheck824 a.val b.val c.val d.val = knownList.contains (a.val, b.val, c.val, d.val) := by
  have hrow : check824Row a.val = true := by
    rcases a with ⟨av, hav⟩
    dsimp only at ha ⊢
    interval_cases av
    · exact check824Row_1
    · exact check824Row_2
    · exact check824Row_3
    · exact check824Row_4
    · exact check824Row_5
    · exact check824Row_6
    · exact check824Row_7
    · exact check824Row_8
    · exact check824Row_9
    · exact check824Row_10
    · exact check824Row_11
    · exact check824Row_12
    · exact check824Row_13
    · exact check824Row_14
    · exact check824Row_15
  simp only [check824Row, List.all_eq_true, List.mem_range] at hrow
  have hc1 := hrow b.val b.isLt c.val c.isLt d.val d.isLt
  rw [if_pos ⟨ha, hb, hc, hd, hab, h1⟩, beq_iff_eq] at hc1
  exact hc1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma known_sub_knownList : ∀ q ∈ known, q ∈ knownList := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma knownList_sub_known : ∀ q ∈ knownList, q ∈ known := by
  decide

private lemma knownList_has_one :
    ∀ q ∈ knownList, q.1 = 1 ∨ q.2.1 = 1 ∨ q.2.2.1 = 1 ∨ q.2.2.2 = 1 := by
  decide

theorem OMA.solution : OMA.R_oeis_a272979_R1.H1 := by
  constructor
  · intro a b c d ha hb hc hd hab hrep
    by_contra h16
    have h16' : a.val = 16 ∨ b.val = 16 ∨ c.val = 16 ∨ d.val = 16 := by omega
    have h1 := has_one_of_rep15 ha hb hc hd hrep
    have hc1 := check15_none16 a b c d ha hb hc hd hab h1 h16'
    have hc2 := (rep_15_iff a.val b.val c.val d.val ha hb hc hd).mp hrep
    rw [hc1] at hc2
    exact Bool.false_ne_true hc2
  · intro a b c d ha hb hc hd hab
    constructor
    · intro hrep
      have h1 := has_one_of_rep15 ha hb hc hd (fun n hn => hrep n (by omega))
      have hc1 := check824_part a b c d ha hb hc hd hab h1
      have hc2 := (fastCheck824_iff a.val b.val c.val d.val ha hb hc hd).mp hrep
      rw [hc1] at hc2
      exact knownList_sub_known _ (List.contains_iff_mem.mp hc2)
    · intro hmem
      have hmemL := known_sub_knownList _ hmem
      have h1_or := knownList_has_one (a.val, b.val, c.val, d.val) hmemL
      have hcont : knownList.contains (a.val, b.val, c.val, d.val) = true :=
        List.contains_iff_mem.mpr hmemL
      have hc1 := check824_part a b c d ha hb hc hd hab h1_or
      rw [hcont] at hc1
      exact (fastCheck824_iff a.val b.val c.val d.val ha hb hc hd).mpr hc1
