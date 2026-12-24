import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9
import Mathlib

/-
# Mixed progressions on the 216-cell window

-- Credit: @William7743
-- Agent: Codex

The propagation and packed-certificate soundness lemmas are adapted
from @elisemory's Apache-2.0 proof for the sibling branch
Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4
https://github.com/lefttosolve2/open-math-agents/pull/229697
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Changes include a different target and initial masks, new point
dictionaries and a freshly generated case tree. A decision node colors
a currently free position. Each terminal group is packed into bit lanes
and checked in the kernel. No solver verdict is assumed.
-/

namespace OMA.MixedProgression3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x

lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (512 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))


private lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1

private lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h


private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 512, AtBit j pm x ↔ x = p) ∨ (∀ x < 512, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_512 : (1 : Nat) < 2 ^ 512 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 512 size))
  Nat.beq (Nat.land (diffuse 9 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 512 n))) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 512 * j < 512 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_512 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left512 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 512 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 512 * j + x < 512 * n; omega : 512 * j + x < Nat.mul 512 n)).mp hb)

lemma join_right512 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 512 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 512 * n ≤ 512 * (n + j) + x; omega : Nat.mul 512 n ≤ 512 * (n + j) + x)).mp hb
  change Bit d (512 * (n + j) + x - 512 * n) at he
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 512 sz) a (Nat.land b (low (Nat.mul 512 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 512 * j + x < 512 * sz; omega)).mp h)
  · have he := (join_hi (by change 512 * sz ≤ 512 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 512 sz))) (512 * j + x - 512 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 512 * j + x - 512 * sz < 512 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 512 * j + x - 512 * sz = 512 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 512 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 512 g)), Nat.land s.2 (low (Nat.shiftLeft 512 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left512 hN hj' hv'.1, join_left512 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 512 g), Nat.shiftRight s.2 (Nat.shiftLeft 512 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (512 * j2 + x + Nat.shiftLeft 512 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 512 * j2 + x + 512 * 2 ^ g = 512 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right512 hv'.1, join_right512 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 512 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right512 (fact_and_left hsf.1.1), join_right512 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left512 hN hjf (fact_or hsf.1.1 hfpm), join_left512 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 512 (Nat.lor s.1 bit) r.red, joinBits 512 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 512 (Nat.lor s.1 bit) s.1, joinBits 512 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 512 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (512 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right512 hs.1, join_right512 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left512 hN hj hv.1, join_left512 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right512 hv.1, join_right512 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left512 (n := 1) hN h0 (set_color hs.1 hp),
            join_left512 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right512 (n := 1) hs.1,
            join_right512 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left512 (n := 1) hN h0 (set_color hs.1 hp),
          join_left512 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right512 (n := 1) hv.1,
          join_right512 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

def initR : Nat := 0x100000008000000000000000000
def initB : Nat := 0x8208228248208200000000000000000000

def palCh0 : Nat := 0xd7d6d5d4d3d2d0cfcecdcccac8c7c6c4c2c0be8d8785817b7572716f696866635d57514b2e221c1b1a191716131211100f0e0d0c0b0a090807050403020100cbc9c5c1bcba24201e181406d12a281f15c33023bfbbb826aeb6b52cb9b71d272521b4bd2bb2b0af783229b1b337a7ac7933a52faaada2aba83136992da4a9733ca66ea37d6d989f93a03b6c44349c83707c67393d386591776b609e613f45a141649d50438b427494628f5f40359b7e54533e92976a8a48804c5984559a8995903a4a477f7a4d86885658965b8c765e494f4e465a5c52828e
def palNc0 : Nat := 0xd6d5d2d1d0cecdc4c08785817b75716f696866635d57514b2e110c0a0806050200d4d3c28d1810070401d7cfca721a140ec81e131209cc0f0b0316150dc91ccbc71bc6ae2224c3bebc2a1920172630c5281f1dbab823c1bfb678b4b9bb2cbd3227b5b22b25b737acaa21b0afb1b3293379aba8a7a2a636a0312fad2da4a598349c3c3b446ea9645040a36c3e707c426d7d38739e9f4c997e3d6277454a924383483f398a936560748c9b47913a9d9a94616a416b86a16756598b35885484907a5855964653805f8f5e4e974d7f894f95765a5c5b5249828e

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 6 4 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 6 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h135 h75 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 75 ∨ i.val = 104 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · exact h75
    · exact h104
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 81 ∨ i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 ∨ i.val = 135 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h81
    · exact h87
    · exact h93
    · exact h99
    · exact h102
    · exact h105
    · exact h111
    · exact h113
    · exact h117
    · exact h123
    · exact h129
    · exact h135

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 141 (s 114 (s 121 (s 103 (s 77 (k 6 8 12 0x39c502e1aedec8802dad6bc5752aa1cf7b4d0ecfd0173598eef9533ea52fa1a5924ce64d769f20983341a54c5daf52b5f6f5acd387ead1752605a7eadd00dacc66900834d9c130acc6f9509a348834cd6aceb2b7da6cb967834b204e983376bab34bd79ad8b25ad346998df204953a0f95200d2b41b8ce09da601a4470b7ca6bb4a132acb2b565499af54ab24d310981675dcf7167be2f162c2a3668b15dff160803959bf14599d7e5a3b4d5100209d4d4a62c1113455c0f327b446b34b99d01683 (by decide +kernel)) (k 6 8 12 0x14147998d166a792d0bcdb82d6281d656f0bcea9307618176305406dc12091ee35c0e15859dd5af06ec0c605a2d53f574f3192ddae6de058c2b21a2d7202f33a5a56ac0b05057270394a968b452f1f16016d7cb0521c026a6c7d5ea831c69de396ad863598cc98e4a83413654477b4af9ad8bcbccc646b81e673bcde2315131e561cfa5acc8d1d21302eeb23eb0cc9b7b552c59e6580f31ce10316fe4c16c1c9bae94101b9a8b761ea53be1fcb2f4c2b21d0d3e0156d25c7c1ad668e56f3a32dd2907d28fce59dd743 (by decide +kernel))) (s 143 (s 91 (k 6 7 10 0x396332951b57cadb6ce61ab4af111de4cba8db4c09118cd178cb3709634ad08a3479e0cb9caaf3af0482957d46e13b1d599351b1942e92646ab1fa546f5d0d91ad58b02fa9b35d1424d193e27592af0675b6d5ca16a2c636149886bef254b3fa54675825405643 (by decide +kernel)) (k 6 8 13 0x2e4c2d71e573bf2b712b3af978e62b251f3ad1c3ad76395bca8cb3ea6f360649b26cad65595b6ddbf484e1cda68f05bb17674a6bfae966f1cc1e582cd098d74b2119278b7686b7ac54570749bac12cdf0f67b4d3ee83459b5dd6358ad669be1ecb45afcd5daeebe1f2ea8b0868b16b61a2734cd669d2a631783f2609b9ac5d3109ea8e7ec3733af17166b0f73bf2faadcc26bc6fbcfb8e7063593f684d317d61f8663ac82756cbdd724e1f2f65eefe1c8d86e9e092a70f09dba79508bb38a989143cafe95275228f19b1a13856ba86da54db990c2b (by decide +kernel))) (s 118 (k 6 5 8 0x32c7c1d78237ab039659b1d2d5ff5e970f6dcaf72b59d2dab6ca5e744336687 (by decide +kernel)) (s 148 (k 6 8 12 0x294d88c0c68b2a3060ba7914334c0deab075c25cb16c635dd74b941c7ae526dd2f2cd9c14ae979b36ac16f77559e0ff91af2076b0ea52f5cb1af3052fc604d32657d5afb444979ad63f19e0ed48bd24495e30866cceb41825537b9e6ed3c5c52abddb9683349508f0054dce26e32cf4076e9e7ccd6a1ec583366134c6a1749ce0d29bd0fa62f860941b2cd069b742ff2c58d7f904dada1dadd2cd9c30b6c71972db9fd3671901cb69674190c2b (by decide +kernel)) (k 6 8 14 0x59ebc92a384cdf499be0741781972f1528a963bada69f741ae5d8a1694cc0e81a4a9fab1394d7195282e8454c56dbc1fa84d2a5133ef2a5496466898d35ad5255c8f2ab4cd6dcf14ab14aaebd5f224d0ca87ce324342615b8d5283fe7cbb48d70a5e683c4f5ea0d235faab363bade933613305ca9cbd5d5b04319b7334e0f51dba59f334e910cd98e5e6e5343f9616d8e09c24ab8c90d098569963f2ca873426597a0ef6972c69fe7cf91d66f3871639615dadf3dc6e5701034e65924fb75ca16cca9a435e797d7224fb7da615ced42eaec67b528ccb3e95adb3b5e64d3287e0ed58630010cd9a0dd7042656dfeebeb3a372ec5d6f5e942e0b330efcf976b31b09facc7f96197fd4234367ebb7c11099f375fca1345a09319b32185635a93 (by decide +kernel)))))) (s 115 (s 97 (s 143 (k 6 8 15 0x28d87a85ce546f31439cae65beaad35ae93c73a0d106f7325db8801294cebc543ca6edebccb9a6533a3f4d37b3af148eb99b43c543dd5b8bccb98d3f551aa330094a1d70366b971078ced37b9eae09522562e6982588b9ae50f5cae459d8cebce70abdec0f35cb1f9487b6dca5e6798db9525f9679f93b1a56b9539845a673a2e22a8c576a73b45cd6b14c939cc912996708cba586701f38db84c55a5732e634e721364f31a0c6769b0c9df534f6d7716734635a4a67351a5dcef752ef348a14cc6ea67752e635ea99cb8e451e2347c4a695ae4c2d6df4931a5a01e623 (by decide +kernel)) (s 130 (k 6 7 11 0x2933c76a831f28d783ad77b6f6a73fadd56a15a855efd494c69ae56a4989384af761a4d97bcd333e4a53d51afd59d6395bf0a11270a4dfa9b57c0f5529433ac8708319864842bed74bd5c57c9a2070f52497491af8cc3cb6f55d30cd77048bf79b6cad34adae067b59894a2eafac96d258928eb9ac6b (by decide +kernel)) (k 6 8 14 0x10b6122da4a0d70920d4334a96f1f25a193bc325cf0b1da2b52b9def4c9476f511fc0eb2e616c5c254be2bd31ae9477cd6591ae779658f2e624ee6bf72187ee72bf2e35f56e69d3d1d0d0ba52afc93a5ca93a5b6f4cc92b93aca9d17191a52f392e6d370fa606616a1654ceb92d72b903950e9c65c78a75e323595f69234ee68f1686bc2cb9e2e12e58fc6675a26f3293d6e1635c83d1146b4ae065b67295ce9c96e4ef66e949262b70f121d4f3a1d8f73b9d3f57254ac9f70b0a24e9281c734e1533f5b5864af6e9f4b8c69973e4bf7aad3826cbb0d51858cc72fc1a6ccdd24fb43925756e94a4a675af3 (by decide +kernel)))) (s 85 (s 137 (k 6 7 13 0x2ce1ea1669d72cead1d762cf9e39dc55860b44e5ba4d639f349ae2cbf0727b9049d6e11c6734d970b283cc95bbee48b318cd1c64bd15d35ceb1a705c8d6a74d13c542d9546eb65c6863c58a126148d71b9374d73e8d578230b1e64b70986af1c69583365126130d65c27260cdd5cea31db9c2cfca6d302739d533a609b2f8cda2363399d72950ab6c5573a7c971614451d695a53 (by decide +kernel)) (k 6 8 13 0x42d4bcb829b198db035c504dc654d9a719d2966fc8cd8ceb2da75e72a14f1185a6443f74532e5e56a4e329952674134ef1a11ce44ea4444ade9a0149d75ca971aec703488dde06912168d63b5a9c6a381a7788ebf06cab9ee723497f235c645b6565ead2895d1714ef9a65e8cb14ca6a517ba9266c496a4e06b8b0a5e16c29704b8f112da56ca3ce69f2d73c53a8264b1ac47b92e6596270bcc5b094ceb167ab036ef729e6632cc6a6992548dbe2d360736afd548eb69a1dc474aab799ae69489d2a52f3966493ae95c549274c1998d41b56b91aec643 (by decide +kernel))) (k 6 8 13 0x894d1ae64dce0f7380c68281787be6098ae099a170e9c27698c4a3ad94ea96999a9731a755ea4392349fa94dcbd11458daf04d56094bc16b01dee3129b57893aee990d06bcdd2cb558e47bb021877d2f56e42b00e7eaddd44d788e587535818d4b527881ecbcc218ce144bdad37718f3d4a9e85a3f55e28d52d49cd355a93799f1ecb55c30a8c55862ccb992c5381a4c93ec6682cf18527df7321a578891c0d02c562dd868ed53b8eab84fde04eaf5e4859a8dd4a8f19a7dcea68d180732188d17173f9381bc7c47843c3e14a41ea1c70a520f127a3b5e18b8c49232cb1c4f15e2c04e8a9478daf1144e6598e3bb3c93ed152907a2c33263b60f4551c8c0ba1853 (by decide +kernel)))) (s 103 (s 127 (k 6 8 14 0x5ab1f1df5277ed08fd399c6e7cca6df3e62541325b85f4fdccb71ae88720c3a440985fb20319a2dceb62e96d5495996f443af99e9725ae5afbfee0e8ba6cb3d3f8b5ca5e04802a3590d7277edf5c41b0c8e6974332de6eade3ca99de403382850d0bfa8eb5cc1cab8d6592a0de43d9ab364b13c1124716689604dae86d1e47a1292758332759225bc1dafc7c70eb2a74259d7334c03be26d37cce012c9303326c59e52fc2fb7950948908b464c9307a55a526c372bdbe15a3262314edeb931ae50875c7302eeb (by decide +kernel)) (k 6 7 13 0x18bf7950846f6e9c14fba536b62eb3a72a156eb04940563d76a5312f4b32e12dc24f1e6b7465582977d074c5c2294a1676b5485825276a75a5717a583642be481c3f1684f145ba96b99aeb96ac0843b5cc91f887be00e60aa5cb3b8df4ffee158ad4acc68bc4001078bc1a1325a076cb64c7340245399b21b263464b5e3e0321a9614c26c1eb9dbdc31e84e94142783a19b3 (by decide +kernel))) (s 107 (s 85 (k 6 7 11 0x6378fdc957b3b564a2032d5a2c304a56847a68353b91013c7d2c1e94a1b57794ae27d13d2df2b9922e44625a8d3a6350b65b89c8b9d663616cb3719575961ab9e1ae4e98af5e943adb9aa4e8a9e3ae66b9d3fa66b5e9ab5cb571e75ae5e3e35d8d0b84b83aec924bd0482584ec60970b912e1247f9151d7092bfe8e9d0d8b (by decide +kernel)) (k 6 8 14 0x2f327048d7aaf76d29be7a799339d58f06c945b9ea5b9e927ce34a68b77b5d3f88eba9ad4ca84c4fc494cdf76751af5c2689c0b703b40b89cefbcbab53d395fad1b8e86a37e8d96e3561344e34d084b44fe35868b611e56c345b09e4b5cc9713a1302ec7237ae94af42a5d383ebe528beedbd66b3d4de9ae4efe4a53a98d3ba74accaef594a01d0bdad1ae564768d08f4b6566e35c6838caf460ea945f76deb2cc1af4655b2ae4768d1d196df825b174b353b4c8a3314a65fca3094c4e05d0eb274fafd95e081a7b942566df759dc86ede9c244f1f3c88c69ee636e508126cceb9c2b93bf2f3a213e9c2b93bd798d31a42c768d09d8bf4f1e4985b9c2fb5fa71ba514bc9f4b24aee94cac4605d8eeb (by decide +kernel))) (s 97 (s 127 (s 143 (k 6 8 13 0x236c2c930b5db0094958b3051bcafca4465ca88b8dd0785ff3a9b3922f2bc2a5e54c2db2a9c671b52bdac738953e1e13bdb87e5edb7281dfb29595ed629152e0eef2bd2e16835e6c36b3c359b71fdaf0b7394de6c26b9cf12b2bb8da541e17fce3395f092b09c670809431cae95bcdece17837aac90257a4de6f670bf4f525724e32cdd2f9e7e4e199a48ff4ed6f78a76f1ad0428b278630ca0aced675c7371b94794ae72fc025061af78d2570cc77ae47e43431de9d71cd29ce5a6d9078d347855b5ae7294db6e72effedc7907a9a3cb9be4e4b0b15a84527a4d72b90e659d5a19c93d9ce6843ae94b9a53d98cd0e4b39cbd6de80798b32cd2e374a29792ee699039ca4683c5ae9249f275c4a65724c56e375f4a073c49b0112995e389bec8e84e4623 (by decide +kernel)) (s 136 (k 6 7 9 0xccacd85c2f49c4dc3ce90b87e93a674b0b6148615a1e0492ed3b136e88a0c69a561f03448e65e4f89b95e1e74a1ee786e652f595ecc90c6ac99a63bc2454926d81c988c69ce5731cf95e8478cc4b (by decide +kernel)) (s 122 (k 6 8 14 0xcc9d72561bc59475bade2ccd33348565674ec9ee40e89b2fb7a50ebe56959ad3ae84e17287275c6f66b5727452684edf71352bc904f84d294f878935a94ce9fe42fb2e4abdd73c5a566b4d6a934267595ef738cdc85256847a759ac91fd29ae669f24099a766f17b95e695d64570f4a716bc3ac938792b31cb3bcc324f6a5f0b8cf0b22c2b21aa717aaa81e276b07c933a5287c9a39703294c3ceb8e6e9d9bc993fab3ae19c245e93acb247f4a629e38917274d73a4161d7b5d297106bcc69bcd73c2f5ca1219db7dcbd50eb37df818ad2c7386153acee773032b78d86639fe60553dac6b (by decide +kernel)) (k 6 8 13 0x12ddbc969d605f96bba17b0f02e9474f592d2bfbd0ef153afc30b0aca9ae54994464b52b5e66b4dd953bee549a57b9c2e87d9ecc93c6e384b4efdc915b7c2c0b8ae910e2592f66af73ceb150260f7498ad792d07859530ad72345bfb263b371f4a3d7b5e64e992a44ad06bce1dbf72b594fc69512929c4dc2e938788e8643a55c9d3a55c9d3b7dee4eadb873a524ede27ae4e986ede99a57274c33b7a504b89a758d325e92508f4f9247a50a994d4a12d027b58d64a8d1c69897154a7276f4a3d674f7234dce178df82235c8b3ae468e42be4c7361bb788d0835b3335b085f84c032488c4251bca799844ba481ce9f646bdac930a243a01b26149febcf8b8e253854bc550057494a3ad72347460d789ef1a22c09e16791a110aad684e4c1db38caccbcd062321d73 (by decide +kernel))))) (k 6 8 14 0x12953a50b91a43f4bd0e90950974b94e22bc2985f27d365f4e1ce570f26fb3772c86a3514a84605a274f49d70bf086174a7b50b157e71c29c2ccf15ae2a741a33321b9774c1b9bc5d7705ebed339a279d0920743cebd1d242bf299cf6ad685b9759b2a9a6711817b5856736a92a2385ba5e4173bdb85c4f4d2e579d63b42b350a21877ccfa9d324a1f0b42ba8ab3add3993a50d3acab0cd51de858d324cd02966bf7bae7590dcb6c8d0a85215e469724697069956e35ca11d385b5cfcd175da94c93859563b54bbd3090b3ae46fe4409674248561723529ae708cbe7b572a58cc7767590f475b4eb1caf845cc533b7eb6fd1e15974925a6fb4f9534eb275c6dc28dae32e6dcee6e9dc0d254eba54a641174f231181683 (by decide +kernel))) (s 101 (k 6 8 12 0x324482942ee333d46e9ee4d7b8418b75c986bdc3a652604b7123aaef3f433d0b82b5f8b89184d6bc93f4ccbc4c35e8312f8b05055273451a15ae54ee12b13c36b714b6502426434551ae05b9032f4727171b738b4611c8f3c2e16b73238578d5f2764b89065e32773e65b990dcb5cb676b7a1cb9e8e8eab13ff3a2af71f0d0bf8f35a6cd1c3dc68f1427480f4be67407372d9440ef5b98164341af309a135cb750a72e26e68a650a0c268d79188c53a7c377254c9d00a4cb061dac2f21b7309a35c8e3b50613426e931af2311893857ce96473173509a789c8edcc0b3533d037113209486a3b9b8435c21e64f8482d46db7e8c62371b27abdb3f5ccfe2cb98ed54fd6a922c00265bae5f15cf2f4e474371913 (by decide +kernel)) (k 6 8 12 0x193bf0fe9dbcd304c3244f595ee976a08e7824ef3267cef204a340f1666b753637ae47f985b842545cc9f281eddf53638af7b6a6bd3e2deb419ad0efb46b5b2830ef85e2a5e9539ed2252ceb4c8f750831192870c84dd0067dace8337688bc40f1226688478973b5461683b18241205b26cfcce46997d93b5e26ebe337220cd2c9c6e45633e66b488e4073bd4185a70b336e643f4d37821ad3ee834c9caed0e439b466f6364b2599b7321af314cd048eb8b0f7dd94b8754addec60fcaf6c92bdbbd86aeabcc8f7e4dae726ee4bbd2e6b74b85e7494ddee9d28539172e5e898cd83a708f6cd31e7a9d25cd5260ff69a576321e2a2d3a6e05457b9df04fe3e468b36ad72a1738c726d790ccb419b3 (by decide +kernel)))))))) (s 120 (s 109 (s 103 (k 6 8 13 0x1cd46eb7f831ac305f0bb58fe02b078780a62cc521783057afbef04f1bac129973f0db25c061e67780b5810dc982f8a48562cec6290bcc6a0d182fe375800ad1012d53d999b34da0712e14d863cc130076c4d00d7ad321aed32fb90b8b4166e91ee0117d264e4d1609a972912cd9ae7574f4453ec35eccc6b750bc11ee0a97e912cd9d6d1ef670125cb34c9b097eaaab25d8efbda779da5b207f39b3167d598c14a694d6182cb3d2d133837361575b41bc677bea952b97cd86ccd335b44704e8b (by decide +kernel)) (s 118 (k 6 6 10 0x6b74aa338edabc799cd1ef470e63b66f046fbfdda8779bc799266f75a1c11ddf03d57aedb5e93983b33f270b0b35e8e1647435670a6772c3267114016a7775b437ae8b (by decide +kernel)) (s 128 (k 6 8 13 0x433784d33c287a19a7cb0ad55e9769650f0c96529f8c69d2509a3bac86917975ec3554c36d94222deb4184d33de4cf34004699c782cf1a0d7377a130cc27cd2887ad615b97290a1541acd85d2fa585f8c321932fce82d7c0f301a25cbf1e36890078d4bf4f254b0db8da93ecd48070a0c82fae0a966acccd487a598cd9ba85e0c21b8b9c994d44f8cdbff311b45fce641575d5fa528098fced982f3820cccb59a35faf5a1abae4b7cb975cf0db3d7eb3ebc6eb05aedc22ed5a727fd33309a27422a116f5d8cc6a10cff5225aca698dc6d94d4a7b3bc85fa794d2af79b30c7894a71d193bf128cce322108969537bd810ccc8b7ae8b (by decide +kernel)) (s 138 (s 107 (k 6 7 12 0x14cae9328585a66cbf4c333da1464f4fcf54c68b479445af0c33fd3a7fab32c6f5c93c4ad7faf89be67c424599b1deab3b7f1dd4c7758d7c9e386db25ac46c9cf8c37ce2618ccecef5b4db3fa68e239a318d3 (by decide +kernel)) (s 127 (k 6 7 11 0x79ac744f8e1f0d78b172ab14eab21791aabc85cec2b5cba982385f8bb72e1b699d0d1432b575dacb7b5367d465b642a19056ac0ce0d921944fc635c960b45d2957c3079052786d90cddb32129c150deb (by decide +kernel)) (k 6 8 13 0x52494c353ac80c8690dc2d15a9c247918730568131aaad18c5daa8726b09a945cf8e99e8f9309aae400848f3074e34d064be13bb915476f9e6b42c946fbadd4868d109ac79a2587d12dca06d52d6b6ca0f4f399bce6b93aa551e6006988d050ef2ce92c782bfda2db521f9391d0e134c008473439ea8df75c0d59aa4688754dd771a6371b079263bd0f3f5a35eb3a383cedd5f18d792eeb1ad168285faa57f1006bdd68358f35245c8d63cc4696780b353d730c9acc68358faa0c040998d2835dc680426430adcb5cf8a0aa031ef9972f6b6a631e073b53380da9c6d6ae018e4a00c64b97e141e3680fc6a59a70f00859b3 (by decide +kernel)))) (s 148 (k 6 8 13 0x548b2e8c00ccbd5260fa2eebd2632a66ac046e5eb798bade90b1db57970d9e3b3aab93df0857190a7eb45aa98366a5aa977614952baa22a609518c73e0c42529a17438cb08e08d7aba42dc69b10f3190d1aee79b3c6a790d56e23840ea4e3446e34cb465742e87997ab5ae749a3b1d59d26af0be9375fa403d68590d25d69f5275e9424d5ef545cc33382f1d8c6bf50ee4a0b94d0f6cb1e0847492a0d5258f4352d59c4d72cb254000a85ca5c680cc7994ae87f0d52235ef4a799dbc19bab338e60f8e193e0bb1fa64e670be0933e336643 (by decide +kernel)) (s 83 (k 6 8 13 0x23340a245cd296881f326c52cc7abdddcf362160e9e368063f8366085743054f2c88d5b8227424726a4fac8551755d542fd5998d381b9775aa40ed901750c82566a98eea91ef25d098882ae6b340e59caeb20299f8d55142ff1b59a41607c4d523cfe6cf0a91b48fa670cd0bb1aa6cf8a7ae532ae0a47c6d42e080321a2af5e57673cfae5e45fa91f94c02972b6780cad1af5757fb0566e45a139aa2cf26dc730c5c8563cf46b1dea8bba42e5b6ffbd790dfad1ab39ac36ef094148bf195aab02e00d4b34d1e1921a9cd5988db367a50b6aa6898f2cfca14a17221e4108eb9a0dfa20dbe7e9a26c75668b1c46900ac5476eb38dba5d09e55d7e9cae579721cdeb42d33b78706bfd02a559fd49454a5333a27e3b1a93 (by decide +kernel)) (k 6 7 12 0x3326c050b450bcd5ebb1eac30031d0a87f9355503c1487aec60a9ed358f05233660ab407dbe40562cc33091a05775827af04a9346b2dd4b06861598cc69e50b2ca1410076b024e6459baf13ea94deb2a7e9861910db2866d6a97e6897a22fd28494d09c650bd0fd7d6cb52e6a8b (by decide +kernel)))))))) (s 121 (s 95 (k 6 8 16 0x16ad4a75bed7de4ddaef8d309bcdd69c0d902cd1aefa4558598cd568b2c32da84c16c67cf13e7c4b33da552e6999ee39d64d62c31e0e269777ccb3d3d73678ee84666292af56b8cdc145a02cbbcc73d2da69960719831ccab31bac294c13f7e0b2fc62582d04c8e5529f289ec1f304df9f2813c7ab4b626cd333d2fc425ca4350ab31f0eb32be06992fc97b43c9cac5570e2654c6ccc12f366849cbf1e0c1209b2e0f599660b4abc4d211cb3e635d668f05b1d2540968b540d6eaea3598eb327a3deb55a651566984fd7ab1d97192a9a31e0c0b89bc0d2674c8b7d2cac699a60fa76a47794ad157829765a66c59ed49a255af2331fd60b45c028419a52b96616c2d52605d9ecb42643 (by decide +kernel)) (s 91 (k 6 7 11 0xfcb9c52096ab5ae495dadb39a8732e6e35e7ca2903896eb50bf2c569535c47297371f977920f3609a4e72174ecf430c8a4d5581dc4633644cd8e7632499731b568ae2e8ca55c429cc3574391a891ed7b8d4e3c7afd3e9a2644c34198c666136bfd345e69c8d9230da17bfc277dd76f8a9b84cc99734559e0c0b (by decide +kernel)) (s 103 (k 6 8 14 0x273e2330372bd596e63518664566ef69a95ad75b60e79839f3bbc7835d8d324b3a9799792b3351cd369a340cd18c18d349be99066b1afc604f54f29c33829f332517d9ebe560945f960a1c2db978256b450e635e337b03ee0a1c5a327d5c0c14b264cf3e180cd51d8cb2470e60588c12135cea305051182a13a2dd52b182b47b0e06a133265cdb3206ab69031a25c5bc68c033ace9e7ca3c92bcdc6c0f576884d39e52b71a238c884646a4c0b51c0d15d55661b48a6f25acc427a5eae5eadd987ce8bac8e4f9d67c554e634b84807302d86d5be76842dfabaa04c418c527dfd2358a6540f1198c19c2a4852b6bf540809ea60b8ab306b11ea50b982e7e385aff4a934ad4ab7119714783 (by decide +kernel)) (s 107 (k 6 8 14 0x2693fcce392a4d75aed619a85cb37a020d538d5bd6a954b37d2d5255c1256c10ab0b04950fec66975994ad6bcb923467c3ac88254a2d22a334ddea0c62b67bdeb5cb20c744f4b5ca245c87bd99a25e9186220ccc655897090d83bd33341b04d580b5597fbab8489e959aef04ec7bb48693ef954bc0c968842573d55664b59bc37ce2977d6419956ca84ac8336100c904f4635a3adf0faab5871f325d0999f591aac8de7cf54cf830675b5b259b666fb149f386e458771b071cd12b3e9c32665c88cf2d67e6b151bc466361c2ea676daa42a6e3256bcb92742f3595b0d9ce56db549835489cccf0e62351be4546a6b04c8426f99a759b3df265be52992a132f91a56b9a491720abd0d76da996c3529b0db2d7237c908bc47925e46237ac0b (by decide +kernel)) (k 6 6 8 0x7660501224af3d343da723682225f02cd02cd0ae635f8f9205dcb25a226b94390371a059ab1f0f454fe1c69575230c0ba1c254bf9cc1a78775ab3 (by decide +kernel)))))) (s 115 (s 97 (k 6 8 14 0xa9a945a1bc8f047337c56089331f250fdbc6ff19e46f93e03a4aa9262723cf2b22674cf2d9cbc899d7f05952d1ee68f553a650d68dc76f9d4b52734dd4a8cb191ae12ae74e064b773493a40e7325bd3024d6893ae09cbfc68dc94e9e30b22695c2e4f134e3564f659a9211361bd7917ee63cc542bea91e624f1ac078a4d75b17cd66325bb5f57464b66939c90d745d27c188bc4908a870c6051ad38c4681761bd59d30cc28454d28cc2cead3dcb314b8a93ec2c48e069c21922ce88cfd38461f4afd2941e635c0c46e3666cb1e9a237ce599b298c1c1c95d3ecf000fc98d7dce172cd4b70945ba5c4336db2403f4cd74222e0893a724d546ff5e1cf3b1a3eb85aaa939a1bcb31b66b33ea8dfe31268b6db4c4ff9adc6e95294c110b74da7e6be1acd4187d566674f4743 (by decide +kernel)) (s 85 (s 137 (k 6 8 14 0x6e44884a48b706d35b37cc85ac5752f05bec12af27d0dfea63860aeb0169e98ed63a910cc72a0c49ca701d3d1dabad7129e996d051a2cd99345478a4b0f058d8ce1361b94d4859fc074e07636da01570b4da9b708b3674c11e42c936da018624cd9a64768932da8cf8f29f2e2ff152cfb563471fab90b3e74e47aad35c98db1af8b5a9860a612b6da74522136d9af893ce14a516db4ab851b6e3215af29318db1a735ba5abe10861c168a9d030b563f8be7d474b1fc1b31e69b7c71fd47345b90e9b8dc2ea471c8c0b (by decide +kernel)) (s 73 (k 6 6 10 0xb259f5f5cad4829e8cd9ea8a960582a78174abbd82d7a9fa3183c780788c39aad6c9b7e6639012cc14e8358aa8419b45bc920e74dab25a04d4b011c1763 (by decide +kernel)) (k 6 8 13 0x16ba90ef39d563f802d4b1e62973e2d1a02d4629102953f120788d86ab4e9d166a05a79cd500789c39a2a4447b816a5ee69b81eb99ad49c681ea0e823a2cb6c5ef4048d60902e092e70b870a08c0bee62cc1a25285aa7a931bcc6a1f4474e19be10e634588e2b09a1366b25aa5966164b8d0f38261ac145162302c15af044a55c00138cbd755c2e0f0475f932c4e401ac460b1902f07823a7c11b4ff658635a93b1c96881f48ce8a8cb2358340b13a1709eee1492224270688c0b52ed456bd7fe08c089445db2000bf72d489a32c4e49635b29272bdbc7919520882ef32302f73cdd1ca03dabdcf568daa931ae0763e491f94d42b2452bee5ccf3d7c159ce9b2911494745a33 (by decide +kernel)))) (k 6 8 13 0xacdd39d384b8d66a274703cc0bd4a9d288bf645b927950849d578b9f946b8ae2c92a74221cd6ab0c407946f34cf320079c099af1c0a130dc4992c161600b99af1e1be9e4ad44b95b86f95aa9730b35da0217006a4fd7533580d38384a4c86a59ac5ee14e23706ca04a72188d7307bd2d4864bcae3b5c3dc10fc98d70da3c25c37e2619c36caae0dc6d96c89341a2e9462161b44b96446018643d18a950b9791e6e46cbd7b7c24f87a8ede3946db3b5dff46b88c872325225395709ac71270dd9454868a4ff51e082f54484f879a2a9d5479c8c0ba1853 (by decide +kernel)))) (s 107 (s 85 (k 6 8 13 0x12a17e4e51d315022122b49a6ffca55bc590d3668ecbeca1208894046693cd9d19ee4d2e33488ec9ab8a7cc25cb212eb3678ae89e966b5d26006793aebdcd489d96ab68591c66bb94269e86232ac368a493c5c9d786cd165ae64bd4d7a6ac4fbca577bf864b50be52a48b1ac9274ec6791bc54e98aa0db3f5483a644c46859248be1fb919ba559acde1172a73a6568ceb2a42ef193c91f846181392deac6a952ea94ac88e3acc149f6af5ee7737cf56bd76db633af59e669f24e4b09b67c977ac8988dd285ce8c348f93c39099592684ce82385ac365914c387471d0c0b (by decide +kernel)) (s 97 (k 6 8 14 0x1d274714dfe99714a70d2f2a64aa75264a55de6929534671504c928c122582ecc527e90bc4982d661d32cd31490c22ca4275ccf334caf8475e46e11e42f9a253e1ae56f25c3cc6978d3e4912e6698d685e2394a2df34dd2856705ae93180c76a1e5585856bcc87be9dbd288cdd274cac169559f858119274dca538bdce1695913844b9d2112e74da7092bfd3a59a9119934dc7095410074386b237c1325b1789199d7725aeb7288b1bd0b226e45f30d82faaccc6bf4d977be44ad708f4d7a49748cc634e8623 (by decide +kernel)) (k 6 7 10 0x22db0e24e2986182787d73acbd7d060ab8ad96abccedf67e2ccd9cc79933c57834619e94a7e9429cd97a9665010e322d125a0789c8bb542d2ac91333867596bd299bee7247de5299beb3f17e992e889724e9e200b09a25c56592966625b0d1381644ecb05b412f3481ed58871c8deb (by decide +kernel)))) (s 103 (s 125 (k 6 8 13 0x35a640a4344f33b3c590451e6a5ea45264c818c5249ee75b749a8da6e5e07be4c01066fbf178cc9c28f7dcb5608136cc176cd9ec331c2140615aad10c39c17c00d2b21d8f131898ee6ab634530158b365f199dcdf3d4a1e79ed64b528d6a962ae14625c29942a823db2d94f3c7c717b9506b7c77cc583cf114a0e14c7d9da3392768785cfc70bb7ecde2126d9dab2ea6ed18e0980f07cbb7c11b257e97a6006c891e407b4d574b80427a3dc8a8e76ba1006b5f8e4890018c09fa4c2aed70c134ad541319e654c7cb04ecb0aeeb (by decide +kernel)) (k 6 8 13 0xd6a2a51a973148aeeddad6b16e49218f38546f0a5df8bc180d0b9ad0eeaa8a143dd860312db397f0456bd860752e121b43b8f735a549201a13952e2519c14c00c4b45bd921a9665b25768f702f5cc56f56c924f8fb37fbc192daee3dc00171cd66dbd264b05131e7cb45c7bed32a6491e4f3eb120ac16d9e17811284221539c095f8e064376f69ba5ee5af4a027646b80430da3cdcb89a6d4a5c96a1009ee452e7467b960608695b6d46e1b47804c460599763 (by decide +kernel))) (s 119 (k 6 8 12 0x19b09748033ae5b32199f8ec6b96679dcb21af74da07824a808d6df2b6b562bb4c9017ce49e0c530b5fe712e13a755af307d6482a87950a7c6d58962ad7d043ce98ad1606d6a26d3a74302ccb055500aab49a6956705a9431e6e951e2df592ea1ab32c8683bce9e9b74fe6754798601da82dccb04192683bc8f7c04986627a2787c5c2592038513d0bf5e3d3203866e9d3b5321853 (by decide +kernel)) (s 125 (k 6 8 12 0x3d31dc9fe09704ff41d1e131cf49111507e928da7cae442afd244f1b8e69aafa98d57094ba25cba248b24f8f2bb3fa64e57cae56e59d304c11049813354a650ee04694551b9d96ebd1a0c29824784eb891cf01759ad777201e354a1c668b791fe70e7ccd76a12b41e7245cf1791b5c31c8d38612a5e012eeb6c89702353da3ccd6d761df0b4ce1095de39c2120e7a33c87701dad13db3e7da3a6c901b7a0c72b4ec643b2c2b (by decide +kernel)) (s 127 (s 122 (k 6 7 12 0x218ef2435802752f6dd526178985f95db6665783603d12f79a94a4f2acb3a7099ae394a05767f0e16a5e4924f33a49d2ab81a294f5acd0250d16cf2405643153cb9e15d674e151cc73e74230d3ced78403ace975264b61b8e407c9ca9e6458131ac73578171bda6e9c4688d27dbd7a4fb325f2e55773af1c81838409d0b33c9185813a18d3 (by decide +kernel)) (k 6 8 13 0x15275f82a5c7d9d2e1444a12389aab412bfd0dc6ca74c1e1c1324c9129d2415712dce5ff5c4d1ee024b0acd6380405a3deb2e4229188d9367a5644c8fa89d2499ed66012c923a190f7395dc8391e21305bc30bcb335de9ca8cc492b153ae55e00908d92f7ce6e37de25a4d52cc9cc1381a9325a210837c28e10f323b648f1a66674c09f24ce17c73ae7e9fa80a5c96965c62335cbc96c0c468906bebe512e73f7e08e6159ad77aa3ae0d66afdaae6358139cce409b8e5b3c4b4ade6ee64fb4667e9daf1cf7204e87e3 (by decide +kernel))) (k 6 7 11 0xd28a830f7ae87a942e1e9422eb85918797046976582dd215d268b1491a25c6c8dcbb6d82c76cd722d466aa72e6eb5e82a9c151a46539e964344b8658ed538a479a0e32808ed923e234f0bc537580542c95369bd391d0dc7bb4944a466a6aa313b8f8b (by decide +kernel)))))))))) (s 96 (s 121 (s 143 (s 95 (k 6 6 10 0xa89cd335a11f225826cf1acc44d154259ecb7afd7d7b9eae96891f888fa42763d533813acfd59eb294d047321a334670226d9a7eec99a31ce4f9d9783 (by decide +kernel)) (s 91 (k 6 6 15 0x62d23c77c5af58269aa776cd3062334c4d2aca5272e774adc7cbe39552677cada426699af95868b1dd5847b314e2325abc2a5602c8da885caa377398dab19bea57c97c1973 (by decide +kernel)) (k 6 8 15 0x3cd420e26d61be5f2f521e4ab42c450c96d9e85e69c08952e4ae5621850eb20b0711d8c12093e62c23f9646b7cd2db388cc4b364d9e6a6be4c470cd6c108d590c52e2b3390208ec62ae79abcade233199314c910bea81305ae384b252b9ab2dd4a9d66b31c245049c97009a2d0ef6588f0715b250840711fad08bdc544f3424e05649c2ca65d9c69cacd1276c231c6b58e6cf5be2f4272cdf2cb3cf15769108e49f666b24b9d96798cd13c93b1e0d18e4d6a88d67cbf593e5525e8d78e6e26b0212598e506c777134e573997dcdfac388411baab238842e7031aeeb8dbf79509f8a859aa520bc271549a0db3fc3e529d66feb84d66b3e1359bc6794a655a1375c5308ccf339fad29cd7c9b3eb372896834cb8d7394a623a2c92f992e231a3542f79fbc4253a2deb (by decide +kernel)))) (s 118 (k 6 8 12 0x272bca5a95e2060ed73ca521743bbcd320dbb13044f5a10df2d40256f81e2496bccb98cd9c2c789e096996ed4672ae86334b240c889f39a6895013956ac6bf4997852f02717e91bcc15769a104ed32bacfd245e79938208f07158244f8783b8db5a97dd7b1af3f5209deeb87775a496bf2f67982fa42ad7af08774ec743548ed0ef55c8d8bf07e5de4cf0a5f834209ac59df290bd76b9574336683 (by decide +kernel)) (s 103 (s 134 (k 6 7 12 0x4b57ba2d0add6162ed255dab0316ac0c0ceefb72baccf3f47df4b7cade2ad7b0da698c544664e8bbc8cda2c86803004c6bc5ca66124c62313695262016e91568c54c25765813072ab9cbcf9c6d52f6ae431acfcf7a3139502743 (by decide +kernel)) (s 130 (k 6 7 12 0x1d673d9d64102beb12b676a57f874e03c519ff78495fd19f5bad526bced72f5a3ee4115e81c526adcf36c523167931a7f5a5b7b9bedf66a40e655d0e569510d5e6144b45254c4c0517490e0d7e9227e0edc7d64bdd927ce4524f070371ae3599b8d8260c17a2f04e466807562745e0f1b16ada3e93ecd60132afcb (by decide +kernel)) (k 6 8 15 0xaa5c923592de0ac41b05d06b9361d0c96f130d7241302fe5a9eeb02f29584d0ada93b616bf4b81a4305726294a33f872653f49adfaf1d1f746b6bb51fe5a5da439a9312ecb4dafb46ba57f76025957399ced79df29925cd93d9daf3ba6dcad3697382cd22df801731ca7fbcd30e27d979953d89782541860395156bcf8a7fe67925bfcd8f2a726abc4554cc52542ba38bc19b72482e8fcec5f7ae573fcf28c6ade3565b0d226bd87db48f2e655d1609a2c015e26de9ba0d0a726fb728af052e3167dfa6993a2c5229a2d76c97b2f07e5e2f816ee3647f7de74abca94b17fbf125597395be4a8a58b3e72a7c95bcdb5789726c3a182973ce0a5582ede29326c5aa8cdc0c59b34514f9156a4b2d79a13 (by decide +kernel)))) (s 128 (k 6 8 15 0x276e9def1ab3f24027714b976b53975e8f63418e40ed94a615966ce8b78f3163d245aad463c184df25da47d8c8615d97aa67d533f9617b91ac00a7510f5d8d89ae426a11518e1626495271ed7a1e5483366291bd76a3b5dd629663ab0076be1c8df6baf133185737dacca2697852a039511d2d93a1760218b22dd5ef96eebc4a5e6999d9e2a23078f2a1085a53f4aedf4fd794d73f5799657335ab96674446696a4c950b1149d3d8a6b71aa3800d06b11a8681e19566371ad7a30c426abb5e5c1480d8649b1ba3c39ab1d4b97039f16d9b4ec934a08d669572994e53151e2137db942af06e9ed234c6847f5f8e8b (by decide +kernel)) (k 6 8 14 0x10d21a2350b9779542f35f4d5c8e8b05baba5c255c2fcc085b162be54b4251608615d6d2c9f37af59aee9401ab659befb2e5fe559d6511af77ab3d5524c8734706d9fad7284e8bd1be5f3f7a125bc0d1d67039615aaa9eb9a3d8b367f9d573f4762ef048cd43e6beb4745c25574e85ef99b3fcbcddab19f741a94cc69f731d648615a331acb2d48e1a55b80ca95374151dd8b34dad13d1dc989a3678ee83750409d93ad9e39856434438ac72474760d899b3e38002b1af0b (by decide +kernel)))))) (s 115 (s 97 (s 72 (k 6 6 9 0x89b134d2a404318939ce1f39a2127395e45eab60093552202c59aac9311ea682f0323542c67b501111311a350716f2b24c46e3 (by decide +kernel)) (s 107 (k 6 5 6 0x23791273e752e9325f82e56f3034d0b748b24823 (by decide +kernel)) (k 6 8 15 0x253398e72945899ce928ce5234e9295b8e737dc69e31da41989ebea2db4af86c34c42bc6a45e8a93506bad0d65ce1611a6e4c76dd71dbd5f0d56b9f8116cb2346b8dfe344b9cf6c5634633da34a3f0cb360315f510b5a2b7992d3456f1a68a2d91183a3634669444c1681e7949927672571a3a18ed4ee8e174971af31de925ced44261a238181774c5691047ab810959ed61a65a024db2a04db3c1618c69f56cab5c6867ecc9228f205c42538ccb440eab6838d6b967499e40cbd0fec8d7e0d4d56adee3eca935166a9256b44daa434d56b9d6b018ed4aa480c4635ed639239ed1afd44230178e35bd05d32cacda1a1ebc451a11e8fb237a28c4a71c0de3a235896fab55ec8df0a6049a1708975e6591bc46696af4930d0711c2bcdc634eab (by decide +kernel)))) (s 85 (s 137 (k 6 8 16 0x5f06346f8a31ee4c30d42f86cb75c6bc539319a37fa85349a8dd328495c93ecb4d94dd352d87b931a04126e5d5549d2746a663dce5e4b1c62f5274ca685cf39c9ed31c250b23ad32811268534da85e1ab72703daef2c4f5b8fe287b5207e4c14888f25c66b932c91f998a99723cb3b5a4992f036ac6ac7ea21847136e57a38a0196606e8c0869b94da24d426d1ae639e6e950e96aee4d8705ca532c7112912604434c886be2b2c9b1cba4d020a6e305c0d7037d40bf3ca4f691f6b7183b7f811c931e68da893f5e1de48f538f1c789bfd75d0f3a6993cb536cb8c42af042fd4e981723 (by decide +kernel)) (s 73 (k 6 7 11 0x920a10135381a04a5fa89e12a5857848d68a2a5817dce33004e15e12bced4782702c39a307040bc2d4608d7992489cce53b4891674baf5b6b6dd32264fd02dab054a25c8a56d7044989a61b5e6497a23058172ced7ead569964e98d763 (by decide +kernel)) (k 6 8 13 0xe5a34c44f77b4bab91a35a3eb77b83c803ee9fac1d3323ba01fa9d2dab2c8cd5e68dc683f57b91cfc1e43563563dc89d280e85399cd1396f391bdf73d489f4b49a270e6d93a2235d8d26b640b1bda9ba723b324446a74ec68cf999672f0582c213c96379292fc0f20b364b5b5d111ba169b445a8d68da89d19b8d470351b89228153c4581ac79df345cea7d48710be9ad488d76381b2dd26a31abdc8171ac9483ed4bc1af034b235d8e06c5659b01f664815c12518830179a0d66354f4519636af6bc606fa8179a0172cfd4e82ae146d5c8fb2e5dcf14fb4082249ba556a31c6d58e40b8264f0280231ac798b3 (by decide +kernel)))) (s 101 (k 6 8 13 0x62e90e6ca8a3dcc093a1d2ddbccf1c5bc380345f2f228ee72270ad7ecc5764864581d146a09232f8da54cd5cf144780e11a65ff424e86d4ed5169bff6879f9db2fcc468f04b98e96f1c7825e476bc04bc70862b482f7c3d18e354980d4b49a400e134d799a371549a046bccda969d0c722cea916ad72198d16f9745a8cc5407241571de6e804b5e0f60ccc5ad5200116435188ca3b038e3c65aac46ed6b5d68ce6351dbd6b4a7f9ee231c6f174049d9a0396af87231cb65386f89646b4c946990d0b (by decide +kernel)) (k 6 8 14 0x2f26912e22ab3500a7a345c32de29a00a8e438acd2d78276f72ea0b3b99ee496a926c3477983816ca97e22391dd321b8d71b6fb71b43469936755a0c4689c4689c79a9366f2cb558d7f260aa5a3a1827835f4734cb73eeab4b6a3344ce3c3aee3850dabfa659952277fd03ae48b5209e8675da6f0d1348f3718b31da94247027339289752eab876f6aea4d351b99c7823a3a38b5e99a44e24d171b670b2264391b13 (by decide +kernel))))) (s 109 (s 118 (k 6 7 11 0x24f1e2799cc68044c6e59acafb198135e9bad9043ce72a34cd7bb9af166a4311a35cd6953566a43319ad0af0c131530559aa24399110c063ceb3e7da567af2afe96ff35a4bd7c82ade988db2e57adfb34af42643bac89ca8f7957272ad5ca91f95e7cb395abc3bb67c4504f2bf468309a550b5121da60bdd34e7b34af74c704150f3f498c69da5174855c8c89b66386a45cab36743 (by decide +kernel)) (s 124 (k 6 8 13 0x26172e6cc54182628258ed7494998c4e4ed6cf6a6ccd6cf5cc1826633a69972ef5f0b12e5d8e60499e76b99f5b82546a1de0bc2c89c259a0f200611a449bae1e2482ec643ccf951d32d368e4482c581f260f54ec62cc726522f217de647a5b3393b41790ca8c775c39544aaea56ab8d733da910f301913048b8550ed41338576312db2c7ea0a0581d9d1682c01205a03b4ba7eb82dc9de58ef5e090b82c10062079d0e2b (by decide +kernel)) (k 6 8 13 0x3644b9173cc13a4d519d8d73979d154498f35dac58bf5aab165156e93ca3391d1684d54e879948522639b17098e7d78c49c4dc2c5639f48cd4bc55be8fe48b7aa0be76b3029e3eb24d1717c9a22acc6258262f3a4a4794485e681274f2b049579a1218c12098afc72a4704c56a404a339522e24c060aa9560d8f0bcc953c8134382ccd564734e178c133891cf0a6935f8443de88ab11813 (by decide +kernel)))) (s 119 (k 6 8 14 0x4305caa0f55703ce2f49ae106697482d9aee3b24660b78b30e9b39aa8d81a98cc982526e0aa62d93c5d1609e6f2764d9e6306158a4cf7de856648e07baaf102970c78be625e0d32cb43aad06bcf152f31639711e182ae163e4bbe609307920da6db2627cd1304cb39a7434afee39ec12493b7f7362dab1664942f45f4f6ca1771a25957cac5f16135d38797bb002f726183165543559afb916265085bfacf3dacd6896d5faee526ed703651e74341996493389ea4d97e71f97b12134cb278b4ca109396994262fc66a87a24afd3b5e6313e96977528ada9fad33fb314d19546a6aa4cd50b01aa8e6981192674af8b71853 (by decide +kernel)) (s 107 (k 6 6 10 0x85e84e444402d0304c09d508006b4706f56346ef55ba5e74b4cfe30fca8df8f1175ba78f10f5d8d0b (by decide +kernel)) (s 127 (k 6 8 15 0x38d9e6138d02c72f7cd72e0962912e0759bb5c26789412d0bc63baf206a56c992f228f0352b9a669461139294059a796e1113f183709280b1e76b70fd08c12d9384950311b8d169bb55cf1c0ddbcf6913debc1043357a66719f1c652a018722df80d6e5685b8db3ea031ae06fd1e6b371b93dcdb6e5c8188c0b026f357bea78993b5f7205af34ae96af72caf3c659f2f77904601623dc81ebde6681e23a1ce515e7592a6501e65ede8a2703dce84221e759ca4be0b1cf12f0726782e1b4c8f037c639b2e95c20980c09c56395a1111cce075ee05c2b (by decide +kernel)) (k 6 8 14 0x2b225dc6b9f85648605c29b274b8734220588dd00535dc68321a978e60807bbc1681f0734d174e076acd7728229ccd13e101e8f7201a6d6d1648e69f968b0c1452e370912d3983a90a72a5004b39a60b56f4e8657dae5deaa45042752d36a2c1e23c2a5b5c7a7433489e76e1e24cc60b454464a24db2473a73b7f285d6829f8826d6d9c05ce5247befd0d0aeb79d36bdcf9e64e0863018138ad14ce0771bc93380da9856e90223a31cdd6c8b6eab2721d65e981724b24ff8a61311b8c2886a14648f53a119f2313059baf66a10add78c57e20e72311bad1a69e47bc8d732cf691f1c2f94278a759127a723a1b8c29913 (by decide +kernel)))))))) (s 126 (s 90 (s 121 (s 143 (k 6 7 13 0xd90ef4b6389b438be96c4ad0fd6399ab5e473a6e74adcc1a0c6691eab3b48b2adc6e5e4b5e9aac83e566caf7ca97d3db3a73e317a4f965f8acdfd6d58cd23e41f0a8b98cda2ebb5ab1be4975f7cc97d3df322b375cc4745a0da3eb3ea99143357a457a69d49f5d8c2b (by decide +kernel)) (k 6 8 17 0x1ea67c8a3c548056fb74657a3c127dc12430afd74f8b42c619c544d17c267c22b1fac37d18e6ebfa4df621ab4f62cba2db39b5fbca917e9b2e8b36614a4c6bf4a7069e9adbb5fab1497da32e169167c41a45655dc01bee4356ab8c908b905ce8f31a94a340173a0837cc861acc058bdacd30a0322d46a8d002ce810c2b12c1345c6f7dafb48397696ef74cc6d67ff3c5b160e16d0dd472a5e09f558c2b06eed745b1b405d3ea81a1e0b6aff3c7264eadb98cdebd4bd8cc6c9722da31b44f06833ae523415d48ae471ae4238f3ddba7b8dd221a8cdbb560af30da57cd2f0d5af3521bed3e6e4e872b47b1be7bd313a3be7e9a20b1e839162936ac96b1e29be7097a62a93b9eb1796c4cf98a7d3b7be4df7e922dd74a32cddd74b2ad66a4a26d5993a2e2b (by decide +kernel))) (s 109 (s 138 (k 6 7 12 0x2d2f5e06b7cacd5cc680dd4d2e5da9d8f17d3e3025168a74b7b1e8b45fcfccb9f54ebb80c1aef0cd0becbd734ade03865268b6e73b6cf9da03f0bb7f95403d310b34c37027d96e7336bbced01e67cffacc9b2b9c2dc274334fd58da98f3 (by decide +kernel)) (k 6 8 13 0x2281108e84265cbb53c4cb782100da85b50060c3743d15cbb5335b57804bd0f4522edb6860b789d9666b4aadb99d6f4fd4b6a96de84c588c522ca21e6935aaec6db68ef5db99d6f376f3260dd2c0884bb76847ab9e6cb045bf2c879b0d37fb0d32cd245fabf33e51635a9309ae7aa81cf6c374279a03d2cf3073586602866cda6c9f06d370ac36d1e4bd6fbfa90e0745fd4798d69b4699bc13d76344ed18dbee45bf06f7cc9f69b6bf351a2dd6b917c3a2d19828ae4d17fbe5e790e62b6b690d2466031e74b411e6dc72e96901a450af16f8bb48725d8da68518946de479fa47715051a9c9c333ca9397aee8b5ab4b69ba4dcde9da4a8074369ac589d3b6d16237f1c24ab62e274b569aedd17dd9992d63f4a12a5caba3b73a2e2b (by decide +kernel))) (k 6 8 15 0xa0de212cd2f5c0ffc896436ef4a99a0e9c39001af335ad7a28900a8665a1cd9c0d55e3d9283148135325f11960c37b24cb1e1b5cb527f90ac084336614c36971c6b5e3cd48d6a5170e807634f29cc7985ca80f430da9b51788398f3cca9679c27952de21da4bd32db551087a4cd68736cb5e959700614e9401b7b1a2b53169752a029325daa464d3259ac944d2f09d2ed590e800cd31cd06927e5bd1d93c7df34b8b0c9834704482b15ae006ac86dcd79c5779bcd572741a21a8b8dde2b5ef79820251fb3637ac1314bee7b6fbb56bb4b8097480d69d0da6af714eb2bba0d5a186da9d261a59d0e5244b46bc4be0dcc128dda90bd4d9c401332e8b (by decide +kernel)))) (s 107 (k 6 8 15 0xf6e9ec98baed83ecb79bedd1b67edee47acdf70dd46cb10809f6926eefa1b6b9a3b105e06a17c4c36a1e1b40b5a7eab4e3971d2ebbdc0bb2f162b49b83982f35d885c166e337da4db3c93c45a6de395a3932e38e89dd68b44fea0bd8bb4d9ae4a8de2bd46be27398cc57d971f33baed5eb22c4685ebcde025ebdcd101275c490bdcb16eb378b37bb71880bbad299a4f6a50eb8b33da75eabf54af2ae75a775b2c5557add6bcda6f1dc09016f391826ea192a6c53c322b0dbbdc015fa41b50b14b162586d43c52c589351ba36cb622586605926cf2e126cf2e4b32bc7369ba2e6c58e64e49b2d52459700b71ae58f16e1b40ec5610b94e179615ec52902dc674ccb (by decide +kernel)) (s 121 (k 6 8 15 0x43653e7c9da9c8b3638cf5719367035b344921b3ea2e62a5cea3ac3277d00ee8b241652d20d5a59b312d07692a2a21e296281a5dc890b89a4435f2dd70d19ae78ebb4b99a48bc5019443f6b12c2bbca1ce8269062519b765b2d3d894fe5852f252cba7e2135c9d93659667cf1bca0c874381b6575b2d17961f73aa5b2c36cb18b6bc1c5709719791f64c34c85411a9f94eb7a04825ab15861e5799535ef5433511b0d5da64cb9a2d3ad068b64370732de2fd537c35d9775c64bb9df7357bf2f97b5b770ac0b (by decide +kernel)) (s 119 (k 6 8 15 0x35a6474a1e4557ea479ad0da4dbccc310b826d78a3b50b4a6e4c26b2e9749a2491d0f66b2c8eaba5e2e899ad3eff5d73558f36526fc10ebc9f176f13dc20cd2d545e2b1661b47b9d73a218a40ea465c28540ee43c23a0d7986da386d0af074a27ca57695e5dc894674031cb921982e45c8b33af29ea12866c4c192e47e20da02868332f962b843724d970a1b4cb49b25d5624362f958fb286716f3648872f172bc41494258e47ba9608be189941a3349a80cb962f4065c589301853 (by decide +kernel)) (s 109 (k 6 8 16 0x254012a2d22f8b33c4a59d6591c8b70ae85835ae7d83a639803c7bf8ae9cfb035a9389b67b4e2c0c6f0a72d1986d03d3036b9ec58938cb9e478ab9f7dbfc8a4eb4a52dc6e3c96b9645e530da61f35a87fc857f9eac8b01e65cf62c4b05a17f11cd11eded9b009e08ce288b21a474a62a17f110148b053759567581339b079728e742b5cf3c9523395b5857a1b0daa2e751d6f4db6bd70a8be8fe48ccd6d30942b90c26c424e56282ad3698ce13d2ed3842afc591315a235ebcb06b98e489499cd2184f32f44795372c4b6e6a91ee2a077bc7b9edd3cd4abbac8982dd9b20ab95a2e897209a0e2a86e3 (by decide +kernel)) (k 6 8 17 0x34e91ebc8a6097ccf10964a890e1691c4fc4c0b6ee3972326d3e5cdce1c652266a05dcb35cbde86ac96e68302e15c829d2d2816d7778a44f6e6159cddbc97a2c0afb7dfe82db287321e40f45ad58dd4be505321b5cf6b7a62912e94c8435eb8110d218536b0270a648e63354e393ae82862925b9407ed775b8c950193335def214f6b25dbc2bb1173a5321cddac0990d62dcc2dd1732adc6038ad799ad11ea94c6bd4eb3502d569ad0e0bce4a90dd2f85aa5e07d605b8d96ef41abb60bc390a1c5763 (by decide +kernel))))))) (s 109 (s 103 (k 6 6 9 0x36404248e8b448600c29d6dedbfdcd5c990d999b74536e1b5cbd0d9bca680536a6ea54a3e328c521b3bc851ed3ef45e2df72035c0c16b93efa1ef3 (by decide +kernel)) (s 138 (k 6 7 13 0x1aeab96668948230270a9dd568a1834d5bfe42f3e78342fabe88eb2cb9f40d3accd28334e53d1d2e576291a168a35e1686adda9a2ab08bc65a925bd58fd3a76e35096d3aa5d9bf8f2b35fe708e78abe1645542c8f114c59ca59b90d8bc1b3dfd2e5e474b228bca72b4e6ff3019b3 (by decide +kernel)) (k 6 8 13 0x13a342bd1b4586d0015cd99650fde39e2b682b3a245155bc9e54e36ff2cf3e53381638dbe19b9b371ae7a1f5b48505678acdcd9fe7f234cb367d195c27eb8dbeab4e36b33367e923f4000e7bcd498d65b4ab96d9af7b82d9a6a719daf5c0265b4b6c974159966ebd111fe3561345c965342c1237d02cef70ad572855d0801b37581bdcd86b72885d168cfd3d96658e1538c7e0da2ca685ce42814ef39ca7459b1c69b3f9e672bcd7d7bcd499d669def0a09aa1a439ed3d20a353f4e91cfa241ab492e956bf49de4b230e6810b35b49219178cad7a2cb6f93412c8e86acf0b8cced138138566353f4fa7f9a97006ce96181b58836b978ab4c8b10859d3 (by decide +kernel)))) (s 121 (s 103 (k 6 6 8 0x6648beb16135cc0657996ab2d58593605e59b3c1366d590cf69141e8f3da4547906e73d475826dc5586f8d769133325ac5d16d5993 (by decide +kernel)) (k 6 8 16 0x355cfc5bd477af30cb50de6cf934319a4798d4bdd746d58325cb9c2454b9e172b48aff75ee3636e57f5e72cc33d1d895be722006cd49d2dcda8cf1c110b860951af2e0ab5e5c6661b4b88589709365f7c583b24d9996194ef1b4a800d9c00cdf3c1826d90785bac83e1d399f3f4d71098aaf25ac47ce4675d16eba752e37fa5af12deb0414acb86dc4f152ae00db9d683c551a828bbf3138cfb2b4d498ac1cb84b66889cbc196da13b5ebd1f618a07495a48c96f72c7acd60dcb3e70ad791ecdd46d56084b6bd3f34034c5649a0d2cf8f76649012a71e808b6afc625e2bd3f7c591aa48be1eab373ca375201373cd835aedc611ff9c6e47813fcb7325acdcd990c2b (by decide +kernel))) (s 115 (k 6 8 14 0x6a77b545f4a29a381fa9a39d683c1c0d02a24662af11ba573993d18a4e322415ad48435b8d8bdb2d524c680b11ba4f6df7dac6fc503c4924f17f3f91668cf156bc92f9f0c09f640856d1e3cbee0b90b31af13d9be7c32e64abdf36c8da02639adb47ed11605c54898ad9ad698ad4651fb5d59d6393211216d7713b13a72b02682f31798d93c6be0934d997b16d7059ed6be0f8bceb1394c5c391d0ccbbbe98d11a58ed3673346e0c314b8802464c80e4b0ccb98b30ce88ae2d26cb71cc170cb73269c0a2a79c328614e53273635f0b68ed7c570a390264bb5a919c2369bb404cd2d5c16658e67bc30968e7cc6a0dab0202230a643 (by decide +kernel)) (k 6 8 12 0x1e923ce8112fd2f5e4e00112c868b5ea4ea348a4e430269b48b853856bd7bd2cb7355af1c1285a03326c9001792d03fd29cdab21af76e715e299fe9aeec523bc9978af52144a5cceac60990f782443119604d56a1745d2c845d0159a5af66e478aef37deb6e0d92d79d5575342f51ad59d5e4e8064341af7048654b8918b0c80e8f4503cb8e983b1fb7ee5cbc33124501b568332c36c506d21c244bb162912ed4d139946456d952ffdd790345b3a549fc72c2b2180c299b3 (by decide +kernel))))))))) (s 114 (s 125 (s 159 (s 97 (s 143 (k 6 6 9 0x25503414c3c74ac2b927111ef35676b59989f3476bab9da04f936c5062cb84298a5409c9687bcc2b (by decide +kernel)) (s 139 (k 6 7 12 0x66742e55992429c2d420646999fc97ae478aa10463b529ad7d922ece8d2e634cc6ecc96dbbd16fccd9e041a624eb3594aeb59d325b4c2ab1b6370fc6d8d79ad2b7bf26c01385a84ceb2501a216b307443 (by decide +kernel)) (k 6 8 14 0x88974419d26451dce84cf6cdea54106d57a51dfd937cfd3b6789d295065bf5bd3a521e8ce68b751a2359b2de2fd414dadd23b483a459853d2c3bb2d10c1cd25fed67cc49dfc0d2e3b2fb9cbcd2e375c3cc7f4ed9d67a9b537d065bf5bd325eb4de6fd44bfbddf25c2de699a3ac7263fa6cb14b2634dd70fb3c87a30ae977ba293724e9ceb4a68a9788dc68514b84cb0b920cd29f58ed06e24d59f246bb8b2a488c32cc13ef0eb4529f679220b9c2d96fbdceb03dae5dbba70af7657adb9a5e99274f4bbdd29431a774f72a7cd1272f9da0c719d286691af6424f575496a57bcc7691e04cebdac9fb37832c88763 (by decide +kernel)))) (s 95 (k 6 8 11 0x1a456c9b814df2f5f4d55adddc3d72386ca1a3b8c168b773d16e373bf8bb3f067cff3f9a1cae7a0da1a93fce1675fe66b55bb9f731fe42ba8fc6cd2b8b4a0fbd0dc64979a4df116e779f3c0e5e22335b5a7c3ae8605ef33db8dccff9d1470678a1301ba7e8722278c5722e7423e4e3355421309af4c59be2569b9644db9ea70f7aee366f4c8802c76893fad2d938dc3be14dfc9faf4683569f5c5857a94fb8b7c67c5d97f952ff953b8d46a873f0b51a1354605a0d82e6144ed525973ac26a9de301743de643 (by decide +kernel)) (s 89 (k 6 7 12 0xa366ba8d75d3db8e326709b3e8d23c12a129c512f37d84de227fe82bdee5b8037ebd3d2be44995d80e76cc5596a535cb73eb6b61b09de1136b11e2d5180588b4af6ec3ade9a8dd1a1dc47a348875b676f9a63955a74db839ba585a6f981b99beebe8c8954c9990d9548a37494934ce6b7770ca94d2b5ca9ecb10ee4311e8dc4899d605ab3 (by decide +kernel)) (k 6 8 13 0x3b6958644bc83316f8b78bbe799e2d16e44c86993ad552c2f79ae508ab44eac7ce9760698adb3c2de2f070b78f95a2cef34332ca6cd1569d0eb7cc25099a60f421d332c8745be49b81fa7bae8d46fde24e2e14bc0fc4bbea7e8469082c99b8c928b0581edcf4113bcb9ef2e7a3f33d4a57de6cad5559084a9dcf650902450282db991372cf2a780dd3fd7234984772c06f1689bae4c33a508e9592d71b35e3f5a538d13a4a41da8b05b0266eae0b9a24148695e162933c1e24d32f354a2b90aa6a4055cae629ef0828d2b02d59853 (by decide +kernel))))) (s 165 (s 143 (s 97 (k 6 7 12 0x14689e02c6956a352bfa25a4eb30e1a81c2bb1bf4e5853a482439fd0334529674531b8db39d604dd769491e765d8d8492f500f6b0bd09c8d0380d9a5832d5cc1265b6bb5b2aa7b095fa7f203ab7e2133adf24de96cb931298ca9a4dee9dcec86e97ef1b529633a683 (by decide +kernel)) (k 6 8 12 0xd3277382628846e68b6839f837522f8a1373fa492a75a6846e6a36ceeba37553e976590e5682e1b8e780d53ab38a6a359646e356959d0ed5d426a1351b8d5660374a2bd960b4d49f130df4164a0742f6b9c4ad46dcc8614c12a159885eacc1a32b5f9dcf43bad71ee73499d963bdbaed7f26295dc2bb1d66cf66411260928e4d4643419a80d0e10c06b9c069ed6ee43b2c2bc48b852cb73a37cf0da54a696a3b5dbe71b8f246c8db239f4a78e3658cceb7a7b9719cd55addf860a4decb075bae6e9a8c86ace26f5ea12f3bf19a614a5eac2aee15a0deb (by decide +kernel))) (s 73 (s 127 (k 6 7 11 0x69016a95c2e900e9e6765c27422067091e496e67ce171a94dcc88e8ccd56a9ef9127a369489a574a035a615d25480fb94afb34324c0ca6b979911a636b0e775f249687784cf3321cf0b9adcb46a52bbcf1cfd9523a799521ef1b4999cc46b0f0b0180d8a2b37203609ced5cb8d7274dc9dd3ec9d71deb974a609d0eb825a6436abb551a57f9c688e4da72352944c67991e64352b12683 (by decide +kernel)) (k 6 8 14 0x3f215c892b793895175b9683c489f922053ba37daa68b469240053a26ca65b2e401d974a74aa7e64366b74b9751a0c39ba74687309ba4c8988d53e97e4e97de20c14a43c8d023a507a4eeb72e4788913764a80efaab79d09993ef540257ba60e2e089d2559853dcd24189456775e3077ccd0ea474582ac3aed9ba9bf55c9cba8dc6a9d9aacdb2b94ac29b8dba91d4d26e755352ab36496014d32acee9e1683d18e486f370a01de9a67e84967e97aaddf55c6e9b3e69b2c30b50034187775c6f092a8e69c6eb8df79baef7b2c3c950be335b8c07a3d1adc8512e4a6147d7a7c2eaa3d1b8c89b2b28928d7480e29bf36530dcb1b3dc0735ba81c5b99ce817ee1441e160b9cd3bcf8759fa7394d6cad3654268006a372c2b (by decide +kernel))) (s 163 (k 6 7 12 0xe519b7de2bd0ac9dfbcc2b7501a17b96837f24cc2f1674029e8d4190f43be9cd42b91339ba741c2ef02b7ac26a00ef69a556e0857ac401cfab2da803bc8ce685fb7d2a0e6f000ede39a2d07d7a3f50a4225c79bb094322c3ad0985f0b2372ef7ae4edd723cd66b9ece5e1c31ae4ebdaff2edf19ac5cbb7ec98f6b0ddd8eeb (by decide +kernel)) (s 53 (k 6 6 9 0x109abe4e634c6933b536110df603439420f06a9cf51c8c2980d16e1973c1264e2bdf3fcb9c9b8241385825438cf9ef30af96fbfe449558270f71b59fc3eabde7a34c6deddef63aadc6093a683 (by decide +kernel)) (k 6 8 15 0x4242fdeee54a3c66e7dc2fb1c26805765d3bd6acc172c3d09f9d1612b11a97f9026af72c46e8dc70956e74d0769dca5f02c75903ae4ef8512ead727798e1a57a304ee506e5dd669d0e469e4b96779f7de617b281f4eaddeb04b4db3f9777db01cf337ddd76f0668cbf65b7ad7594a5676b3ae59ea853d7a384f552a5e1cb19cd665d7da65b97dd6ce87340615b9775821dc1d38712fc2c4849c2ee5df54e590dd5d3bd754e354d56a873c9caeb3a68355ba35eb466349bef745ae7dee693e615b96092ff4ef7ab311af5a35c68339b9417ab03bd0d3e02ace86bd056ca83d1c2494aa12ece470e37a50185649249568372eeb17ddb3 (by decide +kernel)))))) (s 97 (s 91 (k 6 8 12 0x19914a52b3ccf5053442b924c75eacc69ca47ba54ad0a1cd565eee26be5c9ca4b96cec99cdebd298d31260db3ebba5e9d6d3517fdb374cd3d3dacaf7a64e34dc759d9aa4241db35ab3b4e67f234f0b3da35d0935957aa65f7bd329484eae55c94aab666758ed563a54b0f11ab49af554ac6ccce995f7d3b4d9a23de35ccb6090a5a7f4cd6c5285764c86f9262288c2b1aca534ac13434071b52b421d6f7d2e1faa95ebbe60e5207d9c4e92c5674960cb77c0ac723bff2b165cb9c8c0b (by decide +kernel)) (k 6 8 17 0xac81572d978e05bcd9690a2380664b99721a604890ecb026e4934911bb3c4699ed1610d1b381694fd367dee043ae176fd921a2c9f8b4517c9426a6cb0a0b70afa9c24e9f215e8d0a02125eb3075f5fb2b93ac69d8d169b67de70813441204f78b4eb3d5c20ce3689c494b35d9d29bb3ec8519cf6d559ceb66789e230956485dba64ebebf79c26b4df587ac19ab3a1b0b44f71a71a2b345b43458630ac2980d92f54b4a1a03acef59821e8d0a1cd54bd7eac2b3cf77ec9d4ed2e603def994a45a633aeaec605ed65b5106211144f6f9cb91a2d1ee5a387e8920cc2805a2fe46999e17a1073c5b8530af4b (by decide +kernel))) (s 91 (s 73 (k 6 7 11 0x5e64ecba365e4bd3498d7d1f4d94932332604494cc9ec7a6cba8dab9a7aa95d724a8cebc477f73a687405ab3a5faf88f3abe1fa523e4d8fb3d9b9d9a8f778dd2a8c0bde60b77756eea4c91e765b28504a6b01a0b44c14cbd91c9d0d1e785bc65dbb482f65fd244e44ae5344b2f05d769d78cef68930e53342b40744b2e3cec6a02b (by decide +kernel)) (k 6 8 12 0x15b70faa77f5f838b6cea6cf35ce9acd9bc490b54849b4f1bc261257fb7d8125675bd6492afedf896a2e1d3707409c2921a755f268b891d38ffcdf0ef85a741cdf28825f1783d4ededc3afa94bd098c3adb22705b446e634deb0ad17be4953f9d2aac33d47290d9426d7c5896e029a25105a14b7df560b6c78c1f0f592ee9464c0bbc993ca469900956707c9438d32d4c76db22c12dca60ed2b4ca65eb1a785bd3954111b6952d00ee701675ef3 (by decide +kernel))) (s 95 (k 6 8 13 0x5432758a98be76746c6af1e446e665c28a35eb1c81f677becb26669a5e3c59597a6f9e3dab023270b41205bd72386a699d098f1e44d69b309267066e705b8a13223738466de7e01d709d33315c6332a6ad31c98c09a2d33833b1ea448a45951f244925ceda5c67c5f4de18edc656de9a64f0764cfb6e328929a27d3e6ef5f4d1fdc954897a355bb44c892e7fa5c958ec9ba99d4567e827b04c0f68d533a3c54ac764d69d9643 (by decide +kernel)) (s 89 (k 6 7 13 0x9a07be41295f19bb14691024afe400929a8d0495fc846d02d29cd34af53a364673746906f0f4a74335deeedf10a5962ecde734927a36d73676f324d32188c127351549658164cc3365a9de67592499c05669c015cbeae50f3daf11e4d086334998962b04943a68ea8f74a6ecf544b575769e33766aa574acebd1ab3 (by decide +kernel)) (k 6 8 15 0x454561d9e3360b7593dd377887881dc97788e95b2ba729e150c19ae6106e94ba65376b34c7140330b3ade66b644ad3a7d755ba38fa0d5997094af052372bdaa56a3e9a44c669aad3a1d72321d17a95c95ec6681e44ed48f1c9ad2bdb5ee0486334f1d4f0457f4a7891a66902d59c2ddefc46b52a825331a04637c9ad13c0959b0d56ef7a007e8d1a705933d533b2d5eca05bce841669bcde40bde7791a556a391f2dbc913e9f1f0a9ee4edff24471ef365ae0486dc59d032c76c2489a2278cda9a2c26705a8d4bf922411a8cd9dae297993919a40b21853 (by decide +kernel)))))))) (s 121 (s 147 (s 103 (s 137 (k 6 7 10 0x2d7ab82f57e9a0b64fcb32d90d4e48e1d0d63bf36cb1e0ad29cc59daa705b82d63a2d82c2b9ab1fb275d5764e9697a99ad2b0ea66a54a5c2ea79cc59b5754c86d55288d61bf394b1ceaeb8703b53aeaf4afccd69dfc3a516783 (by decide +kernel)) (s 77 (k 6 7 13 0x16837d4a0f13d5c2cbef4276904c0f12ccbbc1883122cea65cc5287820276a2dfab8256c5da50f04a58e56f39a63c48b0ce0cc16a2dd6f040a705da4536bf2bc0b39a2c92e020c466b432ac45b5cc67f304e13f2e2255afd4b5964ab62f140bf91b116a2dbdc9ceb2540249817492ab28188d48eb (by decide +kernel)) (s 149 (k 6 7 10 0x29a80e915870b1e7243658229a194180feaab9cede64bac86980a62386e8868eda5bafabf668a64baa1b65f21392064d8763b5614b65fb2708530cb91c19319b75f96c588d5a1a1501d7a0c96cbe072503a93618cd038d0eb057c85382d4b (by decide +kernel)) (k 6 8 12 0x458e034eb45a8745872a75d5fe5824efc5ebec55f25b574b65d32c4c74c9d640d9d29036ed78d7a5a34ac18b0515b54e8690dc6667a9a843afd58755f9619c263c16f52960c25ea63fea52b5fa94b619b345a98e8a2cc6b32789ea1ef39ea85fbdf999c47d92a7d764a94c21bd5fb321bd7dcfe7365f92fd6cbfd4f3992996ccf8106b0b05c243fb26319ab7dd7e5b170b67ef94937f2e1da7e62479a9361f25b345ee77564b70a2803cb41be60b52c2982825aba561d5c235c20b63a5eae11aef7739b179ba3af5a95b17a59574ce27456fbbcc31614c0b (by decide +kernel))))) (s 143 (k 6 8 12 0x36e1cc3cd92e4158a375c4901ad0982a30592ab3846b62c179b845388dd60f238f72523a8f1e0634553c8d2b226c370f1c25b25ceb4f51f2c062e8226922d56a5355ac497d01043904c0a6f5825151b5e8e2ece86d9ceb7aef37953bd703c6435e2950d7924bb88eadc6a92ca5ec109d59d664fb2c7910d483b14e230a78aeb4478a734b8a046e3064f63f114a84e6233af0683a5253a567191ad8f61b1c32f02c6c34cbc2834b0ce081c2ccdac6382ac870a6137e82c1ac4742eb (by decide +kernel)) (s 83 (k 6 5 8 0x212e70cb9615f9716071962a180722dfaf0a7e91afd50372eeb (by decide +kernel)) (s 118 (k 6 7 11 0x1936983b4841ec5e2234590c4e5e23cfaf6a20d29cf1d1c8219ac1ed5f8dfa116b6bfa020cb1a644eea33e43b5388e0b1826d2c5de45bc2d0a623eae068b60f64abc76853320ed26e20b8658cdeacd48f9ddab22683 (by decide +kernel)) (s 148 (k 6 7 11 0x397caef65a09049d78311b8394ebf2d066348e891d4e8c164a85a96636d5c8472532de66c1409b1614e944227031727d276928403275b1eeb2a05ceb2023418edf3ec6f5bcd7ae015c6691ccbd3aa646adcd943 (by decide +kernel)) (k 6 8 14 0x3ab122d239134a2394a7919edb3a8c46979fda9c11d8e0f55e2d7ef231234c298e6896b8c31b5f07c51014fab0ca9e1962ec165a83307927a623c1a0c73d7a1e406529bd659ea721db6fff3f144756832cd8eeb15a599e70a03ebb0eb0799e14ab80d4bbcbd637aa13789bfde16e5383ae5e854d2b21a5cd8b5c8d763d5bd0cb36076fd2a7aa068311996096bd325416e34e0e092210cb28c1f0761983b5783e5ebcd2acdeb2c8650659b1dd619b177bd19659ba7a2cdd59dcbb4fd2ead2f5da996a5a2a1c0e5996192962321b435278a67dd0650643628215b82c5208c7a96223ebd0703a0f4ceb (by decide +kernel))))))) (s 159 (s 143 (s 77 (k 6 7 13 0x1410afc1602f0d26f5e2c5490d318cf869581054aff75f43eb34cf48d680ceb0cbf054598a7876901856c5e2e11b69dea385b6f4aa342e942903736daf1a14a8a0eb2553857a5f66583c01cd643489f81b76bf0ed6a2d7e283e67585e837cf8ae86634b9ab6de86001a5a1a80acd277e2acdebe5b49b2ea5124e6aeb45a0116d370029519d61950ecd0623 (by decide +kernel)) (k 6 8 15 0xd93db379de85cae950fb6a8db2d413704431210ef51a84718b3f1b4379a0207aa695077eb3ca6e69615828b7f56e22a36bd07892e139321459a8d422816e7ceb38a0c0f0305b98830f8a37a98b3c50edc9ad46b17888f4bf1aa374ba185643a48501089aba5b6dd29bd4619165770bd8fc5254ac89e38a9335c254d2185735b73252ae4cf26b624205eb3549810073b566d7006c71582e545b93e5ac06a4da260088c43147cd1690c2bb5f3df9c1e32891d0c29ea937d5eeea14814e1686a1ee9d66988559400326703c59abaf85edb5bbb12570a3de86b9743a8c47a5d07ae15accf0d8fcc8133bb6d01cd72b43ac85e8b11de17c97ab416f0a67cd0685f0a143e05f35d0cce10f823d2f32840445658b0bc59c0eeb (by decide +kernel))) (s 103 (s 137 (k 6 8 12 0x2d5f55eef02d5e47b21b778cb4b321ba7b2853953e735caddf546715e6e42a8469f36190d3ee75bf3074b9842eacb8a937655ce5601c982ad7318533e70ef3a5cc056bc87899a0bcf9e24681b48b044f662560b073bcd4b75ac298b365b505c9dd34d5ae63e182d7e6f3414062cde6803cad76d5beeba542f55d93ac9de0e530d956b3e754e36eb781f976a750ca4d972bd63a5a562e181e5c32869dfc5f0d7683256eb33f2db22d7a9a579f33adf9f641bad0a8520bec9f0eb16783 (by decide +kernel)) (k 6 8 15 0xa749780abc33554b2cc16af4bea99f38cdad925649b5de0f48174fe49f77ce1157aa719d2c2bb55a2ae14d4f87682fbbd6f0af35e8e32c535691eea7cd1330afaa6ca4cde15e976953f9255da6f96c58ad3608f9680b9c148b64ba596fe5cd783e2c46b1fcaf7b872083f511ad467d2fd614064ced357d8e937bfbaed4dfed45784bf4a158cc69c36a68563b79815fa6c7309ddeec9695e8782042b1cd9eb4b40c95675d93c1cd70a4dc0e0ad941d5f6324c4db2fe36cac895d33a565a4bf4180f0749bac47c972157d0f2540879280c99c3a5864843edd0f434f8c3aaec60936ef36c6678f535f9f504eef776bd54de9363b2619e003c1f0d2a49f75b160d9088069f0efc5abc80061a3059b3c50a105ae94055e83c9b758aad52db6b2c10bed453e75d93c1a9703 (by decide +kernel))) (s 118 (k 6 8 13 0x217d862fca1c16957663775ad3da5cb0ae6b9da070bd8f366435409d882f31a8321a0b5d842f2f7c1721358041d8e07885f8cf31a66837285d26e3161b6e68578a4dccb6ee2943a2a28b30ad4654d539345385ccb449372e550ab41dad39bf5f0be73453619cab0ac0644e32552a8b2372c2bfa6597594d83aa6dbc24c8034cf690ec990f5eb82d218d029d26d262b2a3a663b7cf78d04c76b775a9acf985743 (by decide +kernel)) (s 108 (k 6 7 11 0x62b962541132cab732f955bbd78b07e5f3c3303b4d0ec62364fe7f539775e24b4170b01b12b7e207af1a19fe78adf2e2c4688d1a723419a5564347891295c402a9b5703b1da49954896aeadcb01af40d9c9b90c2680d7ac920115190c97603429865ab22683 (by decide +kernel)) (k 6 8 16 0x83506f2b1e55ed9b966b5eb09a7dd05e5eb32226995099bbda344ab3e556e83bab103d53ef75438da9423955b85025e6d66bae345668383cd663516f741d060385eaf2bdad7da6d87cf5633e504cab0615b965905afdf9469359f3d5d5b1dd7e9b3bd743527790af6232c5880925ad3f1607a9ad5287806281ab3361adc4e248999c0e9308d39ae93838a0316159266bcfd6e89f3caf4961b789ef1db87621103567aba7b1aa7b1397002b09a8cd61f8be572e86d0d1a629df63576779a3b66be511ab381a0c26a93cde262c2f09b81066cceb2cbde035894806b9614ff215e958b16e4d5da579f847baaec70341f0deef27c658f41a2de4f9adcb0ae15b8638fb0c7a91ad4388cd990f0b (by decide +kernel)))))) (s 103 (k 6 8 13 0x227bdb5c0db6df427960016c9c2fc4f530e1854c15fbf579e0b65c100dba01a14f87f5a974b854bc343c031e214b8b061ebeeb01b7455fa824cdd7cfbad8bb56cad68314cbefc3672963a0820af544cdd56aeb52e060b4db9f7b6e0a754b04cc69f3a528fd9193aad2f05a0b659c50fb990064963f4b15bc590dbbff902dad13e28501a96336d70acb797ea408b4541a5703b1a2d45a35cb2522cb2fd5c9697a99f3366835fbf0c5f8b25b92a540d06c537a76a754df9202efef49e66b6194dcf304d2bb1dacb016096a098991d9369b65eebb55a2e60beba542765eab248b3332c5ae0856a10eb90235cbb0fb6adf04cf9f9743 (by decide +kernel)) (s 127 (k 6 8 11 0x54dc26beb2d7bd3acfe714ac0293f536f8df0b1ac26826352b826e351a77e1ee2df1ae2b32b32452675b86ad06b336f24e9635d56992225ec5593e5924e0369b22862b70ff49edb260b4f9a9372d948f05ae7f49d684c9385d99200e96b9b12d38190ff27c0bd968540ed6e66ef743b7c890a838cda1e64376f4cd2e5f943f6b25b69426222dcf32ea692ff58cc79b353c4a42d8a0635dd6197067dbe15a49006422773dabcca06636061ff9acc0ee7659221933ac16c1dc6d58ade4fb76adcf24b82264900e294052e16e2e7556493bf0f7015c0c8683 (by decide +kernel)) (s 95 (k 6 8 12 0xc553d090751a45de9ab054ad573fc9e2ad769a084cf9fad09ac48f0700a5b9e7983f9e4a8aa3b242ea366b51a7dce91406a5b9635a93756e69c86d67e339ceaf73d8b8552f0a471a9aec6a081b9e59052a7a3a9a7dcd5afabf868b71b9f71acd9a973941b8dc011e33afb72cd943c2c17cf003a2a8febb4b9ec5bae9d46f925735e2540acdff463bda1376980ee699cab2270b7eb8d02d9a73c876942e7ce86e3 (by decide +kernel)) (k 6 8 14 0x15274430f938678bc54a458bc9c0db2578abb3408b6d9e5dc48d52edfab22689a38a4598de81338bf16e15f14e6a975c95776684d5882eb21aedde8737d5fb9cd2a685d4bbb2eb1afc9f57aaa4237cb21b433490f272372c15a87eb752a71b2dde260ad42eedc6fbadcbe5b751953dd9a8d248df77c9737e16acf478a4b5cf52f92b96ade6a97c21ae862354f848bde4cea5a658b7678b4df1c6df7f4f16adc614d16fd732b6e8953d435674f360ee4e3419b3 (by decide +kernel))))))) (s 137 (s 101 (s 131 (k 6 7 12 0x149bcc9f2b35ba03b88cf29c3cc9e2be8e20e6dcc4f45152bbdee5ccfe0dcc49a299152a48ea73244dd3d27393eff92185799a6e85da9e6a9c7843918edf1ad593787c6c163b5467cf179b65f75baf80c59f2dd1c20c8250e590f11ee47f1b07baa8c69c8ed32a84c8af3758c7d6eb75f9a350d332d39de74f6aa34e431db231db20cb0e6e3 (by decide +kernel)) (k 6 8 14 0x5499e379ed5ac3c48a479cef8579bcd897c91190ef2e14f79155a21a2d1af0b37de9745b22295e3cd284f91f248f638a99687a2513799ab0544f539eee4c9249ce68b467757c2e4b12d120b8588e2bd50553f0b50270559b07b0151ee37ad30c2ccb749c265d3debc5618b37e5cde1d8dd25bf028c4b02d9552f4c16bd10c56a2992ebbd60bc76c93e21e1689baf64dafe34c8798936c9850e3d18e528782f9ebae5eb89ee12f64b81e6d5927c68f321c8c166f05daca80ad48c9704d27158e64457d17faf7ba7ba60bb7cb31a78b9427bc615b49ccde7732f8904605873 (by decide +kernel))) (s 97 (k 6 8 13 0x948e07fbd0bf92e4af42f593542ea3118178a220e656963e14a11c084664c39838b3cfac26b77c59acf26595685de378dd3e0625c3ad5319f3aca50cb11a73d4ae62906816c58aa10896e67c5e2b40b0668a5719a334460cc39ab3e4e1f29146808f22a037673ccf295ea40fc7ea619b2d861925604cf375d06d248771df3c0b327b9cbd2b62da6990fbadef3401d12875ced79afc96e75b4d73ccb8af16885bc46cb0eb21acd73d66edf031ac36a5f5ca606dfc9d6949e605a13c537d0c1be4f2da3539bddc0c76d507683769a94dd9e4db6f742a31665bcde265a04c185493d1b6fb4ed6dd72a317834768410a1f489ceb2e01ee968fd542e5c022df59fae75cb3d5f59e635ed66b4a99f34e763 (by decide +kernel)) (s 89 (k 6 8 12 0x6a404888b5e08d6ce48156278cd02d29a2c855ba08fa3d2672139b8d56b9d56a2a7335160170e62309b03cb8ac675c250b82457ef4eee382e52578f04f55a9ddc75963c83b13b88d158ac694ccb45c543f699bed2fc906ec427889194d43c42e50f1065f120f389b64d6896224b02f145919138ca20ce944e6fae689c0b90c59a8aeda68c9f144e05c972a4a25f244665db31c4af8bdba665e8c39ab3 (by decide +kernel)) (s 77 (k 6 7 11 0x4ce5387cd1ea151394adc7ee65a9166897e06d26fdad131669ccf98ad7706e75e942ee7c97d93bf1bcf70db6b04d2b79a391fdcb34ad3a05a133e7e98c9d20b0614d82e209285e199f34e7638acc6d80e41e67ab3 (by decide +kernel)) (s 115 (k 6 7 12 0x2cd3af797245f79bcb933a6c5de45bcadd363e86a5113721d75094d92c723e55b9c670a4f721b301a09264d374b13933a705ce4db9244b917a66934a92a5b924db8d72580d3a7ea391e68376f306cc069d36c89fb94bec645b5779b114ca24c26bcd9b930663b6122413ce9dd72a1925227e2a1675d4253f5e60ed9a21397ba62b46bcb335e62325fad536ac19873 (by decide +kernel)) (k 6 8 14 0x5a94d15da729a27e669ce128494dce0671982c39a8de4f577242c792a85d0836b16e4f15cba96288d399f3fccb7e2eb35cf92c52e436e135ab05050519db939667cca681f88a842bbb66d344dd9e6ddbca8c5c9e135d88f9390725492d8b3e69cec66364acf07a35c2a6004cd4e8e710089d81d2c684d16458226cb716ee21c1f342f2a77813956ef4a237105b2d4a6bb4e87507c8d507494c86836d6cbfdc76624cb4fbda72b523a72a75ceb62d39a4dd14ae7a511c16cb594428d9220eb4a61ce8b (by decide +kernel))))))) (s 145 (s 131 (k 6 8 13 0x14aa703f171be54f6e2812d944b486ff64b891b5f8bb1f225b821b288b26e01745ee5f33c4a2a12d14d4ab719b0cb8452f5cdfe7cac85e435486e7aed92193351ecd31b2099996e751bc751aa3bce97d2b2d52ddc9b9ae96492490f4999625d65b9144ccd6a9856bc6f7a5eb3a5d96f35b9f4eae77661b4449d69b924db3bb49bdd10990d46a3448d49884f8605853aeed9e278a5438e8f33ed544215e26dc7b933c479234526e6de4196e7c5b9e35420ed543d2a5448d5283b2e574f20cb12c29873 (by decide +kernel)) (s 115 (k 6 8 13 0x20d04b127704c55570304b258bc182572675025873ab259e09ea597fc0b354a4b04a0fd539817435290f4b23592d7a57aa479d683b262c1e2a1e250bb901d8e064943a91270f62d0f84cdfc99be4bb192da2a54a92df3b7a52cb82993d18961cf1f49de8352d4e778ce16c5a1e2b5c6f12c8e36c9b4ef325c8df3c49202d73eadc4afc350a35afa3c3965e8e16f28f0e80beac4baa6f5f266926a964b71c479cd3c47b9337cb1de942562582f1f0fc740f79aea3752a32678a5625f250f01ba74a12c094b49a42138bfbafa4d5b2a9d92dcd26e0e69bae026735a73e4f250f52d26bc67135eaaa4992554f06bd4d6d3463de12c44dd878d9ee09669418f14094d2b12c39853 (by decide +kernel)) (s 119 (k 6 8 13 0x49b8713d376e12a16135afb3dc32a1361a2351928930b52caa3f562d09e36a3ddb98969cc4699c93d7bf0ce0ce11e30d182e182abc173be13c6aca8cab1e133c52f13e2978f04bb55084e464953b013df2a109dab0e4cb12f60a31190c39da897ead117a8de6e14e86a1c4bd8f185ea4a45e85fd2138532f95fa56b5dd86f330a623f5d2fa3a887a14e122a74d0f41b16a367be851a24d9681ec6cb7ef03a132da80afd21182886ee02898b452bd9737a3d46a1029e2946bc0f67c4468321a73aca1124e92bc14892d7305a3c5a532e1b6fbed685f568bd48b05a504f6a943bd8ba2cafad4e96ca11d96ceebcd7ac8336bf1a0ddabfa6035284f4210f72846430a61cccb (by decide +kernel)) (k 6 8 15 0x2320dd769520b41872c8ad0e687f56e9d3e941e048cf64a8d5c660f21a73a2c5691deb0c9642af76b36c813a3a013c1f2bb7e542d09fe50f0bd061ce54e21f6fb2bc29d6e0de96abcedd664b6b955e5bed604f0eeb6062b70f070c99edc3b326832074e1921684c969538ad06c2871e8c9a0daca00aea91474754f48139c0c87f9523a23d06832c928b59d07367e0f769dea109f2b9e8302eeb (by decide +kernel))))) (s 149 (s 97 (s 127 (s 159 (k 6 7 13 0xcfd721b9ee68b87a1db6a133ac0909025eff1894845cab3859af8b4cb8e3b3859ae744301b2d52e15090b0a84018364844165b21f241becd41ab3ace0aaeadbf97a906ecc47b9c3eb374e94fb9739277e334a2a71b5dbb2d1a2a48785a0d8b (by decide +kernel)) (k 6 8 13 0xd4c2201a488d69b2df2c09a04499740edd8bd4a0d4def58bc670b6deb3f847781391e6a6d519340c5bb39e739ebd7265a7448d653d67d9b262c19d10257b3716ef6e5b9b7d83b93a42d89e9d285e43c4a53f3acff285a31b64b1c9f321a2ccc32f4baec58d68c3129ca2128a3456b79b1c3aee6cf10605a13a55c816429599ea5e873033455a7ab2f940f02649066a813d661963f398df53c4d4d2b17d5a574bd781e84cc9866f7e35e16a56c78a4ebaf56654d96e0ffcf0c8d3214b0ca51e08d1ca0b70aeb2778b7323d7800b41873 (by decide +kernel))) (k 6 6 10 0x31538db7098b4be731528e8398967364a5507490af490af35a8ea0ca5745aa3f6e830e78a8b7020d3988d2681750904f107374bb2447561cdcb (by decide +kernel))) (s 89 (k 6 8 12 0x56ae52f53a0c4b150bf58543c4b064ff4a9d06234e78a87be7199dd28ef12f1626daee9367f1389b258510528f3ab39a7374ba520835188c39e2a26abd66aba8dc64df53a14f0aa71ae1cc46cb4b935c64ccca8bc4469f1f264bfa5cfc078b374e9c0a8b6516ea00f267792da2c9a675e943a9c46640defc0f2669cd59913c55bc6b4ec9a5d66b4493a3a644f93a5e9792231ae4be5d25b7c50027f4eb12b21839df16e33652095b56837cae4cfc2e12e31da3b47f7a0892475d160b052ec95c81ec927df57a941a578c97c58a484b11ea73be3725a874aceb0e763 (by decide +kernel)) (k 6 8 13 0xd48777265648d22b8adb7d87711996805ba67698f059953c418cf9337caabdcf6281ccaf1334c9374ca732bc83aad953385fab168953c9ba4d53c2b01e674f3263e15017811cb44a9e63f2a3118732180d24a9c480b239254e275ce904b03c59e22781e9cd1549a9266942788dc5eb8d2aa29c972d40a72188c39ab38503eaa143681c49c2132193745d48b7567990223a0fb9ea55ba085565560355bc254ee34ca13170a2dc2f657e42b9c59991330190d398ed0216f8c30f6d9617fcd53f771190d9440d7446bb2f700b1678b994a018821a0c769032c39913 (by decide +kernel)))) (s 101 (s 157 (s 131 (k 6 8 14 0x6675367826dd063f5b8dd204dcfb9be44f85eef141263b54eea6371d56f913f126ee3eefa77ac52a3546d909304b3f8dc068d371badd7dcf0a24dcc0b0ac5980d844fb2cc952e7cbde6596f9790f5bd3ddb15f76993d635c66cf13df2a350b12608efc9ba26ebfa403937ba689aca8cdf78da6fbf46a371b856e321b28ce37cadc999973a0c06dcd1e39d07dcea68f1d6cb6cb8df288f229a1321a2a737fa237b163aa873b2d9213266f581754f32dde53396ac59097aecb54fde23763e5b689373c5e308c49e64ce8a8ed47b91db38967eab1db54167dcc99e32347991d0664e37cf77e1b54c9a23b9a0f8685e0aa047dc21b6df6ea713bd605873 (by decide +kernel)) (k 6 8 12 0xa913d2f3cb83027a929086bd08c3990d657ac4f880dee6336ebddaf5dc3d625d530db95399ad0f21b55e6ba2d2670d50395575249589621cb4cd53545764885622c4279334cc578a4dd269374269347ba96c911c53658aed7b2d93dbed3217e2b0e153e0b8aeab95bc963e2bfcab1b6b1f158b392c968939ec9c2ec5a912dfee8451aa5fd649539871856dc46430e6935029f2b406ab712c4773054559e2d5710d9ee64cc39d65468053fb9a7316e8a7086059b3 (by decide +kernel))) (k 6 8 13 0x294ac3d16a77450e6a5c86d570e4d35c984ac4b05ebc176f12c3b88db6e85ca94354c3895bc6b9b8a568a4b7d9a96a952ba50a9d7d997d4698503bf78d84c3988c0b95a8307feb179f3e4ae45f76c32c5ba0d854f56e9cc5b8175344e670582fe0872c97f6b8dcce278a72344fc49811ab305c892c5c2278904665dad4da9b0559b1398d46c33122391ab2abe4ab76e29f993262e33fdeb384dcb44a2459daa5373a9a6798f92338c8a31190c399b3 (by decide +kernel))) (k 6 4 6 0xc92a426484e0cc66b24460d06535cb (by decide +kernel)))))))) (s 120 (s 147 (s 121 (s 103 (s 132 (k 6 6 9 0x511b834bcb6c81f81575231dd7d227ca527e30a6099cf2c45208f182c5c44a61944a4d8703 (by decide +kernel)) (k 6 8 15 0x13962f27ccdc3816537c32dabd8703354553d1f55d5e068c9ce589aa8f75014c720c1a14a8f525dd063919bc0b9f8f06fb446e9e65ca6b13f2c26b5e65e66b9c05960c0b29b1b67bf8c32c381d8feb1481f8b0a3c324933a9d851603c7c25e400bd2d564fc5d68f7526952994ed644c7266036553aaa84ac0b0a78f82498d54b9be7c124c65cfae15574b2ee2973e0d2ef97f8d2b02f072b2a0582a91286694dc197301c0c4b9ccaf5795119305aac2af12782df055e5e0c57aba9703aaa5f278978ccd019530a61b409278de5b611ac96c951ea3b5da2c9d4e14e12e0a980668b576853f1b27c330a6b30b99851e0c0b861873ba3701833e523e4bb2986be468a478535188d23fe214c46c8fc6335540012730630e0623 (by decide +kernel))) (s 143 (s 91 (k 6 7 11 0x26d8ee8410894ee7370b99371a2578147a01b0da2fd7b51977ab1a2556da8962793bd67c48c29aa8876ef58f30dbe12f65267190a50ce699190474342bb9cb9a6d64f8cd2e31480c66c861a4cd3d3988dab5186566c86adce196a32cc6eb6682742425582c7c5e88bec97313c93b5f00f855119876625ca97779b7cd928956db68664dc783 (by decide +kernel)) (k 6 8 14 0x8a4f9eb997ac9a49688d46c0cbc8d186f6b9f244404fa5b0d603789e068c51af81237ad52fcb513c333183aca5f1960cb23a1c8d4a0f0b965f14c93b57ae191aeb569c16335eb916a32c9bff8ba71869936182c8c46658cdc07980ece523e49e21fa0e4313a382d750debb575b1952704c306327c70e2d21a8c4e8f8a1996accd389cae55124c554e4311b2d013c36c1cc827c18d6a96582c9bc894f124e278c97373a8c89853 (by decide +kernel))) (s 83 (k 6 6 9 0x4527dd41b51bdde9f069965a2321e5e0709ea32d966baac9e23a00972c192476d0d5496910ab11c0eeb45494b8d34265cb040b95196f87afad5207e4fd7e5aaa3781d8d8990dd3853 (by decide +kernel)) (s 118 (k 6 7 11 0x76bad6add6996891af21c9bac9fcf2360b1e6890938a91f46a362230734dbfc33a3e919913bad13471c8d16f9a62114cf866899e6996573d291a4351d1613589d580322420299ad80cc8fac5325c02291721cb5e6d939badce6bb3b9a584e408cd6b3e5dfeb22673608d435d16470b4e690e9bc10e6b569ce8683 (by decide +kernel)) (s 128 (k 6 8 11 0x3e416b3e03ca85be4acd7ff11c1e1b4ff5e1981d032e33079e7c6eb5a8d6a5603459388cd6c940eadf3e08985325dbccf42124cacb3cd0f1aa88c183d095a2331dd68dffe4a80a89c9395e3423adf2b5e561a7792de8076be0c156ecc5387b9252ad0d54170e8cd2fe52e603bdee92f12fa0638e68385ea4109501275e70a29453b0919ab1c769022c4ef5e97497a29a071063c1a2f5fe80ab143d356eb50b8821a260ab32e8b (by decide +kernel)) (k 6 8 12 0xfcab08699025491a6d42f090d380c9323fae8b39a6a979e4a9a3bac899cd53ecf44d1e6b430a08e1a3cc982364c1eb401401a64537509ba0a644ecf55b1ccb6a3761740af585007c3c2ed2193177c0e06bed81b96098bbd059febacd1fcaa9b2fe13f085d3ba0e87085101536d83d2b982a644f9428595391e5c55b43c62934f8fb9cd305c86922e17e863f1acc12ae447da654335a3de8a481a7334a1cb8ab7c7194398cab11bb3 (by decide +kernel))))))) (s 109 (s 91 (k 6 7 12 0xcb415285b35c9e8b519aed221eebb6aba5a038bdc60c76b659bc13b37adcb6cc9c9ba3dd521403915434f326784e0c783b429b3f7e8ef9a37842fc03b6abbadc6bcd1ccd5688f389b23cc8f046f9c59c81a7594aec1b245fa6af1efe39531caae48b09c266b84b5382dd990dd53180d3155ea9bed2e9cd105fe66b95697d57afa311a144e63cc16bd01688d666631e48dc743 (by decide +kernel)) (s 101 (k 6 7 13 0xd5bdbc7c5200cdf6f8492c0e25c141499a27bbe0c0f17b0d44daed783126232c89c738c7200c5681c49b1c36f0e36990978ae2dd26c111982de233087e352cd9da897b526f204b8f315b4412e0763f852c72e91e72006a3716ee9bac1486030ad79dac374a7812ee34e4ae247eb0279b7b28f39034c16ed0d71a0521c1c169901690de989c36cf30bf5f59e6aa3cf556a19e8e405743 (by decide +kernel)) (s 86 (k 6 7 10 0xd78f097a1fec8c87473512e20d744d62b66fe2d59b902f25c8480386e90db23219b315ac152e4a901f0e06c0912993deb21d8f76e9c8ec15407135154466cd54c0f1cb11b091cc9663f3d8c6b (by decide +kernel)) (s 96 (k 6 8 13 0x44d2c9b0a9aa9b7cae81e508e5fe66b09b3417af7722c953cac60389aaa34d808d72e852d5ee03057b82e5d021e1799922da6c55a1e8d36e918d814159f861ae74ff084c12399009d2e59b32525c31a8cd82b39265b612acb680912cc46d033bd16d908cd99966534356659ba7af18d3d500c701b45c3f00b50e5692cfd3445a556630503e676baaa272643126abc42799a0b7c23352cb20b7000ec68b42fc00b519a31d56e5c570e073ed6ab20f2286e3 (by decide +kernel)) (s 76 (k 6 7 12 0x22e98519df774cd19c86bceb26a24feac75b5b24384d56e5fa60b96d11a40c654db3137861e85eaed759a85acd2acc7a3a1c25cff5d3d0fd46f73ec4e68665c3394adecb7565bead56235c989331eaf1e1345ba6016447099adcbb035dd6799a81b4347042cddee7acdb1fad0c6bf1fe644644bd8db21ff73dd36392e56a7761abdc2b91c4deb (by decide +kernel)) (s 106 (k 6 7 12 0x1e42fc0f46a17d9cd42f5e6a5e65e9cb3da17af753fd2a4bdc8785cad33e410864a4cf759a8f08f036cbb3781a34e0690cc615b64cbc66bf9e2724f5893fc85ee3a5a27450af024d334dfe8c68fee2d53035553e4b72c7faabc5c86aba0d9f923755a6fc5d49036c91eb8e952dbfc725d8c6b (by decide +kernel)) (k 6 8 12 0x34f1d769a647b43415e25dbf1c57696bbae726b46f86e6b4068580d15b6315ae5d05e10d87f97ac56c08a73dd6058cd9e32593ed228d617928df7586dd296e3361ba16c32546e8a24dd8f5ad3fcc1029268a8de6921a6d860974e664d86bb60f872c967e6aeb1bfc66a55f9b125fe789bd6cce720f1c2b15e0f5a2c813ced425a0dff91268bc3867eab44599a906f3576645b0f578097c2938af09a1add3c79af5018560bb79cb3049dd663257ee2362fa26677a15aeac3d51127b966b70e60d98d6a9870887c046c56634f384f4daf576ffcbd289d5635b33f1813 (by decide +kernel)))))))) (s 125 (s 97 (k 6 8 13 0x65b227765ee60b76929c37caded9b1831c3500e34182137288771a56f976429d3852238cd7c6034734d950f43849110133e4a0e49af8ec70a578edc3de96ccadcb3aff9126000992df7f4cb0c7ab65a7b0036b84aaf0b1c34459bb5b8d92e58e406f916ee79280e120349868eeecb8b1c62fbb677bd17fb0dacf0c06b8cc56569c2fbed7f4d5609b90260b50985059bd33db0fd396ec9b3c0875d089941fe592a7d96842571c3c006b4ec984d0a0ffd5699d698b32192b50059525c6c9b3c0880c634c2b (by decide +kernel)) (k 6 8 13 0xb9538a4ce0de12a36a68b65c9fd48304550e334c1ea1a999747be49bbe6fbba6cf92ec6f9d3d9646aaab7ce6ba5a3392b199361a27937b3c94882ff6481767c8deb29a0733d9ca6b53856908335db20ceccdc6d912fc952e11e3aa9133900315aeaf4b5da99e406f4cd478242b40763859b9a89296ab6df2f01e8ecb218566a179a85e03d3d3247d1f14261305c254669d3c9c2b71853849374527fc81e709539a8f36ce9e86e3a5b8785ae7d246f40c9aed92f67bd6c900991e767824c50e32185683 (by decide +kernel))) (s 101 (s 131 (k 6 8 12 0x4924c28576bbd49721696c8c2bd2c869ac1397822ac170fe68cf461b74eaba7219a646646aedd0659765d62321a270a351e21eead760b517b9e79ae3cf572f51e8d1bbf537515c4e65c0e14998d8b3e898ae4595a245b80d21817a92e42e8c79e66ebd2e7280cae3b0b85c9e05aee15164714e144f8622c168b734a95c4672913c69de7ce3ce47a3a1b8f92cb447ea346b859e44bb2ed59be395e9ee6957fcfa7a12b71dcad4e2391b8f8b (by decide +kernel)) (s 119 (k 6 8 13 0x74daa500e897e60b1793702867a9aad3cd7479d19e567956f844aa77cb5e1529266c3820184d26f4b70ba5a07d1f8c8625c65490df4feca93cfa595d2df3c12aa378af0b3ca37900378f0cdb397f094c37daa230e2b325582b509ae45264dc2856e8d864301a9789a5b25a3489986d63d55261bdefd19ca60957c0e2b64c57d299a5344fd2d19c8c36c9e2dccb05428c81d8e0b64127d99e352c15cb9106d666a395a07a9dd28b46be16a5c164311be45681ec84982c102c78ae196b658ad951efa3a5a4b5590267e312c96a27d9c909e0a8942d138315a2780557248d471582fb75542e5327016a24c56896a32188f8b (by decide +kernel)) (k 6 8 13 0x14b426fb3923cf9d2b09aa5f672f54e96a952e4dc080792e6bc62bbd1054e97d9c4a9a33064bbdf880d82c872588d72027924a5ed7c3a7eb01a36561c94a70fe6e535fe3924ac182bc89fe3accaa0009a96b92049fdad7f9f2b462582db3af8aee6c1e94a471cd7c5b2443d7463845c0fe64b8ae6aa25e159be071cd7a3654a45bddcb774b25c714ed5cf75e0634c9652e3fae2a39720f3c627f06c967dc6d5b4d1a7c928fb2ed7291190e46f373915d9384f09c01743 (by decide +kernel)))) (s 97 (k 6 8 13 0x56aadaec936599217a9573b66645344f9db042a699f11901813c18cdf3e4893f58327e1c09f16ea0dceca88bf7b2d01a130bdf20b6cfeac0256211006776e19f3f7355f8c09c0c3267e96e448674187e2e19a02fd7f640fd90388eaec703566ca4991991e5ce6a4711c0cf6f1c77f65cc8470bd86997fa3adb2fa0efecbeed3264311e970ff7caf856dc1685e9422cb6b36478d978b3244abb26cf7625703b19136505b5923956239cba78674d531aad71e64c96bf766d0470332e532d3f28d356743 (by decide +kernel)) (k 6 8 15 0x2e41927d66b255d17440217d5caa10a695e23d19b78bc16cf13e72134a8e9b0b3d160b11927d4a9c1734511913a2cd64bbb04827e225a95d972c5692f5607b1ea7722567952ff66a05c4d920de080f92d124475ea699e946491724fab118325670da25e6b02e2b44f85024d6a4f552be2d59bd7b9ae69c8eecacc5702dabdae176a4837fb6d2ae05b8e12ec1ab5539d34e43acc8159107bd302c4667d1fbb59315cc96ce469546629acd59a6fb3260586de21bed2e599186d9e60b672c96058af8b9b0581f8741bd6aa21547688de98cd2ae246afb4d923f6846433db3450e33daa3554e4331de71690d36a90d369ad463716b3cb5faa954960583346d48663dbb283702d298ed19a05a0ccb56743 (by decide +kernel))))))) (s 153 (s 121 (s 95 (s 132 (k 6 7 11 0xf6c5e3544239344fccb8eb17ba90c1fcb0d8195635d970371b91c0e2b74f91f024d62b66b4e936cb2acc6f9458cb17d2ca8c7c3b4c5e837bbf90d7c2102f64cc25fbc96dbe9c0795df37dba73cdb701a0d72e00d340c9c4f0c0f2a37f072f07e3 (by decide +kernel)) (s 142 (k 6 8 14 0x31d575aed8373196566fd29350c3858596dd6e95983f9708d65c14b8b2dc136511496025e9c29f2c02cd8c1335ff3acc6b7ca13e942504bf1b256b596366bebd2c16432c5281678d8db1b2499c0d970f6970b2cace22ccf9e224234b3daa78190db2a029aaa171285f1d98a5063f6789b3c79e0c0b14fdfa911c2f82efa93189655aa900205a43eb456ad3f03139499cbb5bf2ffe14f4ee5ca0589673589fb409cb0735aab1705a07e0ec7c385878596e09cbe3c7295ddfbd080cc17c6b31498844b2ae1be2ae0c28eaa16b90f87a3e5dbecbc5ed619ad9173c48eab83e1a2fde25c0c605af3 (by decide +kernel)) (k 6 8 13 0x16ad524c6a1ce136399552786c981298e782a04e5fc322695c2e38e5e804bc4468421c4d5a65f19ca73ad684a4b9d46cb6789ae34b319f365060f272aa60699578c3741e233c40678e0546312f0605aaf281ee3552a83dd72b6df83ca99f0745c2d11072a533a4f022e55e154f800bd2e6b55a84ce5def981a6750e3c2a67aaf93025ea4cefcc3f0c16e1de6c0dc759512ae0972f9acc643a2f069e40b2db2a63b3f12531b8e13e35e78354e07cd6ab890e151093edc64371be7896123e1913d2febbdb4c2639cfba9d9506c073f82cb138795ea509d8d16c0123ef7592e16a7c09643509aabeda67359560dcb (by decide +kernel)))) (s 107 (k 6 8 14 0x44a52251289d66b5e569c96db6525654e76e77ca2a8491e67ab763a2c1654d4b3da941a655acc767819ecbf0d97e09a900d2e19c4b066cb9c65caed426f0f4e54cd498942798cb8a3a4957da3b1f6c1752c54a8edc4b6180e1c3d64cfc17bbd2d3c025cbe1255a919235a701ce74e84c19c213787a70384dd3b8d464b5569534204dd380d87f592d01794260deb2d7c9f4f0606a365149801a9e73b79710b8336481d8664e106e2b0dc13189ec3c1d26b225b28a97109a8c922795108c901b0ccb02e726706f0b314709338375179aac0c41561a8667b4c93590dacb44c82d7f5a3d2cf3756b0ccf30df4e632ae106e49519264e49338d664d769863e0fb397e70031d73014ba528ccb02e6b (by decide +kernel)) (s 97 (k 6 7 11 0x7654833ab61b6df96232489d59ead266fea679eaf37a66686bb668cd496aaa788567a385da49fcbe5f67b3e38181edbb6bfa4e5376fe0041d2bb1eaea81792c6f33f540b8df8380e5d259964cb468c73922cab89c0949b6704ee4b23a62ad1732b1a57ab6af9c9969965acfa91f3b661b56ffa0a6ca4cfbf4bd1913 (by decide +kernel)) (s 91 (k 6 8 12 0x6a85983cf01aa58fdea4f4d79ab056f5ecb8372f94336a27811dbe0c0ee525da769040c8978c0ebcec689abb344cbe967349374c26a77eac2689cb92351a91a9574ab191305ecc16db4085cc53d4bc1e77924997d92e517ebda8c9d8cabacc6bd4bc67292bbc9977397345bf4761970ae337ab44b56235192408e798764baf1c9775e6aa04b0d59933192d4a04269908b11a34ded4c1700604ca6c295eaa54d36dabb6f9b913319a23fcfcd327f9005597371e0c0b (by decide +kernel)) (s 103 (k 6 8 13 0x5b4903c4e0cd1d489c19aacd696631db3788339e48f2e2304cc60c5234292668c17f19161fb33788dc023318334479aabcaa266c30184d9a25e4b5c6037485383659aec6e969dcebcfeb350c850f99900f80d345604d3840fa638f062351b4d807dc332c326537060782d760102d9cc38302c1996578474480a7af327800b51b4dea2c8d659aae122dac579e0fc603b1a0dd5fad3853f223e93018ebe350bced26751abe5abe403956269febf1e0df32b87aa318d4e58bb0d42387f1c0d4b (by decide +kernel)) (k 6 7 12 0x88a4078775d3c248ffa464eecd4644ed297ce419cbd435e30186601646bddfee83c0dbe2c60a9f67f3e0c6b72d89da937108348f03910548e0788d464aeab4c688b216b52ca69e44e54a628c94bbbad16e4c5a9c99f5981e23a4e248f1e62a9dc2b933bc81f8b7ab3189603fcc9e8b6324cc89a9665ab3 (by decide +kernel))))))) (s 125 (s 91 (s 127 (k 6 7 11 0xe9be61d56ab15f0d583137e8cdcc9d54934c9d34cc6da09424d72a2ca09848df180c86d952e25f9556ab59a5cc1698e5aaf181311b44c004e5aa266b34b9a9311be74ac0715be47be3735f18cd029e2ed32e4246e354c51a5ea09f8555dac32180c2b (by decide +kernel)) (k 6 8 13 0x6a616fdf351788d8be137c627a598c526a07856eba373c24b8d4d470da95f9455e2caf4f6598d55e3e2b46c4c9681efb449b538da25f0b52e131b44f8daf4f4ee3d4b53a1d6d5ae5caa50336a8c63342842a899caa83134a44bf19a292ae694899bed2e410ab07e580d0af048795abc6ab7cd56cb12d06df34b8cdeafe44cf4826984cf169133aac723cf3911704698f07159a542cd8afe44cc866ced7018acb578db3876af3d96f953d40cdaa319cd7cd564cdf2550c1314d5e99dafc7838aec6d17d3e1c3c1301a14dc6697c956f952d94cbea34dae2c89990f462953aa4c84cc06f823b57366eb15fc69380ac523c302932eaac0864cd5488c173071581603 (by decide +kernel))) (s 103 (k 6 8 15 0x32a9f921797013c933d178189833ccd1ea5ecbc5cfc484c09c9ca0af64abc7e50132dbac3ce9325b3dc0bd1a9759f262f00e6a938b4a2da5b52bd1cd6536c916f84df82eb40becfe4eadd1833a2cd4afd3d9ea5f241bc249b972cb0218d66f1ed4556a2e5c7a351fd6ab9951aacd67b5cb901c910b3f094b905a27b415973331b7e948dbf8d1566c6dd187bf253cd9b0c9985375cbc2be6d2188dfbc9b973078d3309fbcd864db26dd6843c015d964953a5052a7f0293da4dc73193e0c3fad0992edf05f94c6eb8396affa5231f8c099ed6396d5ae09f2f6b3183d482508b6bc4d3c573c3acd1761a2ad7319cddac2b1525822d6d68ab5f6faa318131cfd58300975318245b777b023da67c197306603 (by decide +kernel)) (k 6 8 14 0x1f2e0d6b31734a65b2d1828b07c8e124decb36615ed481375552e12c7919291c0e8b2789306e083791ba5d3d5bd763626094ab54bc89de683e5c02bb7426aef982d9ee2ab625e757e9080019b2a8c87a309b63431c9bd9f5b580974ab38241be8cc7837c925c3510869b3c176474c1b3b514665d16aa4a04f86853038e78ef5c0e19ca3d7dbc0e84e8b87c7df0f8a1c227e27c18e180f468b4796dfaf0f35457a66b8fa29a46cc2681603452dbf59ac27952e1fac8603d1d968aeaeb04ecb59ba78165b717a65b74b226eb47a2fdea3861876b7a744836f8f5e47438407a371a2e5722097e399dd20dc88e355be33c89f87353af246c2399157684fc1928ad21f86262b549893b2e10212c17b2d28b9e3f8d72b47ced73664301d8c2b (by decide +kernel)))) (s 109 (s 139 (s 91 (k 6 6 11 0x17913cdbe9eaa27a4d0afa81692e30c442a3cdeb01b242f64f5775a29366b148a516ed607f1b304bc1826df0f178acd0ab3354c978c4b52fd33420176f9dfd22312d5285f29a1c743 (by decide +kernel)) (s 86 (k 6 4 8 0xeb47be01bcd82b65bc0c1d4aa3592bd763 (by decide +kernel)) (s 96 (k 6 6 9 0x1a52698ddad4f9a9e799361e78f6304e08ae064bb417aa42b049799e58ae064b43ccc5796030cad05064cb09bc75daccc89eb1596333c60c4b (by decide +kernel)) (s 151 (k 6 6 9 0x36dd06fadac99aba7ddf482b559a0da2b40684c56d97ebb792b0ef9e0f543227fd4d057597c896999ac6f92eebd500aac21884f57c0df6ff324a743 (by decide +kernel)) (k 6 8 13 0x2abd7fe5b6e5a01b699a96534ce560b95fc08c481b4ab9cfb7d6613324597ce7c6a5d09ae9244eb5d7ab862642b3198dc00b4f9ce7abf19707304e180d53391e3d71281e39cb0c2e1922e1986d9e49e1b416b0fc3d7964b03b1bad63993d1ed4a1f02ba1867ce190add459e7c1a43e2f49fe413e8f9b0c148b882bd5bd6035cad4102f59afde38b3599badf4f56458d799ccdb31a7a801be09d5f0eeb4260b78f87324cd863f2fd7f1f672702d3e60b64b15a9cfd26190baed6611759fafab1a5d635f28b7ea6c9f34c8f7da8eec9f1b81cf0fd7c4106b769b758275e0bb78f0f9986c2b0cc338809d2e3dadea22c4b7aecb (by decide +kernel)))))) (s 127 (s 138 (k 6 8 13 0x43536b0c95990cfc667c152b26cfe68d29d2781570552747e670533f165aab904fe5fe66a0299f258ed378ed35c998e8b06663554cb07e91a2145c1799250662cba45be3f4f8060b20beae33592ae4b0cb3da6d1e0ce087f7b4f1294f105c3ab7ac94c0282e0ed36f0d3884c96d7096d3ea421d96435e9d81b649a5389b0cb7ae693653c796643066534368cec320decb6b29a250cc3993f1a6db5accdd8a921f882e4b (by decide +kernel)) (s 137 (k 6 7 13 0x45f5e260a7cd1667e155d982aa5a982f173e00e19e387c91000cf77bd1644e4741a474276116c38cb1deb87e009d64550837fa98e1953ac966bbfaa59988c550be8f1a5364a2b1fc0d60b1c05c00379a9b618c37a2a7c382c731dd980a6de531c377f564100654f862b769e00e25833 (by decide +kernel)) (k 6 8 15 0x10a90148b29bb7c88e619ccbd51600230d5242cbe18aaa9906fb2d86d77f037a139c9941695d24b84429119e46f860518f94c86bc6aaf5c365a0a47bf086ed7c31563c5fc1d9396390d668dfe3e27999c91d867cd09a2c138e4a14ac21b04c6bb5ab47ad66a96de37e6de1f8ecb252552ecb48b1aeef253392c130ae736539427cbb7c179a166e1f8d546fe0f5f56aa240aece73e1e886a9c1c382c16f88bc734c5581b4d5496d96643cc9736f82654ed6c13c797c3b51cc9f870c9f2dd53d445ab3e4f8c4b06603 (by decide +kernel)))) (s 137 (k 6 8 12 0xcb95f49871386d902754c125803427c9b5a2325a03067aaf5de69865208f0955d8a401a0e5449c11eb4c94194d25ab5c29de44f418205da6833b7d8d3157bca84a444dda698c19de5c8620b54b569107235668be48bf582f9754dbe54aa7c98feedfb25bd31a759050bf961584dbbcc35998914d6a6036bc9273a2cd408b90afc22c3c0df220b359226de183305abbb7419b386ef8419acd52e35c8bc71900c394b5782d54af02dea48cd9d65d2849a82e9262eb251249c19fa46facf0d874582db4ec9f879af541986df084fd60b82d52e85feadf694c2badb759931b256bda947f685f783e5f1e645598d58f0f6bb7d5719ed9bc4bc195ed86dd71a5e705f332d07a3 (by decide +kernel)) (k 6 7 11 0x215680e19f9be7ea607d2e35bad7ae134589ea913d53d5c375f3e9d56c847f5635a965b44bfd4ae1c4f3350992a1761b267284fc7cb0580d2681d8fe1570f615c1026ab978855c2c19a9739c381c3287e51bc3283f181c4b25a87f007a2127c34ab89e083838ac6847c59b3 (by decide +kernel))))) (s 137 (s 101 (k 6 8 14 0x118da15c92a0a41a2748340a8c8854b9140d305b1b4429eb3533426ab9dee8788354fd7237a72a4df59f41b709748354e930da15e9788cdc759b520fabbac13d1b8d959569a24bbb2fcdc116b48066ad3ef19a336e99161b41691ee9ad78e3d4cc883d190d21882e482e0e0977d4e92c992fb2b4e59f0d21a4259dbef86a2b8e104ccecad3967198da85da91d99c0fc98d31543e144624151e36d5a28dc8e3f58c88fcb90f13dbd46ade9c9c391f0d91adc6bc65aba289414811916891e18b5de6429d0605ab3 (by decide +kernel)) (s 115 (k 6 8 17 0x4a95d6f91bc0c895cb68334582cb2ccc8b2c9d3b3daf6480bdcb5eb5f4b91791824085689674547e913a9ed9b56644196506c1d5691193b1a0d1a70acd3e708224525acc9e8c66a0eeb2cb56d347bec22719000967f8605e081847e2d29a435ad56950b3f073a7634448545231fc4a9508f521d305164b58072a116e961ac006b5fb3d1ca781f00ba5155a6b970dc34d7260ce0869aa5a994b3e74c1b94d73aa786742a7b3489c8e55cfd3dab9e34c541bc148d4bb1adb409fa8d0e93cd54185356b25820521837f1accb6b90c41e0c3a7a329b0408883deb860f0601dcb92c0b64a9daf326e60acfb92a6e679816f5a0ccb (by decide +kernel)) (k 6 8 14 0x199e0250c29bc279dae259cb33064e789fafa7849d099d089faf175bce83bb9cee6099f381ee46975eb3ec76e35b2d42e0489a9ce2683396665c3c16f69ab5d9219162a47f9e02d90e33521aa49fe7b572430af8684d96a0cc9964545759967867dc8f63976f3cc133fa46b2c9d3f004d5736c0e78240ce166420782683c1d6440003d66924067b6d7ed4dd9a1cd9dad9f4a1baad7a6648fe94e11645f4b71833455fd224f8ee0e9e931dadf4b9fd274c89c0fd20c61acdda845cc9e977582b9bbc9f35375bcc2248d72042cead793e0b4565b07b00bdecd099d2c6db50b9d1161b86df66034c91cebb53d1daa518c25abde03b3e2745ae29da2292353a705a51a984d2a38c0b32e8b (by decide +kernel)))) (s 101 (s 131 (k 6 8 13 0x2a2712252b75596e44aa23b2d5867a30dab46dd524be391aaaae57a3e2c92ab9795386aa05ab709a45b2ffad9ba5598b984d0af5408292bf8cefa371c2516c900f2e6d4e1691cc693332566cdcbf471942e2922c6daa74bb9f2b919ed9391e5c64b334184d264876217b8ee97d235567959aa0c0b11a8f1279d2e22667991a035a37be6d3e4ceb3615c985caf1c2e53533c9b21980dfacab2f46a5b2b2a7391f7aad927242570a250acdf2a4623852575826e33c88c2ba4b2c72690729f024d5b0471ea8d67b78795eac11cf65f5e8eeb (by decide +kernel)) (k 6 8 14 0x10a4b97891079c07d6a7c6d0539a97d9a07fa4add532010794ea4cf46258a89e2a231e126140f05a2d4015311a8dd30dc26e8b2e121b469a0f1bad52e8a35c99c2a770263b5022d526a0b980e17abc801a4782c46a58168f289c140ea782a9ea047e5c564913f111ab3b556f27e813c2a114e27a664b555abe8cd7ce03648584782c46a5a0db550accf30c8ac97cb09dcf3f3791f6516c1e945388d36b9763ca7828e089990c53ca234da99ea7e4c95247c98b30582219334180d92295201d4b35864974cf572188f4b02d36d96a74807b205a989305b1b8fbc7f37aba935ca576ac3d587b78664cc0e25ea4af49a07c182f842c55c927006b24e57401e438da25a8c47c59b3 (by decide +kernel))) (s 97 (s 131 (k 6 8 13 0x1199cb3711a54cd6cb97040ad335da92e4d084404fb22373c12bb5db2f83cdb7d39502b025ef64e23acb2d22f8784acc99e40bccdee030465405be0eba128895c0d544eaa7402665aae5e8923cebf82ae112605c54c78fa04fb154c70caccb4ac96f997ad064688b3cf1c49cae506d9af6cc6a1861533a6e92a661d759bc712cafc6e346aa44aa5922fe9fe4f8abfce0656c3479019988d59b2ba729e105ee9026cb7bf2670e57acd9ed9a5709f4d905665f4beca2e2f5dcf60c9857b9b3e12570374a92532ad72660432e8b (by decide +kernel)) (k 6 8 16 0x32f2d96077c8939cb2dae3260e0cc8a9ce70090972f038904b05aa7e1cc8a9e8c56c2e46f45650297f5d1db332ef9c4ed193acf0f06a4f9c3ea13416bbd6096b8f982df18301b90560d9fcb678304bb482d3260b2ca988f336b84a9264c19e21f0f812f0767faa13410a65cca18dbc34e60e76d908ca9a56b350bf893f0eb350bf893ccb73fd247f852d9685fd42a35dae65a64d54cb151be0939c6e9dcceece73e3c180c09aad9e07ac9502b0ca965fe74239eab17bb00604ca6a10a6c9e8472ca823e5b3e328411a5703467204d112694b933d13a302250ad33c6f7a11953ec81e06834989404d1c5a237f519f27f6606e5ab3 (by decide +kernel))) (k 6 7 12 0x1668003e330781266c66598a4afe195b2a8df2c3952ef59f7ca57eb67c268ce9913a2df297813d40fea0792e066ad47199028a6492a58f5267f1644e3225ecea5d2b4f55a87aad41632619315f6484eee4c95225632788c0b3c917921381f195027b5efb2cff5a54d4981006f95bce895d8e06acdeb (by decide +kernel)))))))) (s 137 (s 107 (k 6 8 14 0x59d2159211f4f22ee35ce9dcf096a7275e63340f23c1265e035e083c72aeb5ea48b25da537bd1006419a6354b8d9748cb8172354dab324685d5234c193ad68a9ef2647ac8bcc98c87bced452600e204b4554b3331e97a8611e0b1263982e0b56b7982d848694e16663b5148b1da4587bdeeea44ccdeb71b13acea8830ecc1e3d0d66e041ae63126335986ab5cf82a57ad73e7b31566644c72616bade3356bade2fba48d3de6e39cc244ce9dd6cba5a35d9ca89f8931bddd9925d855bddc76cd974994e855fcdde0a96615de764dd9b574359441f31542e8ad3f669b60f2cdfad21a74d195635b298ddac730789331b079108f46a9cc76a59f55aa59d32198d4a1570226d61cdd09b2f71e96cda69b78a4b064fb66f302ccb (by decide +kernel)) (s 119 (k 6 6 10 0x5adac3325ba725a7cfc6378225dd8c5fd2945e10c2b05b6c03a2536c16fb6d98e70f6c03b56ecce96a25d3274c869b443664b9001a6d00ecc181683 (by decide +kernel)) (s 109 (k 6 8 14 0xaa6783b4927ad15bc14a18eef766537cb6b82830d529c178bce033c8f7a3b4c9624fb227ca31c16e4ecfbba52bddec1d52bf8f475901056be392c6b4506e0b5ab8855127661c0684e499779ba416e534b78038638d1a63a1a35f780acc427e3551eee9726c91218c16a179242d29e8c2b81a85cc1161795f188acc13646f37def007398e210854856f208180312c1698b2fd1701bdf4430b5cbad67cc69c6e5c2d1e79d0840073e16aff903a17a36db1b52f6bc68458ad01b9f0c2d7f5392d1896134c9a83b4c70c12531dbe3d389379b65f3eea922c039e2347be8dc683 (by decide +kernel)) (s 121 (k 6 8 13 0x54a82afac23dce891e89ce2cdfa18c0e22c749faf0346990f4169572a5ac89b8eebe533bd1ae9016b98399d140bc49dea520209a13d4d9780bc05a05b78a4699f35adc615c6d2a39a35c1486038ca120a548b6a4af8ef379dbf39b072018819ad798dd9e2625633636ad2c7685102ae5445c29a260b894542a32d14ab95117326e354b569e9b6d5800db6ae406e32e22d9a171ce3cc52e751853c5a8aa80cdff25dcccbbc9bfd868fe7bda94660c9fa4a8c014269908b11ca8031bb7c181683 (by decide +kernel)) (k 6 8 13 0x3143d307699fcb50654e2919c1c35e17e88ad4c990f4b85c2fdd097b2d9c74c0cd4c8686a6489ea6f445fd6650654de9e3279ceb08b45ba500b479a0de6da9371e413faf462a81ebe77fa85b75f6a4491f0b5074ce16099538c8f10eecda986d9e32aad7ae02796ccc9ce50ba003bb71276503b703cf2d9e0d66d9759b65c6999739bdfc3e04381ad1bcd2a2cd10ecce844e07633572848e6a65de9e8dce17af3 (by decide +kernel)))))) (s 121 (s 143 (s 107 (k 6 8 13 0xa4cf73aa46992db629d830d7ac8b548d7058ef445eb31532e8ac35e9411665c96cb414c8556997249e0e32b52b25925871f2b09a17a8cbdc644f96a397e96558992d38ec6a264f1a60acd84d0ac0625b6d5db59b017b44fa5085e0387958759bd668354ec096a9e4614335eb878423cc968118665b258f99e1f64c783cae6bc7132c4ea999a89b5da8e99b259379b0f7bb64c963933c15a864f1cbe6bb5daedb2b57cb0cf9db3acdaa5411c4e03d5458a49c46836459257a5a13 (by decide +kernel)) (k 6 8 13 0x42c53942917e58bd008c9335ca15f2a0f4b31b2ae4c38cef35c2917acd66cb9c4d15b35a112b5204dace5677d2718568a67964c9159642b0cb519e8349aadf06035af43ab299d0d7bdb69366af021c2b4b11a8c06f01239b2c8759f666fcad6895939592bf32560a0c78332f15bd86e0c4ef5ab7056bc9b989bf15bc4684c5131e0e2b656c89615cb8a40263d4f42361a2756e042e60d06790564e5e3ccc0d33cb830b580d120afa4834526e035c684d9204c185603 (by decide +kernel))) (s 139 (k 6 6 10 0x72f2bd6ab7b82b5ef6522665e041a26b2bcddbdd62be7cbc01501c2def65a27a920d89ca9045038960a0d51b8c2b (by decide +kernel)) (s 142 (k 6 8 13 0x620358627d27830cbe6b21bd7e3e354c78392d26ea8ad26e25853566c965b7fb0513f4b4592f5418893dacb48b3e62a8421a8d26bb0abcd30ed9d177b58e55c44d613839ba45b705b312c2b25af789eadc1417ab953d55270a604f9ac3c97e515f2c5e8921d17c5aa5dbcd2240691eb581eb12d945568c776745d65150bf96278570e64494b5b8d305a3e1eac8b654a18ebe1ebe694b4b265142a422eb5ad10a7ced2d6295198c1c570345a3f8926c1765b83b5ca923bb189f96937c524c5de899d46fb586ece0763 (by decide +kernel)) (k 6 8 14 0x5a92b0e8f25bc18e1592b1e0829e9f33c048558f15c0e144e142985e6eb31aeb415f0d53a7aa6cb953cad697458968eb026ad680b68d3a4d77a3e1692431a69769b54e5eb480799cda48579cdc64356f8506ecc8996d95cabab3e3985c2b791626106ecf0fb6df13defb5ef96c9c3f289f4c0acb6c97a32da67a2e1643503b32279913cb6b8c1264bbe89d9d2704570311a56aaa0c3d39540adc063b66db54f6dca9e9e9377d112d1047a8ec698f1f08eb0c78381d268fa4f57d3db6a9ed9d1e54f4fcbcba5a9d5bc0c4bcce6429a321ab7e9d2b21a5b7584596d8a04c4208b5c0dc735966cf17a248f27b2dcbcf48af483246bd64322d26e0e8bb51e302ae0b959522d1eac4185be7cf44aa0715a961354fd952e56e0e2f85b14caa9139170a5eb590e8b9af8b (by decide +kernel))))) (s 125 (s 97 (k 6 8 16 0x1e70a56c0173a65b78f0a9ac26831083b47683331d1e09ca5275973e141c2b878fdce1604c498a92e5342665e9db14967983cbb32da4c0a620104992db65571766c6d43a7d9e0cb7c74923ed6771a597d93a785d6498c4e4b378015eadb3d6f307951e8dc7f596d12f84c474aadf1d8dc257b9ec89774d9e7402fdcc79e652b73719cb912106804e26e55c7f4723aceb0f261d9f66b3e60e9be4f31cf0b9e749421e4f375bb2c2f623a4a908f36dbf732b026f4dcb (by decide +kernel)) (k 6 8 14 0x1ad42ff9fa75acf17d4cb9a66c7129335a9584d4c93323be49bc383e592eab4ce1f8bd1c20dc16b9ea557f8c09be752a1a9b831b1492d1eae5ee1094955a86cf8b0a70fd02df3b0e3d4b8548d9ba6c7ca0dd845ee5b1304e1ccb94c9882cc93e782fde9525a38706ab613f7b2a5714e4653589d576bf7e9d952b24a8df683321c35783729ab9300de2b6adf267bd3c64683321f1745c25c8f30c538bc26c5246c4f564e0dcb1678d1f25f7a64fba670f92e07b9d3e2825ecf358aee322605eae590c2b74f5f6762ff90adeb (by decide +kernel))) (s 145 (s 119 (k 6 8 13 0x1d287d5f838afe0b568704cfe70503a13fdb44ab8006238ad163ba50ff18d64b59f03d402d178becbc01c16a624d730cf0a7a4b001ac70537db564925604cc86040312c29dac9e07b55145ea6cfa3d73050e1f2982a1e0a4b052a6aa056580c4b0c86648df79419c189f636009339badeb30100b03a13acc15a8972cc900f99bb705aff1c290ec65b6b9793a6970f8df3478160a1c865b6b9a5e014390ec6f5703a1c069f7a2c0b23d88ccb (by decide +kernel)) (k 6 8 13 0x1ca37f28970b75e5a4d92d546f52418711af402f37c0d9307f2cd293066ba04ae72a404deb74a9e5b7d50f24f58968370e9992c6b62603706ad1e60358679c1249581c4f49b872af3962fa04b01a29c2e4b7c89e24fac52081302d4b058bc49d22597fd4968c94098adcee0b0d49ba5c5b7fea492b9ac29ab3040be81bcc84933d1f1783a4a202f65c6bc1b28dea44a024670fa48d2114988e06595583dd6136d5d9c64b3e75e0f21d1665a2c2c940567392145bd763 (by decide +kernel))) (s 109 (k 6 8 14 0x32417c01c49fac9e2387c69c47640784a5aadde0ae0360b03d172402964394f509e0f7739b040a9321893166cb769a349268b126f7381b1cc6e9e00dfe3abd06c1e73e3b58a066432dacb7ef1bf69e5b2d81dd6cb46f8a63ba8906ff188d8064d9f03590eb3f7bb725b8592d12775c960c1c56e16aa8507ebe33e52589613449bd7634cdcf616e7777166404b0bd9363af65125ed12d06f5daa9220a13766991bd012fde88366f75d624f944f6084560a1e2f20d98552d0b96da6e148b7ac4b92dcb (by decide +kernel)) (k 6 8 12 0x20b5e814865c456a9bd498100eacf336bf73b2a9feb7c89384850914fc2c52d453825dfbbbd2b34536605b65cff7a2e8d96f69032e7ca2c2b74fd1d243a3c46ab55bb9775e978fde4248163c5f57ea44f26ec90ac0e0a140752c866cdd26dfbbba4dba109980daad9752a75662cc898ad4a9a0419052788d173d1e88d2d00d66e0445c648fa2d948f13a8d599136545ce74dcf33dca5e44dd4491c2d4925ab3b1bd6cae913e1464544fecc5599b8e8b74f1cc385bd96a51508b24ad75491e54d11ace9ab3553a3b3ef00f903a9365bf782df11780c09ee54b9314ec0188e3204a4aa9d32260bd22f70a4b2c16f816e75d55c684d2bb1dd703 (by decide +kernel))))))))) (s 126 (s 121 (s 147 (s 103 (s 101 (k 6 7 14 0x637ef1a06e29a2fb46922d6b054c8301da61933151e62ab7b072613768681b8e4896bc532137c52e71c94b13618b3f2d32a40234b254b8a6c77e66a27753562c520315b4ceaf4b6cb1935208cd9b653869100cdc6a31cc718fd59ac710bcf1cd332481649ea75157a62914bc9a4dc0680dacdc53654afeb4594ed639a6edb7c9c9b139143e1badd265af4bc4267e899b0ecb (by decide +kernel)) (s 77 (k 6 7 10 0x352343bc5bbad538e4eb9a6c9539d2972a39a3f16db62b957faf8643497a8eb959502ecb4cc1f65b5ad66914910a5f9b0db2c0bd4d015f2df86916fc3b22af12cb48bc4d962afcf1fd6bb503f053e7d8e0fcf1c2d13c11789f3d97c5833 (by decide +kernel)) (k 6 8 13 0x4a9b0ef0496672751b7a261d5f4a5b58757d0c32193ad03ad519aaed5183360f9a3e4e436ae954f63830dbd1029b721f4da2baa536f44c7aaec9c29d03183e58e6df532321b57a580d9490c58096acd22de0f5ab4f061d162b7826782936383015cbf1e860b45ca4af43aed2be5549b0dd6abaedf02cc19f975584d53fca487967e035b134553adf4a5cd3c53ecd16c6c345898e0bcce8b453a060ad13db8365b0c554eb7b0a2c144e0b14faec02a9ec4734b02dab94f9f691cd11f945b0eab31b89daa2c0a5365c5344d6beadf3b7bf0724df202cf12a3bc81024b6d96f9bada576952e89a2827c8098f44d6b4562b154d42df6f7e0e5851306635993 (by decide +kernel)))) (s 143 (k 6 8 13 0x356bc1bd0d13a3037ad1474bf3d869bfe29c2d1acd2224664f1227862365e0cd2b91186d5ae321b78f243271b68356d633648236199747a3a7c065a65baf0c325433ca6e0cc963c49772ae02dc951683332f00d775964cfba2f775a67d2b0327d5a25dbbd6ea21d8cb48f81ae4cb80cd4e89701bd8ca6953d5af539cac5332dab5575a691055bb3c1a0d1bbfaa9770da47bf0c8828caf68fb78a41c78c706133bc973efa488d4e3c9182ead1057bb34190da623744cf217bb45b77d940de8c835853 (by decide +kernel)) (s 83 (k 6 7 12 0x12b630eb409f246ebb6df1b72bc1209ca6a5a93619a432d5c47a142d0e489f8c5891f64fc527e953d4be5361b0dc3991f9e74a10067458254ba254889767a7a2debe50c996190619f81cb149d41783d8eeb448b0bbb5053 (by decide +kernel)) (s 107 (k 6 7 11 0x2b74640b2329bf58e46935cb977baa8dc61b5384af5e246bc2d62b4d9a8d7c533e43569cd867962078f64d7c9c860cc4b45bc7c1092a11e7bca537ad1fa5ee88b1d786d5c8dd5498ad7c9e69aa55243a1c2d2bfced4bc91742d2c59730ca82e2504665bb3 (by decide +kernel)) (k 6 8 14 0x14b53b78ca9f16f0c87ea4c2e037466c939b0178eceeb1c83776ed37c38db20de46cb436a5e535a899b8a1b2715da32da9d9dbef124bf471f196c92bdb66463906ecb60bc4b0c998d329a4bf73c36f82bd94d266ea214fe2468cd92b7be52f13d86430a66cd96c029aedf0653646f4cb416bb705ab475c0eebb18a580ed33e3989f034d68e0cdc6eb5a9d6dbed12c5f13add6a9c4703bc99ea2fffd44ee14fd73975c6be2649ce86ecc76c177e3ad453ba9339b274e5bef268511374e410e868b7abc06d01014c69bb39495e23429474e6b50365355e0066e3e572e8a347ad7825c0d0a1cd1a68cfcbbca38776f74e86bb7c0f5e5d8d14ef075e39f131dce98769aaf35fd299daceb94a9e556954c93160526988dd9f5683 (by decide +kernel)))))) (s 153 (s 107 (k 6 8 14 0x22de5d3cd7b7b4de3b4ddaccbc50286fab0008ab09a07d33ebbaf52091c52c5af34562a67d6a314b4d4afc38c917db714b29cc59f17d4f0f6b0af14affa75d4fd4d3478a5cfc78a5dd79f4a3766fb4af0a1ab4f9d566b4acb217e227af3c4e6486c4f2c072b0360310b2c42e48fcb62e540bd4f87dafb5f9e7fe665bd4933c9f979e1ed7a97a311f93991ad52321d97f58330dbe9925f791443caf7dafc78922e3e9c544939bedd3c5654c26a130d8625fe3558615735da67304d869a9170cab24f9f39826c346966f0d0bb1e274e2580df6f9df8aa65c46f9d79c57f58322d25cb38d639abff6c80064d7bc56c5baf1e4eeb6ba4f8ac737c0dbc726783c55262a90b9a579e55f465816c3 (by decide +kernel)) (s 97 (k 6 7 11 0x3564f0ad3e663325d24322763dd9c0ec73914c73d54e592d6eb27867cf03766e5badaeec5ac39b22b3627b9bc7faf568de1941956caf9e139e3f93867234c823d5bf5b2f285139952b3202ad6b7cfdfeb644cd5a80b995629c3cb053b5071ac460cc0b (by decide +kernel)) (s 95 (k 6 8 14 0x55629573d8bcf4551b73d5a9ddd4ab59a65b7564c93b2fa9d7877913ff247d678bc4f828c06735cf6e429b3fcb17bbd929d12dedb2fc88774ed26ddb95b48f65933157c910962bc3d541c4c475e0d4bc5500cf751cb24e063030017acc16909a2c80c098b87cb3454a5f490e06a5d8d954e8366bf179e04dce958bfe619a16a36ef297ea040b5b8e73eec4f2d96a94735ea9462fc32660345275e2a1f7c0da4cf86937db81f8fb5e0c546f14911d6e0c6b131707b5f2edf042a02d3ef82b3152eb734c16a960b6a8738305a54f87635ad94fba07c90d4ea4842aa7a1036cc5deaa1cbf221dd3d4b16a699928e5c7a9b2c06636c94b42266cb14db58967b8266bb5078a5cbe117832582e934fba17ab0087cb038f1dd8b6596403ef800bb1833 (by decide +kernel)) (s 91 (k 6 8 12 0x1320ade4cc1e5af729bf7a9cf30752ed2750701b2a47c0166b5aa89fe7b0c066cef214320cb51d18dcfd8b375b4afdc16f9e2ddf803506cc9982740cc1b960d372a08d32e658ae583fc1f974a4b5d69d621d9c0ec74a6a231513ad68f50b8d78334699b656f06697893244c1e892e620798a4428c074a892e6896a61b7319a337ab65a88336aec64b4e9d6f1723d4e23600b899723df82361a5cc19e0c0b (by decide +kernel)) (s 103 (s 77 (k 6 7 10 0x3ae8752665c1511a9dd46f2e08f19ad1cf9febd5a544a544bb02cd69533ac954f235cf6544861334ce372e1d69986e99e3ad7b23af6b5ad33c780c49717bb17342a2755227e173b2fac5466e529c8f11da933c495604e52d3157536661b2e605833 (by decide +kernel)) (k 6 8 16 0x1eb7b46b24a9f161e780d79e28cd11a34cc53f7881e00d080bf57db77f52c17a9e40385a3453cebe1aa77aebdf86f0d7afe464f177c58cd0033467633428a4469980b29a7893232d70cbf5b11f32e674a74202c5998de1bab6dc6bd1aafa8061fa9d6499ae4ac45cdd4eb51af3a5249962e7f79f72029003cd080bd2e522cc3de465cf9cde95f2473e30dd515896b3ab4904503d96c3e66bcc520ce099e3c15276705ba8031bc58130c29baaf73bcc6e883c19a2fde84a46dd87559334c8cd01e1f7c98f55bedf3e4bab69a6c3ee0b243c6262b4c98d6534e98691f705a5bbd6bf92cc981763 (by decide +kernel))) (k 6 7 13 0x25c38deaa8792ff5648d8345ac18dee5b4d804bdf2f0fd52154b3e836041392f59ef0c529ac56b16c71aec6a341c5b8b90bebca6baa9c5284e01993391b966a6420a70575a60010a34224971cfc5d8b3c4afe99ea7a5bcd4cb280fcb14817c457f64b8c49170dcbc192babf3ca272cf425263fe78b56fd621464ccd9853 (by decide +kernel))))))) (s 159 (s 143 (s 142 (k 6 7 12 0x25b28512b2a261a4d12a263d67cb9d0853ae16f3f4cbdb3ceb859439d60b7d8c97b50747acd956690aef9c1c5f734ca8e8955c1bb7acda0f8bd5ac7c1e7acdacc55dae7c85364c0c2b8521155dd8ec350f654c5aed30b5dc8b76623 (by decide +kernel)) (k 6 8 16 0x269bfc14998929cdb85781bc421af26f4c05b2c52e67495a5829d2166ae7760a444a5ce0ccea18b5b0c426833604365ac16829d0c54d305a274b5aad1d8841ad3add98a56acbc1c5779a2ea42e1d08a65297183732c99742ed313488b8b5b00af73798f4cb4299930595e210b5990cba19663bde54f9ca3970eb8bbcad3b14e23d2cd68962488449306f2b473a10ecf0683f5455a6e20d42e984ce9641f75bdbba10b381b49e014e860af341bd97830ad94af65b25ae167bead73e46ecd13271608eebbdb002fd5a2540ab41b6df5417394c62c16cbd0ccbf2d86a84a636fd32dd9be4ca4bd776188e8b (by decide +kernel))) (s 108 (k 6 8 14 0x1525b4cb44bd493c5531ccca79da50a7b96d2db24c4703850a16da526eb378715af33cc733cb8f2e99d2c5e8ab372b33e8b4055fcde3f945f451c2da5dccb2db4bc78be8a8655c2e1d43cdc6fd4a3dbf951643696cb6de437fb97332e154b88ec70362cd6284fa7a52ae3a2a38bd0633ca2e8654d66d1e5b606a913e016d40899e4965685432ae960f0bc22fa1f965b6bbc1f1347bd789a3fcbc68faef0b0b24ebbd0c8b1180cc6af14feaa403cbc4a9a58ab6d0afe7c178ad78d5e75d0c545406a73ac1c5e0a268663796f3f43539cda183cb8ad0669460f414883b1f16036c02f7f9f62d305ed355deba1a0e32bcbadcb (by decide +kernel)) (s 103 (k 6 8 14 0x993262837c5f0c3b6d4c423cccda2d4b4ae3219e622d5780a9936d8c701f976399b4796d5af1b253d2b45e68333cb10830c06135161947e0b677b68f2a735e8d54b884aa5de99a52f714d5047abc20ff5c0832ac13e44b292aec98a6898b7a1ae2eb94dab2b9362e52e72e513659667cc532a54da688f6b065b4cb65fb483550282a64315f216fc23814d6b1572e57e26522cf131cc29a6df21b252c4c864abddc829956278aa7ae7459f30da979514ed5a6d26f29daceb1b144cf6d977e7434949fe542aa2cf996dd3f99a0da279e76d90a9f9ca9d6bceabb4a29b31516ebb6abc781f3a2c06c3a18ad03826dd780c1ec0299338ccd6970378e4315a7188de3ca6aacb8b3cb6274309a2b4c9d8f16a98964bb4d964b5e0f8b (by decide +kernel)) (k 6 8 15 0x4cd04cd072c2f400944e1ec317a19a5b99650edc44c52c31352d49fac650397616b041e2c2b9b7b4aa49bdb7f272d0f1ccd1cfe2456261b73b4d5773ed3c5be606a5f2906e4def5431539a6ce3ed6b7f0d3ef6c6ef64c320030acb20de7c1e2cd9f29951d2a3b867c818c4dcb41be436909af558e54f12c701e9e5426e5e408f2e2d61b5b6f8f4ea34898a1855e2bf0c806c3a1d1625ca4288094e6e5ee4c95474705a4dd468018572b954700e5a304a3dd0cdba4606f5d8cd6d7333b7e64b981f4a884bfcaf3c5b9b6443428b980e060a8b1754454c26ced62cadae56bb88d0685f740b5065cd524a6545b652bb9aa2b9953a1ad6e3 (by decide +kernel))))) (s 127 (k 6 8 14 0x59c583a57d22c1f494b626993ee15ce429041f88b36c52cb237baa64f9a660615bd321ab59d613481e60617ae429adc275cfae099a6f34741ceddbdc905cd2430ac19b8d13072ca9ccff3c066a27060a91cd8641bc46c8fc7f594d62739fbdca97ef11d78edaad144f9c171ae07393ef35cc939e399279d0eebfcf10e48b5e7ca6e53426be0689c5c935c18d59928619a523a941ec864aafcb41bb3a516ec2975bd96ebbf5c11b14cc80a7df141bb17b67ebadcc955a5679becc5dc0cdfbecb603052173ffdac2abf3fefd2e969bd97a55a45a0cd81f36aa18cde2e2b (by decide +kernel)) (s 139 (k 6 8 14 0x43d6a16e4c0af2006dd652050bd4ab6f92252d86b97a3e5e9b5ae4698331543f150899f0c8056035af4c9f3209916e64c4cd2a4197a68345a8b42f7a6b59d64b997a01a8250be878b9901cad77ccbd412bbe5743066e3bc99e15c06bd48d13e4a7d298d53dab1669936e4ccc6d0d3299167d5a0dd982aa479b1729aa73ee159cd6503b71462eee9b29f720178b365a15f54fb857431ad96aed7e111d17132fdc549765dfc9f5f89d1bb71aeeb (by decide +kernel)) (s 151 (k 6 8 14 0x128abd6a3561986d2221fa61bd94d4cd559aca9de5effaef680d86f97ccd602f3e721f583354f1d47dee34593a203c4c5754f970b4d486a355dbc4197f5bb344db1d46ba3cd99654f5ac6c953038b2dac72a6f953df2d7f02145fd65366b35a440c35ac37dbc325604301896e02b8cf1ec9f3adca895f9e36182d52a9937c90c16b36cb699e2618e2d2bc21e96a379a53699f7d1623c4f9e8f6231f1264ae59619e0a066d9695f118d9db8bbd2a662abc39dafcd8f4595352c66d1ec75da40c8c7b2d9652c2ab81b2374a46436510c28f655e664d46ebc335a65d89d580d3397b8252506695be616d268b0a8a7f59aad153bae2b (by decide +kernel)) (k 6 8 13 0x329f70a3515741a14a6719ce703429c311b4dddbf88a673687168365917c50c98993b7f2e1503a2c328346b94d9ae43918ed20143e14d73d1d4b16535cc1bb9c07030ac66d67d8f47b12925e6ba7b299353a03a7c92d16fb4b82cc19bedb2c24c30192d2659d97053ab2f55b29f3a4e2659e2776bf259d930565b27559f229d0d3e471c48e8715f962b17d1628928ce92f9cdd1d7c9d37428576e034eb52dd68b8194dea32da6fa4eba7b2da67d4d47c5a4d551ad04cd7e76369bf97a20a79b441435991470363395e43e7178570e7280cba19b3 (by decide +kernel)))))))) (s 125 (s 107 (s 153 (k 6 7 11 0x66fbbd72602df7d1b1721897cad5f34946a77d1933c192b7755b09766e37cb71c5579922457d265d190d174ec4e46ea6a24f1a0245adcf8adee7fbc46d0f462374e9424cac66831802a8d2d0bc0e5c03246a8d6f2180f1060a466bd05985286e2d639abcc8bb4cba16c362e2b55b6fba8f3e1dbb71399ed518b45e598a85b0e2b69a25c18e0b17805898685e8ccb (by decide +kernel)) (k 6 8 14 0x1699235058af4e0b1088eac78bf4725d560c8f3e062b4e7d190c956ffbc954257340adee20775fa58f17bd1c1b286490532ff495a38bf162f16727b2c264baac92fb629e5c0c543dc68c874963db88962122edfbd46e9f89baad35adc77592d510c553f28cb44c97c4f265e3a35adc68b0494cbc94fb990930db9d0d3988d93b2d060510d9543b08e658e4739c5a67b6cb5bdb975873 (by decide +kernel))) (s 97 (s 147 (k 6 6 10 0x16e777391785a0493b962913c53c00b023a4cb81ed3da44c5b9902d05a44d69c3ce66bf58422f65b8d6b8573c40107304d237f8163d48371833 (by decide +kernel)) (k 6 8 13 0x1c5d55ae56c9ce0c4192adee735befe9316944ae75bc0715e8d26cd1269579b64377e19acd7352afd786ece1235c80124f140cdcb658a45aa52365fc956a4a34f69538d462920e2cb5acd62f654183314edee00e14cb23e18166973f51aa128e6895153b8d6b39b55e9bbd7d57af490be86cb3aa91e2b777164b7cf3d1a245267813a542d94080cc72a402364e8e35af8b8add28bf7b8dd34973fd6f4c89d27d4b84b72b76674127f24e395201294f31cdd9cf3c9aedce874aa05db875c592d1c9d377022d795bd372d46adf54163e5d93cd10a81b2b29170662920dddc2d63ced7a136b814d96811cf11335c61372f644e4605a73 (by decide +kernel))) (s 103 (s 153 (s 142 (k 6 8 12 0x2d22dc9bb4496196893e01e2969bc324d98dd2d33c36bc19ede5d3a8d02cb9f28b0d9f29d741e5ca48acb84d36e2971d13519933da4dd076d9273246f31c62bc0d9a8c86691c8b314b905365c4cab09adc539935215149b02b6be1853c42fe55134dcf0bb5d78aa2ddaccb1cf0c09833b49a466ad689aaa5f2d4b5db579290cc8a36e62a04d9967694cf90b3aa26e14df68b753fc7899752a26bb406f0ec916ed34cf9643366c3 (by decide +kernel)) (k 6 8 14 0x39ab7f573ca77bbef500b73e2c73519e7abc714b4503f10a01f8e3d4e86b5b7335b54899793c71d5c6a36db3485eab7324a8d3ae2f294bc5cff78934bfe78bc48c7306e9eb5f7b138d47fb74427cb09fedb4e138e317d99a6daedc09ecf2b79b8411946b1c03d8bd5d1dc6e87334091c1c837f07595c5b129683769c9c7c5f20216680f25c519293fc98a7d7771b8db16c36e7059ade1b83f63d33c5f975ddea1a78f958a54100a137c1c5fed353ab2ea7a58164aa7fa9a7c92ed22628d62b25ad4bb7eeaa869bcc32fa9a0a1e8e79acd73a9d09b6a812f3369b88ed3e0e80bb714be2de6d704ea77384d53b08e76926170976986dcd8b4cb8fad96850cf13817458a39b7313225c2e452019a2782d6e3a1bd3 (by decide +kernel))) (s 159 (k 6 8 13 0x1135c54d521260dcf53fc13f96a35cbb493751a2583c551ae58b392f174f8a2239b899b1c52cd5cfd1f992d0bd4aede2ee5b1db990ff2998a755a2e977149caf074a5a36449f321cddacf22595f588c36e6db6af3bc19696e30d0b51a844c7c8b0bbf530cb13656e257eadc3af4be2fb2035c9c750745ad16e1cc946b80a62a943622d2638db843a5cbddb9ad6165b627155a25973bd30d6ad16b2b51e2b6de3f2a98e31c8576e7c3b8dc160a2960dcd068b733d6f718978bcdabd4130ebfdb85db8c4b9cad6ba58ef4afc6262945ab4d8bc26b9b7361cf3e55db7fb410ea8942bd534542e61f146a8d02f28298b37a743 (by decide +kernel)) (k 6 8 13 0x1e688d26501a38344e958919407e5a8d0181cbfc81000499e4a3595800c0b3277cdd5f680d4689f87b7201a5358f720183f2c1b5d8315c807962ce4b51aa12f5ca9feb14af464a80958684a3546cf7ae69451b97d989aa3429daa79dac36e605e3b992f3c5bd90ab851ad7696eec351a4c51c30190e668974cb77c506695b2a65bbb0c060c961c18afa7ccd266c3d1d2966a23774215b33459b2c57d2d4781cbaaed4a6b9ef45ac162bbf335d3e2807d8d1e4f772cd679954c7a60ae006a36502a52bf2a0f153a8ee046e4f372d0685703ce6b9656f4d9407c364c5241f7400b3c92653e72ce923c9e62b71c4172029b4d061f7418335923e203aaace6ade042506ee301f9743 (by decide +kernel)))) (s 95 (k 6 7 16 0x222dc73c5cbbadf35c09983b7a37e389116694a61943ff2878b31075fe78801b77678c112f27ba81e29a119d2de2f94199b7b2cd21c61a07506dd19a0c958ba07cf161df0e6a036470e87f9c3df74e1aba871e9f2f2df3d1a3335a1f29f726270d439f16a371865439f525dc4bc74ee4eb78b13d86dcd7337ca64ea364b779a51aa361b2833fc80d62764e1941b80f8643 (by decide +kernel)) (k 6 8 14 0x1d688d51ae94e61c21c8f669308ed93572ee91e7a5eed902cc9834d46a7384d96120737ac8b8ed74ad6f7ba4183b74f14eaba5e3e9740cd91d0c3994d54e9069c851ac952f5687a3466830449822b2d6bf1aa0043aa78e97aae470e72772dd2eca5a1c93a9c18e32260d5789a6b78e4921b732272348f67825cd86a2e4e39811820c0b0a66919acb457727e80e68b4807784b1c8e8ce4603641ad32f154b474f7235201dd1467c5a8f52895ac958bad23301853349a586e1dd426c932676780c26937b3d8691c4ea35ad334019a33419b3 (by decide +kernel)))))) (s 119 (s 101 (s 145 (k 6 8 13 0x6a5f3a7d4d1200dd3c4b926e1d8bb45557c9e306771586df1c351d24a699714ec122a9f2cb868580d63ad00d8af187e181c36b1fc2161348f7e2a9f3456f41aa887cade33bd2ef9f0d7970469723248821aed6381e2f7483248e319b0cfc35099a8d19ba5198bfdf4b99e65288749e027c2f812685e2937864a6580d46f8e91322b6493eacf85e944319a5c02d861b7962bd4d968a0465ad6034e7891c95ff0fc319a47bf14e3982e2bc482550ce6ea3b58be198c532249b0cfa7600f864cfa68f70dbc7b23a56f8bcc9b2f86ad47232563aaa16f91e6f946ea5dd6ad25623c28c87436e98b56935cbd31932078d5f332065873 (by decide +kernel)) (s 153 (k 6 8 14 0x3cccd03d4f6a68b60f90800f53dc6c1e82156f91a8c464b83f16f87f3f1f13133c039c8458ea7c5714b1c0b8ad969875a98e042e0802d06037503880ee1b616408c0bd2d9315d920cfce03515ae4433056a6fb619e5d564b7b2426c56037cf21b0c36bedd2c5b8a7e98e4cf070c064ac5c162b2563c3375e380d067e391641cc1f3c318e8584d16e1b79991efc4149e180a6da956234b3e61379bc8c945b933ccb2a935db0dd2b10d421a8dcb (by decide +kernel)) (k 6 8 14 0xcb54f22ef34cf81c29314f4cb2b108c552e0b12d2c0b49bf942d26a9f14eab44c310f44a96e7d54968a5c03e9feac7e922d45b77b26052500c8f0315a0ad10c0b4e6e9b57dba5c56134484804c765b04c36b120b266fb443a6996cd11a69972ec5e2bc570d9626d5b66001665de49b822463c102e9715d5715f15f9334a6bb18f11a586d72c99b274f63c36c539665b64045f55c9693466c5f77f24e96c5b966d53a904d53ad62393c26ba47ba93130a05026995a11c5321873 (by decide +kernel)))) (s 85 (k 6 8 14 0x14796705421e24da2c39aad1668b648c08b84d22eab629ae5b2ec82e4b0e6439cc9eaa4089ca6cb993472983fa68b792ed61965f47434587ce2b15b337eb08b58b6187ccd96ad78253fa6991d995e8db6d969e1f3a2f7208b78be89f8766e4cb90e54c805a0c36a50192982d16c9fa27bc322b464f8ae79d1d161cdb6cf78606d0bdca83793e2adf3cd16c333e7eb6c32826df6892b1ec6058d73304c96ca7ce8bbc86d42765122bb58601683aa7433da94b6e3487d2d1ec05eadbd5e88af726963d0a2b6cc13b334b1d36bb3d6e692ac0b4183621354a1836bbababe96696278a74c5126abbb56b0389608173a353b394b510c522036e7314d67c4010068ad98604ee8605a0d39b2ce6d9a374bb06a4b94c3066c8ca6c152f3791c9729a665f54c1a35dbd5c561cf8b (by decide +kernel)) (s 137 (k 6 8 11 0x858bd6fcda74822bbf341b241b5d83358635d8d26c7794b1ecb72bd08362f0195739e2f866a0de0a9644577e6e90db0544cb232aed7d647c5f0c39fac11f2d49be51062de26d286d5ac182b746d18784c168ade230cd41988ec6834d4d6e76e4e3bdad1597f40280e12024655f0d19badb3f041a77f8a6f9b4f904c2bb501f9b08ce96daecd6c538f335388c51e8fb32a39e186d96eb5cf3d4e9e1667ce2b55500e9e4cc142ddb9ad02cd6b95b759a0c8ac3692e02ea9d2831d967508cd0783 (by decide +kernel)) (s 153 (k 6 8 14 0x35f4ad4330da5360f11a57993af559ad421b0d66f8c49bcd602b58e2305476bc9784d151586ecf1e580fd44bfd1e54b153a7835c06a7cd33273af1b6198b320b58ad75f390e26c301c0c56f9e0b95f09c4dbda47e0c31274911b2dd1f58ad5a0db54d15d9fccd6ce0ff3e1aa9d45352d96bac13f00cc39d2831b24c61e6468068afc69ab3e7d3256da00ea0b69c43e58c874960142ceb6f176383306e582f82601d16f1edbe8fcade7cfa90b7ce9cf9d583e2dd3072c8b72c933c003dc8b783a9683 (by decide +kernel)) (k 6 8 13 0x3237b9fa3f3a14ba255b07d037c558d26d9d33b5c6bc1c882ce29e646ace5b5d363aae4b01a0346a4f81ba7eaabc90df15632cd805a45e298b34c8d41c56b1e8be6d638f31bec6434e77b789a493417c093e2ee90a226aa25dd2035db85644f1224639d45fc4eabb53a0db14b5e6d8bc48c321c53fdaf95262406365d9aede2e0c7623c5d49e641803536bf3619d02f8c49d576955822ad33b789c7b9321874b5a659b92c1603479c4d864392c39a4d1ae13932f39722ac17868592e06495704d2c1be04bb0c95d9da672a4d831f4a945bd809342d39da65586f95acd70033058259ae991acd01a1783861cf8b (by decide +kernel)))))) (s 107 (s 137 (k 6 8 14 0x32c10199b6cee75ad068e568b5c86e70ed406d861827822eccd618434e24c09fa6cbe4c92277d3825178e09509cf46b5b8deb4da8be781016f1dc6b5e24fbca9f716457e91260461ce780118f85fe946f1d46dbfe6b46558264b33c4c9408c3067968ce54480b5a983751ac33cf9eca55f0c39b1369ab43e277c5e26a4835cb9579b5af12f1264a2fc5c56cbd1169b2402773e635e253b9f79596292d3e1ba5102c09b4d2af17f0209445020268a04299a7c0d408ab5ae94dc9111c1397cb31502f89b8d6b15e00714a704683506e46c94ab528cc382cd7324dc6ecccb (by decide +kernel)) (k 6 8 15 0x3a80d2d0e95aeaf21d963d5e41398e5284a4585ee943e1983006b0d25d44c946a48fcc8836aed91aac4fcf69ee6484cc8969d6d66687ce409b0d19da40fe9638d69b449a37655bc7fedb64b654e7037add6fa9d1c0d32a149016cab7a2ecd39c0f156816997c10072b44a6116b0ae188ceeb74b2d5a6092a2166b2b84d0b5b8d102f2a2166ad6e36dab7b9c39a365fe8f4849371043020e6968973c3724e1365fad13a4b7b9cab4677588d649bff4e1344b890d37acc3a25dc2de4395952a7f4e7050fa22de25966495375a58937573830869cc96ef73aa486c0d174f8492dd74b1261cd89913 (by decide +kernel))) (s 127 (s 97 (s 149 (k 6 7 11 0x166d579afea778135bc522359b97169d689cbb996b4f32747b4b9c776a62378f85c271e03349a639a334e216ece156935cc8099084661c11a3575bef9cf167b4469cdc685fc48343909bac9cfebe1c6708942775e3c1702aa70b0bf7e536da44c3988d72eedc725c1175d068d704d39ad66b4920791e23066e3 (by decide +kernel)) (k 6 8 15 0x6a400354ff2005699784c9203f22a7df0190062b845ac2bd5b842a530a6d67e980581c470c026334c8a845f26882586605b8cd40ffca160c8e74a34e9862de8592d4272e95a845ea82348bf5496349cd176f27b5039fa8aed0175afaa93837af510b435a33626b34d5c70c65a65e1729b84a669218e04653639eab2b2ad7237576f3cd39f666f29ba932605d1408cbb8fb2e34980e18ca0de47ea9c5ca1e64fd786b53cea9d0c159a8cd386b34466b7054b35aa11a8ccc99a513a4aa9e0a80c6b4e69340b08753df97940b33193d4a97cba5c546b4e6035af9469dbccdaa0160706604e73f7d0222a48e4b0dc04135ad569a646f3672f4431cc130183319bc3b20cf941be1eaa605b8f8b (by decide +kernel))) (s 109 (s 153 (k 6 8 16 0x29a1b41847b9109a53afc4f73a24774c156680862d0960b76030cb0dbc70648e59d1e9379cda47b29a5348f653659df30da53772ecf0988a1b2df1c5e079b536e0efcb32f079b609e7880dab5fe6f9e4336867b466a933392eb690c1ba4d558a4bb5a1e8c9205c7bf6689b17825ea9742f89f286d0102899f3618d6d973c1680de6c83be96080342ec6cf75259a85b65560604d86891eedcf2858e4eb81169aedbee94fd416cd334993523e6b58a8330af324a87ad789daf044d40674be7aa916d5250b0ac59f569b405af1df2d40039e3a95fec7f7b4fb255b596bc3454b92f5436d0f0be8fd6d76be8ea9a76a0386a4b58389dac1c32cb0a3ba5881680fcb6a60cdeb (by decide +kernel)) (k 6 8 13 0xa9cda17911d245f405e432c91126f9755bd4536db19b4dd6dc9dd9388934c992d52ed36449a3464dd2ddd0aeb6a4b5da516a296ecd96ba5d3f5f935306725ccd8175cc81479278d6472cda64b93ba58fb95a6004e4f1aeabf50512639baeb79d779206588dc9c7de4a2b550dab5a2a2fd68d66b1497ebc4f1416a167cc96993618d743f5f5a1ba71bd86a4c48f5a73750117f9f998182c02fb7c347501e78722b55fbc3801b835c96cb6df3acf0031edf497f5c76c8dd609d7cf61c56bb5d99b5860a940bf580027d9d094e9a66c76e6bb4062b1db9c9635d57b9dcc8e95a92796729a231e4f5582d5da645266e334b324a59f3618302b4cf650b89b1e8ba658e3cc6b21d53 (by decide +kernel))) (k 6 7 13 0x38decc96ca04ec9d7d901f976a47803aa573ea98170b1403cd7b501c35a35a05dc01e081992824fb9620de3ad76a05c4e0cd1982b40c51aec3e60cd018834e61b7cf051e41009e1f740cbc4dcb0583e18b360bcad4470c02e1b7038e38e5a3345d26214817a2f8078ecd3999743 (by decide +kernel)))) (s 131 (s 101 (k 6 8 14 0x3e58bd065b54c36bb119b9ecb407c4eb4d31cddbb53d5dbeeffc91e19c46991f0df2e4449731cc31f6bcda1c8f8624db68b7d3e80254aa66b402919a24d768851e29e907325e2c4b21ae7a261b9704696f9322970648a54b3270467c5816dce147bdabd133b51e5abd133f3c5982f7bf3048eea8c9c873bac99c38ccd785a6ae48cf4b88999ad9397310a305b97ede24239e4a8f234ccb79b40cf9ae5923c46a3448aa8dc6b13bce5ef41ae679adf2dbe47431e68dd72b471550f7c2d33f486ba25ab64e9ee443a1d53d4dde1cd144a8ba7a7a9d2e54429dcb4660a6d15a66a3ccd314e8cc39c5933066e3 (by decide +kernel)) (s 147 (k 6 7 11 0x48eb356f03a17ea40d2694e669200a734acc9a8de1ced93c0e87ad679ae033126d99da5597d0ee846dbff0bda60bd33e2df377d10af6c9d7219af9fc1d6cb826b5b8cd6acde21eed4f32f40385f5f21ae5320d47834deb7e6abc4852b65f6a735d25e85506752209530782c5bb7972ea47bb4060cd48599ed16f3c0bca9abe81cc88221b3cf8b54b9735167396a5d603e1bb3 (by decide +kernel)) (k 6 8 14 0x273b50444edda90a890670990f5b8f33c7a2bd68a74ccf6d7add9b53267f93bf482df7319149570af5f8b766d4d4b4505a2dc9449b0db98ed0ce9e35be74b99052270764304ca4b65a24e7ba74b85ea01ba44b4fd1bd6c9fae1346b60a9164d03c3767c5a17eacb4323c1adf32343e29a5e66284cd964a28e91e21edcd2d92e076bf77664cdeb51aa99254c53d26f943db9a5be5ef51a6593321b2db7c0a6bc4b2664218a8d7297bd520ce66b0df9a29970bd16406ddad2817cab9deb7261b44bb1db9f0d92e06acbca48e3464ccba1864aa8bae6451db68026f228eb5b9e09ba4c3e447783c761a17293a54d6ad956f063548d068302b218b36583d94a4af73f0cd25789019e6d9ef85cd49711157c72c80d27cd758a73cfab76775a73 (by decide +kernel)))) (s 139 (s 153 (k 6 8 14 0x59a4cb1e6f027aadcf12ccb2e53e7cbc75ac6992dfab9ceb6ce4836f1cca869cd1234d3b2405b364dd70a70356868329ac2d5cbfa8b3b7d49ce66902e0b1d0b32c160a6b0a6eb6de483be92268734359282e019e0e2b34b2682733eeb7830e689e8794d019a5cf9cf8765ebeac3064d615f2daf6e9f281d06c916f35d83775cff07bc30490b29a83501168b65980c2b39a834e8a68f38634d82e782b6b3f9429becc0682865370715f976903b82cda4062b75f48296b42fab (by decide +kernel)) (s 159 (k 6 7 12 0x324064fdef7cdd6a35f285e646aebb9d90d1bfd965a4ce6a1e42e7f74ea240d7751a54fe8486b7af4b25b243d4bfd10db2ef90aee76eb55050c29bc3dbd9097a4f8bccb9d6f16fb342b946be1aa47bce4099974394a1373a832ddf3999594967378f92202b5868b73f92019cd45b9dc924dabd6b39395bc4b8671685f67b37bfc5c143e7fb64b8bd12f5040af2435a2daa41d0fcb (by decide +kernel)) (k 6 8 16 0x129525722b4d5f00ebdc9d15e2a17f0d6b253beafb4da7c757bd354d771be07ab5c7ee37c3361be741d05e191af324364bd6c9d2fc5c92a6ebe041035549b44f43646f22ce809a9799b6ee9cda54c4a552691153f67d5a4d32fb24cbe93459dd6e6bb29d157e5f0a58ae51bf86c36e6191bf32191ac9772c29be7c57691a0a25f3c2b8d1291e15e0ec86f91a0d32d96556402fd9b822b92d46a27a8798a8d741be48a582f868402b7ac06999bc142c956b050f76e830cd5e010f1cb72c96b1aeeb21a3b5f36dc2b848d6f58af46fb6e14d2dd6682fd52543fe829be70051eba0f49f16a9ba8194d9be16b832ed5e815e2f0a0dba3e1d0e1208285e70141935d9057ca659c51aa3727735c5725873 (by decide +kernel)))) (s 147 (k 6 8 13 0x32d0a030668311b94d21f962dca6cd7096daf4e93231c931dbad0d419ca41894da9bcd83c871f0c95ebcacf3956183036e7308c7bb10995943b6542af89d288d618ffc15abce51990e4b059bf9787ea5534c71bf0197a3a4b075dbc7982cf38648257a39e0b0a715e2a1f2ae35bd560480672a9b419b2d8a6fcc1418f5f8f65b6de28ab9ad268b73242519f5775a2dd1974ccb65b14b34a6c8d19f9683 (by decide +kernel)) (k 6 8 14 0x51adb738e5c48002d06e658e9ced014cdc72a57a6f5499687d1d2ad66419bf0179b9cf0bf0e5240682cf51a42e17167831a45c03796665b6d9ac36c139026f50afb7df1e5234ea557df0665a8d050a727826bd19cddbd6fd632f0caac6bd79e20f15369377a60cf56f576a71d36f1c9be901994d7a20c07e5c56a933c36edee5d936f996ddfc0e8cc6816b0218a9d16f73fab03ad1b901660b4835771c3f2c2bb55a058aefced6cb900af54dcb50aaa7276a15c59dafa80caf45bc5e0f87c345bd0d8611fdc985745b831a32e86b978622679d24ca53b7f0c06b34f20dc52ddd6b018b341a25c214598574923e78f34df725ea7cc6b45b8315bb350755f9715a73 (by decide +kernel)))))))))) (s 108 (s 121 (s 153 (s 91 (s 130 (k 6 7 11 0x18853a8554f1c92fd3b80f07078bf93872c92e6a61fcbbde857919cd9af7c55d5b3452e07d587319b55801c3f5497296480f06a57ca071e60a648feaccb81d8c86ca546435427319a43539f565349735192c644ce690d01a070afe5def6c62a15cd489abbdca33260aaaa8b321a558f3398cd003cb1aabad22c5479a8f06391e75e59c181ef3e775b0732116a332c0b (by decide +kernel)) (k 6 8 13 0xd33b003a4d53b8d83f970c84e05389bd5c1a61579717e0e56b9073abc7afbabc99d405305a89b9960a07ca55e3ca9e0c0b62c26dd44d552a61cdf6e0f3e1519b70502e46caf2cd3cb4ad89d580c4b753bd29d5c61932e7799cab95a6e65ccf74eb699d46b40b519532274ba9526251dc92e3bcdee8efa9c025c5da60f694e787876bab32f5224c301d8c13279b1d695f03e5724109bc64971d68925f813f2c568adecf97537eb319cd33f6b9581cac9e0e2dd4751915382f1265d4a444d1782f126ddcfc4c0f9244fb275d59560993cd80b49bf29d7e5a6d4e40c06c355a6345bbf00be2d5d56eb8936e55e0ef3e4ac3cfd77963957d5f8d4b (by decide +kernel))) (s 97 (k 6 8 16 0x2cb96a44bc087ea433213927c0c007b18ac247ad00dcb65827e59e48854ce03567eb4a87d3269d291ed472db691f237afcac01ace4c4f32ef0a56058962b6321cc89c65d6d97ca925fa6cf8315a4902f2b62e399e4f345a9f69565b772a8b62cf324a7e8ed301cb55cbcc2509e058ade4b85ac89956737ab957e5f3c39d27cb86539872061983ab311beb65f9260fcfd5be138076292c92a5870c993e5caba70481d8c54d58f352a6b59cd0e644c56db0f6f5e350335b3c9fd43465e38c932284af5ac2994d2a0501324f060588c18bc88c427f4b1f8bc5ca8c71cdc32d178b17e2c5f2039a644b467374f0c8c899539cc1f40cd9181126132fe5e291387d594dead492ef2f7e1ab1645e2c268b02c1f8feb (by decide +kernel)) (s 107 (k 6 8 12 0x840e0de52c799c0eeae351b24a80e47a64d9de64ff5f8fd418a206e5ff5037ef367e3a55eea7b145e7b44b4a5579aed24d8ab4dab91b0eab5593924a844d54aba960a0aa582c244358960355062f90b4056b9c916c362d94198b8a558061e28df2246917e3facc9e240e6764b130f140f2aa78e7af62d8675ca8013f1255f8f0c956a5c0de22a62c73c724e81c9d7d5bf3ebf1e0cf2a73dac385478c4ad76380c4b3cb8d01a828e952edda61e0fb397f1f2b078120e0322d4b8c92d23dc64b5785597c676b07e325a77c8f3f88abc672bda7089cf88062a795a774ea9055b0d8b653c8e40b460fc67962b4f9af16c3faccb (by decide +kernel)) (s 103 (s 132 (k 6 7 11 0x12b00abda4064aa781ac38cc16637c7032bb49e71aef97f16bce01160c10479e0ab5c29d2f931ce682d1afa9408e061cf1f203820b40e432a63c115311a6de01646b05eac66f97e3fad12504ce0cc5546e37e9d4066b7eb2bb4fd71153f1946ed7c3932cdb6fa3bcb26cf2f195783 (by decide +kernel)) (k 6 8 13 0xad7dbe58cd02c46993cf81d8d065b7e3f062aab979e709f10aa16a3a4af781691ae2c17c5ee159660a7cc0bb1829cd7dbd59167340f81634a9ad60311a0b19518530e66b53b9509200cbf8c1f38de08b73183314910acd335a03d2b49601664ca8a3c188c0694dc181f97ce0dc3984df3af3face6b8dbee0ab598f524c3197a21c19a2dc98e461ad35ab1c0dcbd10e652d3456b71be7fae936dcfb8500f8054d46eae71cf9f88070e549ee48e6ea54f52ab639a420cc476b5e9e455e0d8b (by decide +kernel))) (k 6 8 11 0x79a6ab452c38bdcf6dd786df2f20073eac544ec54cc511e1826116b4038cb1e0ab58c93f0541187302d11e2283608a998e103a100d83fd5472372fd4463272a7d70ad78cb702f52a0a95046a791873226e360f2ae0a0ae5a164b608abe249bb1e08ab90a59289f2a6752c9bc1f196be324cd860336614f12578063f853dd40e243c421bdcb2499f69c380f94b23589cb23780d861961a9789f0649138d7e3b1b13 (by decide +kernel)))))) (s 147 (s 85 (s 130 (k 6 7 11 0x16923d8781ae52cf5635c6aeb34bad81dd75caf7a12cc57687254926c17903ab5667b51712b4d156ba739cb1fabc66192a2d00694a2c5682538d5eedf3e4bbf2389ddeb15a9de86c0fab41b2dad92e3cf1c291673504295ef1770f8a2ba057ac290c07a41e3375aa15b9be05acdd8e5b25d827729b0341bad2c96539dd33180fd4795dfdbf18e1d6d14822ce698e1bbc8f694c0b (by decide +kernel)) (s 132 (k 6 7 14 0x2769b7a0adf897843507970ad799f160ba8b996dc5ca1b387ab2da8a6ce43ed22ce9f6ea6ee9965a9de7a906c32af169676b2cf02acae0fc9b335ab5493395f2367392262e75f5bed3a1616d4154e06c369a6c1a7dbfccc6c06ace6b5fd598c074ab5f8f0ab5c8b871bc291794d0b1495f24ebed3d483f3cad0ca0cc6737164705e2800aea9ea5661941e268b61953 (by decide +kernel)) (s 136 (k 6 8 12 0x34f91a68bc9b10b3e50817e5cd3e5d2995d292e1f6b30eb713c32e7fce39c2c2d3702ce7b5897321a6371bedb2c246368bcb29bc3eb2dbb7fed621d2770630ef263818298053ac0b0198d26f4463682a68e7583a261bcda22dbe2e996d6a65cc76a0a398cab14f9e07c85582305c5589b40c789bc93361b2973e269cf95441e6be39a6aac086d117301a632ac86aa55be0e5698e56e1eea5698c0be1953 (by decide +kernel)) (k 6 8 15 0x353a941a15aa775ced18220665b78f9cd53e1cad35b458294d31ae7f9c2c0e164b4ac5608c42c36db54e1a936acc6bd13354c1f34ed4280704c719ea173863be5e958162580d8ef9dd8170526354dbfc94b84a6352654dabc2b5e5c854b9672b8e6a952409cd57c249603b5310f0ca9896a92506617818248ef492d785485b979b72f8ee7b7394c31c72a653753a941c7385f3c2e5e632ac4b70635021743c493763980383623996504a97730bcdc67349b81cce54feb (by decide +kernel))))) (s 109 (k 6 8 15 0xc6d0d0ae348d5715b6598e443b9cb92a878e406934880c81aa5c0d06146f69c9b0c720ddce020b4c98853a2bd0b8511c2b8e14cf04996180ccb7858a9de87b811b1789c0037e535aad0663c55488d18a68b100f2fc6235eb8ba97278ba95134ce37266234c6234192b84a588dc262dc9b0df9caf918f8aa4c782366ab46ba0e57394b04c30ba3c382a954afc3b160b0488fec1fa954adaeeaba1f9715a64d907bce0fd1bc95759f33833bcb0c89af2462cd369b0558e7487de64e3463226e40a37c64af8af0ec5f2636c97b056cbf14cdbf24898d1565463a2df1a96ab46b080b7593922eaa6ce4bb536e35032ad56e738be535227e580f86ea6dc144055783cb9491eebd531e476344fe725054b618d763 (by decide +kernel)) (s 101 (k 6 8 13 0x162fb4950ab090663579e3a734e25cf0b2583d0282a6e78da6b2a83c278e8d72612fd185a1644f1380a90a879a63ba1253c279363bc4da1c6618e605e5625cac9d86172414a99ac67465598d4b8576e2506618e54f19afc31e2e14ab71c6454b99e7cfc243d0f008d7e117372618e39b160ae1288a63053099c3c326351a352356eb5088f88972b07b049a65f31b16636d3159033a968b14396034f877bd63d48059330200e1e4a8d3caa50c01644f12c7c4a8ea6802a31f2ad637bb27d94d51038ac1eabdd898eef5828648b3057c2a5c0d062914d66e143bf394c0d026a92e45a8e4623 (by decide +kernel)) (s 77 (k 6 8 14 0x18b8bc364b14d3524c88e324ab40363d48b2a78a58b2ae544675ca8b753e558f752a52c47568a9eccfc7d9a02dcaf710a172a67018a7c2ede231c245c37dc5988c19c28e280e063618652f13ed39792bf0a9a96192e253179b44febc47e335afc53c14ab802a62d268b7ea119d745a6736fd655c9789d455ba8643315b171cf53a7ca95363dc719daec98c064ae72cb1473a5dbe2698c0763c5bded8cb367ea23dea7aac49311dd789f3dd72bef568f9c0b557ef45bd78a7795f3e2b7584ab61d5c664f85a55f4bc7abc98064cec0ef2ae06c582978974a95178325a6707f14d503b18664f75a558b9d69562e8afcb4c866c356197a7150311bad45b73bca2ba182adfea33604a830e4682822cde81982c13988cd39df0bc84e5581683 (by decide +kernel)) (s 89 (k 6 7 12 0x4590ace3a2ac40a385057ef231afe7f559345d3d1e194192d421005fac70af7a9508bd1fc3c5850211a8dab4ce2d59d2a9170502c3255aafd35211d93d2fb2658d4a9fde99a065f6c9532ac3305b27162e39e26451ec3424cd977ef437ab85528594c8dab5188e067913dd40ff180d61f2417ab555188d5baf3 (by decide +kernel)) (s 97 (k 6 7 11 0x133c7f2a3ed367aae393bcb835c59d573b53255cebf3aad6271f570b30ef2e1a4af5214f0ca98d739b394d1af57824086b167237ab1192f9f57aaa9fc28510d3459947e9764d93095f95e3c1a5de87a6bbd54385fd6e32bed2412944ce33318d369b2b0316f200b11af3 (by decide +kernel)) (s 65 (k 6 8 14 0x116aa1a345ee7b415782cd43572318ef11dec0c682e162cec2ab0eae943ff14a3df751f0d63d6d3ad452ad7a2d18c885193f498c3d5a8b115675f969b65224c5b1ce8d9d93c406b0cc14df394db8c00c763eb0536f2427f97d4a95362e949700d63c251f3acd9a97a5a269d6689967e19cab84af3511a97c0188a66cb7679563e554b10633ac1219aaed419b2663bca364dc9b0e522770b5d3389f53ac42d3b26a381c56ab666df076c8fcb4da21094b1a1911ab3553ca89779e6a47227a5aaca6f70c6d875f55c336059e6d052a52c129df892b94c752c098654710abd2e420fca9d6a588ec9a67af25bec87eb116334c34046a36ae0683 (by decide +kernel)) (k 6 6 9 0x2a9104ebde322233078b34c892d386d598d6bc6b31a346374b05e6fd9819b7b260975b472a3ae966963c67eb110351b5715a660e098392ee5365f99aafb713d9dab22e83 (by decide +kernel))))))))) (s 159 (s 132 (s 130 (k 6 7 11 0x115596328d26963e565b6470dd6f46434d122b4abab38544566b4082b6db40ec78395a590ce0f2e2b0532510703d2a84532f8ba2f18be86458e7afc70b070d5e2b84a4eaec707a083 (by decide +kernel)) (k 6 8 13 0x2d297da5cbb4da5874304c9fe5c598d15c06c2e70b279b0c65b5051fcb2b2db432f5a24d19b459178006910f69140c543264634ad13433661922fcb03a083619574b692a3be172ba1c295fe4e596d23e4b1caf141f174a82148bb4b97c585a160aac2dac7cae56cad3cbf28b61990d3b6e95e89e3e8b449918e9374b8b56783a561a67f8e12670c99c9915d164d8140cb619b3953392d0c9362ad868933b53083275c1669e2f1a0ca9c2957dbccb1e48b2a8c99e552a45f91852e6c1c4b950153e2e0ba53244c85662a246cfda979d11f032ad12d7a1f8b31aad26f632926bd05069911cd2a066c11304c0d0659b7c5780df2cd9a0d8be420d26663489ab3abcad732e8b95958196de2ec60d8603 (by decide +kernel))) (s 150 (k 6 8 15 0xc681f8f09ab799eea062ac7f125944b4a867f16aac0cbca0745ea4e6bd713edcef0354f96056fdb8ff5195bf6f37a7a2c062582c7c4b1e08dbad19c2980d03adef5dae77c4b0c9bf674936e1efc26789639d789ea22d0bd4b518d074519e3f91ce616f24a1ee5c88c20eeb2270b0ad5c0779263510e85d27172b842ba0eeb72c54ef8bf4b52f4adc331580c3393dc39974583a744c0f92b79135cc8cbc0bbad26f100d03de4c77444c06997c089c1cb7bb01dd016831190da205b15c2c7b8020ae6441a0d1ae44c7153ae2fc51a11112eb7a89a57fe5ba227971441bf339b5549726234c78b838be89958b2aebe18cd23c156b055a79351bed9932ba3e172024199743 (by decide +kernel)) (s 130 (k 6 7 11 0x16d2daf78283855ae501ca64e5cbacaf785f2a1e164975f2d17d58aad60f3f956a0717aad15c0b5e5d260775de4c845f97948f5a755fde0683b19e486985ad5706096a5ef8008cbced5ee19819100aeb22e46f9c6691722d15a9c98cd6ac005a0d47a9ba017923c0f008381b6391b87a2ccb (by decide +kernel)) (k 6 8 14 0x21b278cea4c7a7c4dbad1300abd17693396d9232fc1e6096b0cd982a9d126ce8814dbd1fe5c0c06c5aa50137a26381c08fb4ef31c721b1cc86c77a56180e16149992f52f2eb22d0b22708290c76d571782b90c111082b991065b414e89bc0d3655e6389ac7e0e2be527d44bdeebe1c30b001c31dfc65654041a266735a75a2e945fcad579e2d0645a16a3155060081488c310d9d268b5e197438da55d12878e6672dbe3e54498fb6e03067c7325e2c3287365119fe596d510a6583754b93011416c30189643702f71da43086792d33a1e144be2c078d254844bdf88eb19b814bf1e8342ed22b7b91324e8777a2506e3e5a252f2a1e288b42d14c865810e198ad06c8c0654580d8763 (by decide +kernel))))) (s 132 (s 91 (k 6 7 13 0x17936fc4898a36f4315b50cf8ca99658f05e4fcbc99d875655e3ac2c8b71af0b06aeaedf6032266b2931a45a162b29abc28d4c3f02ac3c3f331a659570965860395f3caa168b7b8c3eadcbbcd17abd56de4cec20603b4f541c4763 (by decide +kernel)) (s 119 (k 6 7 11 0x44b5314cf22df6994a429f518d26ca71429ad189bf3950ae9b6094433caa91f9929d76a35b4e65b0ca9a254465abb0c558e75a16fb44f6241a65d4a1828328f5c52311cb7db634b6d96f4fe465953c4f03cd1669a2aad8879a3d8865957e3 (by decide +kernel)) (s 70 (k 6 7 11 0x6904b1c6f626088b382843783d5b9775caa27195cd3f908fef04c1c13071ad1647c59e4d6a26c40fc846792ceb38b82cb2679918603a2d17efa3cf3f7af3d3f10cdf2ed6f2a3a3c66b50d6437ab81a27ddebf950e2b (by decide +kernel)) (k 6 8 13 0x52d072453bf0a13e5e32a6abe7a5f4046a963e911704d140c076903917054272ec4660f95ae45b4eb90c461d85a7259af9e6be7ad399aab659840c960936c861f801e5c567b469e5f89598ad5e0cdf3c9448aaeb264576a9358745e8c86da52f1a7e70501d8e143c140669b4c95a7abbad88f5e372f2b84e956e573be08a9aad55b65b55ae4ab5cb298a60ae365593f5a99bcedd3c8dacb234e8fb4e88ae723b6eb72f2bf18ed61e91a305583b13bab1a286568c77271588f1304c01569e9df6b1cc1130521a6372d12a483e72c39cb1d89866db8d0646b8d18f85d7639db45c50a29851c395c3d188dea25c640a7971580feb (by decide +kernel))))) (s 150 (k 6 7 13 0x31ac79e7ebcfbbc86805678a846ce8a066378b7dbd7c5e0e27aa2b54b05af4588cc6d104d5e7f5e8c869912c57e5cf357af70a1cdaa81c5fe5c2a25c885e4cd9d0cc6857f5b20d8839cb00af6fd7a20c15eb7e6a9757e6035f814f4e6cf2c57ea33ece8f01a6029ae643977af86135a8ce2a85a1debab22663414b2d4c07696243fd47775f1dd6190cb530cf9343de48f439b342dcb (by decide +kernel)) (k 6 8 14 0x15433a756515760189feb41bab7e281a65d4e437ab15aacc175b8316bd17a329a74337afbac46a8c045e53607de34a2fcb1198de3f1806cf2d8b44b12b7f2e237d4f9e27de0f2c0a6f5ec688dcaecb8519314ec6c0fcb8af13ef178cd41991b3a1b24c6d0d92c42b97f8eeb5531c1800cc6c244258de810b72edfa87f2ea87860725060577a0ca0d0b7523e9cd921ebd4d44683518ed03a8c64745913650501aaa8fbc468b0755239931ae928fd665864cf468b92b0c6b62663749a691d41d78058743c454e816199375067eb6f9e9ace06cb49a2e743348b1180f2e2b5ce5f04f3e92cbe32b5e7e9e0e5dcff5ce6dbca669adcc939067e594d8188eebf519a6c19b55f9608881de4c8c943878f6219a85da4a6c0c4644d0763 (by decide +kernel))))))) (s 125 (s 147 (s 101 (k 6 6 10 0x226daa50d4c625c566b627080d23891c8d6e822705fe4ce436a89bba7abc26e9e16e4a3919ad36e65b8d9244a4994a5cea395123918e4623 (by decide +kernel)) (s 131 (k 6 7 11 0x2cb9fd2b491bd05e8a2c25c1f9ed82b268ad706556db6d853469f10b391eed01a34e5387f0204ae4c3c40d391e87ad89eaa2c9e009c09d298a498e260c2511a75f5689716f149d6b4c5599b8cd6f6e97634473c1ae793e1e599163d202eeb (by decide +kernel)) (k 6 8 17 0xd990c5d1a3cc197aad4108785ec9266a881e6acdeb1cf1e6f8446099be39dd6d95045f6c91fb46329e22a3cd6989c97c51149404dda6bcc695b65cfa1c268f8aa8f7d188deb74b50455f828b0a154af0d562774b9580488e3988db13471dd6994da55b64cf7a90d411fe5c6a921b6bbcc82789ed39231b6bfe2f252312734c4c19bacd5f083aa9233fcd0f549b9d4f77552e51e1326bd1bd7d35afc0e9349d76a6e0cba2d536bfda4909784d811b239ad89c16e91127d50b0737dcd78b8b3153af1836cb2f8e12321857c911e02f74f074e7374e1c7985c270fea11ab37ae1c235f253f2f2af1c357c385d071f261826cb55fcc53e503d48effcf5a172aa564f167a9f01585c8c46cb0c1312775813 (by decide +kernel)))) (s 153 (s 107 (k 6 6 10 0x65a5713582558e953b9e79e3f7a2ab14bc66bd1c160942561a97712f3541a98334512e85e9fbdc727226e915a694a19674c5229d01464f6a12390accbdb6d26e8b6fe0fd3f5b8d8b (by decide +kernel)) (s 95 (k 6 6 10 0x1b227b3ba7c1b355a778aed45f3cf93a78a1e6798bd89624685d25d72b4f43b1831da9e74922f6781d25d3f44018ea44d8946ab4858e46e3 (by decide +kernel)) (s 103 (k 6 8 15 0x4c9deaa991666143178b8d8f1e3e1ef5f450fb2a5c174b4a25ec74ae982e868d299756316a3b5d5a3a941e4cd36a90f3c58251e56b4cd6a95a8b705827276a4ced5473580da60f07337cf384b9caa4936a96573505d0c8b84c1f3ca39cd3cb0fc34d62e5c06e040a7268bf9e95d598fb2758cd518933667340825c44d4229b6fb9d46c5ad78cd2969e4a0f15139b0199e7cea7aae77e0f5e8604e966b171cf30572e134c6234c9a4ac51b17f58ad4ccd68cd68979511a9cc46993cbd7a1f8c09fada9811a674e62983fc624e46cd70aa910f386ab11833c60a97d265f48c755c4d0c9f3c7b5b1783 (by decide +kernel)) (k 6 7 12 0xd36ce2bd4e2cdbaf63da66b97f6a961f31cb1ea7c9ec496d903d2893a46384780b07e5743b552f1547a38478eb0459baec5a8fabb55af09f388fac06adf73792e4c7874db395e9e867963c32cc11a8debdcb97d3a9424cb91d5b9f0b445a94db3378333da3ba6f6cc9e24e0b15f1d5e2a0d16723b19b189a6d4dae0d9853 (by decide +kernel))))) (s 159 (s 89 (k 6 6 9 0x76ddfd37a9cf454f450b71a30af72a4c5c956f3a5d644db3b55475cf3f4235295ad352c57511ad7519ed02f4ac5dbe02c1ab3 (by decide +kernel)) (s 97 (k 6 8 14 0x6b44fa90cb134a657d992c5227f3f5cbe79c04aec6e5297aae0425e9b58f021de65f98e1aa5e23ec89331c971358f0a4204f2b1a713440d74bcd69de49628e74b35a64ef2dbdc32c4725a64ef89aca5cccbc5e1e56b4f5793c9b3c9624e11ae0423d49509e112604e26ba5a996dcad8bc1a28ad089b10e48bce04fb3d494890cb16141a6292bd69b8feb55ae7c58388ff2b9b1cd385c88d2b75739718828044a0935acd50fd54aff26704f17da32c0988d92022575bfb2659add702e6362dd3edc092badf692e18c899d3 (by decide +kernel)) (s 101 (k 6 6 11 0xfcfd32a566344999d36a97f9fcc968591cc691056b975598d50a49b7290be2f1cbf1cbc69fd2d1e74826a5645b285743 (by decide +kernel)) (s 95 (k 6 5 8 0x72e27dc0894c50f93a4dc1f33e2f54fbb1f436506e9950c5e3ea77ad322643 (by decide +kernel)) (s 107 (k 6 6 10 0x112cac7f9e3b56be889d56ea2483c194a9420899a991d3164311a5379b997acd08c49b7fa62eab8ad12f4f16bcea0f0610f8b5571548b07a51c19743 (by decide +kernel)) (k 6 8 15 0x3a60f12b5eca10915f4e84bc17ccf8becb168c53e6e99a12e6743f5b0b94c9e50b440963e67c599315bf40de150c5e361af82c12978ad126a50793329a7b489c1b20ba190c26b01e288a65f8a84a349624b0489793ed580f3154795ad3849874c7c514f3662b418c409027f5a6d8ef0798d064f331bf4c5ca9de04e8657d12ea27b8e5987c62fd4d3e302789300cf0755827b267c12360ffa7c5da90e1502b07f3359b7d9943b7536a737ee7434cd8b521ab332d54c6c1625d929798d83c4998d56a9685cb45cce0983fc78ac3c5a2f8b833afd58e45dd274b1c8eabf58bd3322abe2ed58bd6799f7c5ca3a2bc4925e832a1b13 (by decide +kernel))))))) (s 132 (k 6 7 11 0x9b5d44769ca60956496ea477a75baf7223d1da55969caf536349b8993dd6f5a3027d9d117c16ea146c0a659d3b175611349a6c7a55e934f35575c0d56c9f095fc08bc657233cd5ef41482f337474d8b (by decide +kernel)) (s 144 (k 6 7 14 0x11413a0886365802520b38e8dc888430afd42f3ca9d59bd6634cf6ae30a67371429dcc83ab9f55e9e6799a4296abb19650bb56216e42a9461358f0a1cdee73c12a1c5609f3c09cbf98bdc1c8339e7a9d5dac2b17af8aca6eb34f637abb1c0ca6c704bbae56888229a47d19128b (by decide +kernel)) (k 6 8 14 0x6374f0ae673cc77362b14679d100295975aad21b8c1644d0ace6b55ae7facc6fd05711ae70aef4a349bddc7bc042dd4e681079c8badcb49a1479b14e56bd68fd5d60598dba72d4ddef4acfb20a7dc19c28494d9214f160b8ae86fb6962f621569b7cf8bec3ed8af5540d99a983a7f40ccc6f5f54422fc48056f459ca5a3a5d6c5f2a150b4811e74bb977581334e2d32d4c8f3419e1717f96fb6e81b94da67e7d8c86e30321b9421b8583372e4bc56997ad79e050adee59b029aa428090ae8889893 (by decide +kernel))))))) (s 119 (s 101 (k 6 8 13 0x3c87774a9f1aa70e5073e2cd6ba95710730182c4cd6e121fc91260046d50afc48fa7873c4fbe3a77291acd73c99a0466f354e8ded54073e2dc644dc6e5f7962396677db85a2871b24dcce1df4b05da01a634672ac76260352d56828e50f05a970f1f8c1e6049c247226590203b1cc412969ce184803a5a96996270b8c39b17f96bc08ce8983f109385800d16f05a961348f6ac06957e24c8870302b533c4bf169cc26b915fc4b90399d0608385c1699126a4484ce55cbb493701b0d19b53 (by decide +kernel)) (s 85 (k 6 8 11 0x132e799d544b8f316272d6fbc9e1cd36daa97a983ed64b8ad36d16b360a2f6a956107cacf302d060a1c56c1e9406f33cd0624da8fb506c551ec5a969ccf301a8843df728494cb69d39be874c97b99252e0b0e7434da24c94acb6c9e5b4af04c17e34708f782418932da8b420f43ee60fa2c4996d7db8362be8c4bdab112b018970a07bca1c49d8d39b274e9b64b91ac43ae94e12c40661cf8b (by decide +kernel)) (s 109 (k 6 8 14 0xab699f942c12db48ba1695c27cfc22bf890f11b25631270890f27339f107723e683f365f55fafabaacd5041c59a97ea039383f1ad270a07f9b0aa7dcecabd2c163a026693479800eab4488582c584a5c0c1557ef1aec60346b16c0d57ef1bec6437599b6a038655d0c940e27f252885f169cdb262103d8e578f4ac229a974a87f03a22d619175a74ad5c17fba96c780d6c981ae535523226cccd6b82a15397a9550d881209c2273359a6aa558934a7898260d53e2b11a9933f17957044c59c8c199aca78e2b44bd0c2c58d4c46b6d03bad127f44375938b3b1c161cca6877a0d5e5217832084bee5b6c1603b1fac2c2e0c06259e4792be73a00c0bcac1c28970812c7e2e7c16723066aac1fbf50385405403962cd06a5a33 (by decide +kernel)) (k 6 6 10 0x31789196a8cb5de36a1cd6680467a345b03d679caa7304dc69e0007a9a333e6ca44c415f252848556c1cc1dab749541f2b3cc0b0628a2c2737480b382b5346683 (by decide +kernel))))) (s 127 (s 109 (s 147 (k 6 8 13 0x220326a510b751001086bcc8d452eb3235c4e07ca6f81bcde84436d7faa02ab69813f2c1559afcfabf05a6a87357b33f510b4c2bd510006b02f699bc498a234a60b530e0ce72079ccd605f55a9c1725aaaa9d673151652d56c3551e40c5a5c5a0b73da43f4b97aae4623b5dbc976fce6399cfd674c168d08e726301f2d8a366086baa14dc2cceb2a980da99ed63c9c947705685913 (by decide +kernel)) (k 6 8 14 0x2d36b55e3cbec6c1fca6b1c991d73003e5c51ae0eacc542f03817222160a4417e5ee7b648ed40bf4799d08f56d481ce40eaddca0497398581d08f000644d4b15b37b5742127eb75d36a10d6ebe4190cf735281dd65902e0a05d2b55a24ed4152809fd755fa892869cdd2034fb903f9978b6d4106784c43560be20816096994db58a61e1158088c8b967476caa9d00605d1bbd8b057480567b96a7058d6391e11f378e608b507119e4e80374fe6939403026858570b646bb52233c19cadf18543c1698a74c8aeba503fc1e2b73b484158b3eaf148ff197cd00055af070023041bc13cfd583c6986d4c14ea6f15e01780d0bc1a33 (by decide +kernel))) (s 97 (s 149 (k 6 8 14 0x46817058bd529ba833d1e28204d0bab11aca0c1a6048347ce7b44ea4c46cd639f39d2d2630181752e924467039d00bc278f42c46ade0c40e3fa9cd97c557247db7f4685b811da4ce740392d5ae2302ea5a73653ee95eb25cd7f52e7cb2423f5a4f9f35c3821e5bddad724036da0752cae192f55a0648bcac46ad67b66a84edb4c87ad30f78311aae033d33acce98133db97997566e55bb5362e26b2a17ac9645b2ad674d5025bce8232270f289ce988d13ab334c275b578e7999bc0504a34ead2279411b8d068ce950faa00475eacd1ccfd4f343821788226e305a29ff3f7355a25cc469d74a21d6bd25c8279b76baf2bef17454baacc63bb148a52b4569e0c09873 (by decide +kernel)) (s 137 (k 6 7 11 0x759ef248019ae099193f5b5d3dd9406d3066c4b35069582d960370232df741e1da6aadd6e0ce025b4d8ef3ccf9f66d87deeba05ccb72c5700806f2b58b655bc89eaeacf33ce0e522c0604d1038961ea90664d19f28376da04d8b9506076da0743c49ead1f099e0302e95fa89279a73 (by decide +kernel)) (k 6 8 13 0x317d2a781315a0cd016d0289b279deb4fb2178ad02f5444911322d195a94f56783922018135add33439018975e4973b52ab4199355a77ad740e922e04acd9245c112ead9235aadaac46391c80ceb8cda4ed62346680c09ee46691644d0b056f220373906e30acf98ad3502d0fd4c90acd30662b69804add8b4457c619065998cb98b4e9ee4f207a2d94001735b581332f546681687738a4421609d719b35b585e39baf54eb50b5a01c4604f06e915e1979d066d534e2165b452b5c6b148843f060cd3204d349369e486b046fd500a58237a339ca733e6234c9d2d0275a359977b5381c11e922cbd4b1cd5e3946f45cd633539b79d313b58c3180f0604d975bade74456f32644c469f7326e4401742c1a0f8b (by decide +kernel)))) (k 6 7 12 0x1ea0dfb295b6608a6a001c281c9f72c41a82068cfb29ce2fc540e9ca3a0334bc7205f2f5a9284d26998204d019379b8b409c274e068ce140b893b3878394decc17d903c13972cd1982274a02e9ce2b74b84a0281346e4902e9ce8b5c8aa37b1a7b76b9bd1bb0c099edc00740083771a2478cdda01a0d5002aa59d604e2be2ccb (by decide +kernel)))) (s 131 (s 101 (k 6 8 13 0x1a065f1a09ccd38d53fadd4d20f97cee2cd06891f590a0fe94669861f26a741b64c28fad3995799a3cd0884d4d40b51fd719dbd98898f66e1f438c817df09562b2711a8d068ce184c1e3dc54c70910a321e3a9d3f4714164cc1685e0e8cb205dd779a18fd3d5518fd3acda77b51e4d36ca57d498cab41a28e36d1599d5172db44703cc888ae4aa1b335e8d19c2a38b91873057a0eee06b8355c10e74b6eb5ad66cd29dc6a2d5acf6f120e0186c4f54dffe5caf456919dd645cae1f3502d34315152bdc64911bcdf3e680754f93c9eef41c66b00af11f107341a176a62163cab8668a9399a75b9a5c68cd0fab55c068833a046645b53 (by decide +kernel)) (s 109 (s 147 (k 6 8 13 0x2c8a4d4e9b0b66c7e143f7c1e558789321ac4ab9c61c5e14d62a2bfcc7ba2dbbcafc240c522a3ccc48c4689142f9f843474e0b864d52e06301c281c9bc28f3853182d0be10633168fce1452b4d66b33c2ca6cd7295afc3bae546bd5ed48705b55e956bdd7402b166e3b9bc7da673c5b09af57805e4ac3b2f95329b05d842b0b1a0de088754ed36ff1ae2c07192e72489029ec38ca1d2904632ac540e29b9a07d6629c2e477943b30c6236a6234d6903a68acc5db578b169b1e474b845ce1f35a1b6917f31e6d9d3a28b08b9e67b5af2123a5c2e0b5c061590f476966e415ea4142dc1c3e69ab84af95c3d4baad064a6ae5d2beab33e185807ad0b (by decide +kernel)) (k 6 8 13 0x256aee373e20997cb651263cc33336ab95cefe42df848c3265f80d66354aa95e8b4ebce6018c0604d5281eb9578563988c9d301c2b1cab6a6a5a2c95278b01f9e216e408bd50a1ef54834ebf16358edebe4b8a57cf9a0bf5469f55568395164e66be09b4015e23ab7ad0bc9a43b2e1ebdcb28931e61352a2b9031c2072655e05f7354d4d4b2cf254bc402bc4013e4f52d164ab71b52eb252bc43abf3cfe057b8da94321a75c15ad03f3cf95b4c0d6695f69a4bc2cf6b2b931887aae5200a843d7d5da749770c927b487992bf8ff92bfcba191685a73 (by decide +kernel))) (k 6 8 11 0x11321f2a9153f2449a576444d703d4f56a56681711d5db364cb2a915aeca2106393a7d5993c4c8278d5532454bbea4467cfabd2e16ebbcd46799cc0b81a33dcf5f7bf52a109b25df414697a981826413e9e8997bbd440d39828b79ae0075102140f0543aa6f5d27d6db7f667457d0153a1ed32eb5c0e54412e73a364d2c39a6d75719ed3575c5db337573993d2e1695f2a07ab381a3346cbfd2d6ab11280c4013450bd5422a090a96fa55aeccd3d1bfd6e37ae8b (by decide +kernel)))) (s 115 (s 137 (s 147 (k 6 7 14 0x595ca0e0a04fd4d92a9c07adb3a7bad50582c2d06d5d16dd7d537da4d0e23626a95489c0996776e9dabbd705966d937a65eb0bbc9bed529b70fbfdeadd3d1b262ba2f581683c19644fb99eed4e16e813e50ab1660e825ea82e5e249ad1c5010d1abaa907a2a74f959886ebeaed6c589705c64e9478f0c629812db2634e04234a77980d910f58d153a36cbde05a0ccb (by decide +kernel)) (k 6 8 15 0x535b267c53d0174a2247b997c19cad77dce1605c4988cf257aa64b3c99e7df686b728f295c960cfd6c5316258ad6c95e04d8b149681f25e519e2505a9689b6264866fb4baa47b89c0b41965a8cfdce1e2733f69ce78ea04fbbf7299c2d93c350f5dcdeaf1dc48a983c199594dcbce98205d532cdc915d306694119ed2da45c3979d36a665e8d8694d13e799ed5a3a3d6d92259b7d8e9a908b5c56a085a65363997b504116b569d6a083a7a306d76fcac1ca6a65344f002392ccb02d1b52dab4ca6916d5cb32c1199715b25498b8b74daa585a23dd48cb64a9def44dd3d1b64cf7bc0b41a33 (by decide +kernel))) (s 145 (k 6 7 10 0x139802b60429df35a77e54005dd7a992255cae569cd7a35541ea519c26aa6f0e6f5b57d54ae83978eb9d38df35b134cb949e8cc9ba41cf978e2b504d70aa34e60340b8551c1f98a1fc608726f4a7a37ac4b (by decide +kernel)) (k 6 8 13 0x95854e68cc64f44e325833c58b0e74a203bb5384cd01f14060d554625c64ce2789149022874e68e1d0e1ce1614cb8312b2a24fd4927344837c7dba0c398a58f45061dda98a83762c5401cc4b8194d41bd7f730c86458634003c541033da7463d035385110b24d4b69b644af27e33c96e7ccf260ab8a4c117062fab4025a33bac32270ef4b44ea3d481da98a95c0f1563c520dd88f9f562594d00d455e0446129193e75625e97b90c973dcf5f55ceb14b9b5395c531d78731506ec5d7a3311c0eeb0c81c33031390d1bc1aafa74e3d6994c80467d5896c4dcb (by decide +kernel)))) (s 137 (k 6 8 13 0x4da87d3da52ba1e15f29841e3570e547aee305052875a168820a0782e4f470e83f2da9c568911afdcca2bccbd3f73240e3e53a4aa0c88558e7517f0ff395990185749a83f2d0b0456893f3e2f8594a1df98970ada9a731543ce416c1c2bd5be7e7309aaf4c788371a4d49ab342b0a6d98a159ee15a53b9a47acde2ec6a7309a4df2cf38483cf0ab41a1729e04dc88f261b082086ca4529e1a531c994a5860de2b0522308b42f7223c4e075375599b072187155c2e0566b1e68391a67f152dda7968782da98732c993cf9a84f9deb154ee65b8d954487311b8e8b (by decide +kernel)) (k 6 7 12 0x52d839648f33d4b0e52d324cc97f1da48bb498c06e326c955f89220bde879ea80e00ad03b1d681129a22c29b651b928738495737ca781109694ee7b5788d1beeb92251bdeb21af4a9d2e4939e6747771ef00009233eac3369aadea68af15af454a4daae06a58217b6d83807af56ab0e6c995aaf09fb90df6f5492eafc939a0d0b (by decide +kernel))))))))) (s 132 (s 96 (s 121 (s 153 (k 6 8 15 0x5b4b6b1355304cba40ab5af32ec95489af2e49f0517ab650bc5f5e32a62625e2d6bcd5af2263b4b84c0409853ba620ae1c72476bd8923a2f864ae78170af44336f81cc05b6c852fcfebba77933d5bd10d335b47d8c6b39a3433846fa7062b87aaa6e33bb2dd7059e59c059cacb3f5d164cf96d8792a9bfeb4e1c0a6eabcfd4c3a88ce6ede734986301f968c3c701cae5703026eba70e057961cd5a19e12211e0d89c564aac0e12fd69b494c6fcc4e2786fb469cbf1956934cefc42c72ac5a83c8896877f19520d32601ac466cc9494d999df90b1216797ef35da4af11b2408672e1e5fbf0c064b844a043380d9255a45b487358822c76e2707f53780d5cbfeb4f239167b48e85c3c490e39ed83f1cc6591acabb2c2b (by decide +kernel)) (s 147 (k 6 8 13 0x1eb477c95f25df2f92ad870344aa9bca8cdb2feb07eb123c460ac5ec8ab81d96f26db7c8bcf3b7ca0597978a9a4b9e32adf25b58f099fc28ac92b6ac980b479730189669a249b47627697db6dbca4e48b95765e4da3a4df2caf39b17c162364910e6c9d2ffe65b7cbb6e9cd12cd6c457f36180f0b872936fb1446df2cc90b448a46ba570cf25c82d268f11295ce4ab6595e0d74ae198c065b6d541cdf2e2b31a341ac4788e4cb56e6a454598d1ace6c0f60354d416df2e2b81ac495a2f0b61a93 (by decide +kernel)) (s 159 (k 6 8 13 0x35a6b687694bcf344a4a192c1c554943619566936e69cad0bc60e97f11e6982b25ed9bed5274311f285fcb07ca4aecbccd0aa8db9404c9365cd77b66fc785940c06fb64f2246dca2ab2cb36b5790c460a47b6fc001cd1b30bf5b49adf2caf94d849e3c53cb2b85af33d0655f8e6952658046e5f809997189aa47f9709ad378735958576596d56fcb67cad4bccf31ff354ab7a261aa589445580c4b (by decide +kernel)) (k 6 8 17 0x4ad721ae15eb5c8cf36788cd72597f7e9c1bdb65fdfc5ba88d4bfe9d4076cfcbbcde64bd9df84504232542d5489a9c72ace68d28c46ac739500b4abd9c3b6603a4aa957d765c0c94fbb5210a88e5652fdd470caed9d0cf2fc51079556ef4f2a1a938ac7692d73cd9a1f344a653445eaba9b0ab31a678274e5c626d335a3c96c50ca69ab2e30d12add12c4d2bcafc63904ca7eb321db25c344b51315998da6f1c94c959d11172b4b9e22ba732c5397f1fcf45b0c06d3493670952b1e2d069791e0d168c3b4eb05aff91a72582e5fc7aa429cb95b97bde1495917e9157210ef365c692924df8c1d2febb2c4bb4e65cbb1697295a0b65b03b24ab9ad1d892d05ada8d66cf0b (by decide +kernel))))) (s 119 (s 137 (k 6 7 11 0x24d95f1179d119a29c8a46d8a0937e68362f8e1a95e1ce564e8cf871377344559a95e1cf0b45a8dd8b9a8570946fc97e18aae2be4a3741af3a5ba7c583cf99145fea443dc5649a0f062a273a62d50383474526ab95935a9da95e231268d667ee62d58b0e38d8ad00176b6b15a0b59e073c2ccb (by decide +kernel)) (k 6 8 14 0x1368833dd6e9f0112ac0e6e35cbf1c50b795be71209625c98b083b80df3d111dad7698d15231df9c0e2baae36b5e234a3fb4d79338667b50226ee467c28ad9207e8cac28ab49549795e193772fc6d4862f8395f0997df8349241fc60362f82c468cdd3673249b870e5f3cc9cd32c26de629c562ccd68a290556aa8f3791d1057679215c569b4469d046c9311c6d89a95e1683466bcc121435e3397a24ebb17a4c972ed6b270869e9453167f90572fc017c707e4f71cb8ae1f034eab4db0774e11178a60344b088be288c281d569cce6e26ab8af8b14aa3a6090a11136fb7aaf69248c1f6baab1df955c531273370b0e68bf1c8d34e8208bfc8adf3ab058bdf9ba5cb0b2ae387b709a6ab0b25598da9c344b6e11561972624c0d392093844b84ab1785b4abe1f8d19b13 (by decide +kernel))) (s 115 (s 147 (k 6 8 15 0x1d39352898259e4461f3340faa68b75cc9d0c328dc0fa065eeb24a300f949a8164bc5d001ef5ced63a501e41d1a72cd145861775d93548a721aba19964b450b2712e4ad4e86c4e26d90a7fbb5306a56037c80e0f900872181689baebc0fc5ede76d8f6b90df671c158b90d2e7637db40cbca73b5d729a288ecb1272be7b221a5dc1512d590d2e69580c4b7cbad5aef9b4d8f32545a9a3345456a68ac5d39b0f06884501a5785af33ca1f8a67c285c34490c499e568222b3cf1c178ff6e0301a0ccd5a6d598c4b05880bc4f1c81e7ce79dac4bd481e08478582c1517e48178d1729891c2f6b05e0fcc69853 (by decide +kernel)) (s 153 (k 6 8 15 0x236dc0fbbd1a18a8285b5a2ed58a02314af7b2c120db70a017c913d0fc9ad6437d4e6896e5c278f5dce6be553d5c862625f66e828c42a7c580d14f9c8aeb355a3526fe0698532267370f55a65d6d227bc944b3999e73486852df7c761a658fef46736d42bf9339b2902197a31a62a27a24499cd6bdea8b872359b202b9945743cad1b635f27b596ff91a64b2332f5362732cea3e688de2b2cfa8cbbada692c8dc816a1a88c0b0a7c95a4e49c2b9af24025fb5b50cb5e7298ee5b5a8d368f2af63e18e7c1803fe6cb5495312d89c9719acff9d1225d13e313f2b7da295e765bed02d5bc5a4d5e60381a0c101e4385a41f5ef422b348d623fad56825afbcd50d7921704986466c833d86ae1daabcb9896bcd1517eb5ef74f40582c2640938499ea0f3e761858968902e8683 (by decide +kernel)) (k 6 8 13 0x4912405b48e2525c0dd2b1c2e569e2b4cf55227ac28259135489f97b1764ad2a7a84f62725b968b74874dab43492c0b7ce712895682bde64f19d1bd627c5656035ef06eb6210d02f0a4b4541f169b4401ec9e06527253ef7515f249647298ad69e5713446d1296b44c9c4f4db278168f17ecd1351f38ac8b25aef24bbd928b85ad32792b4c899585339b97a6d03f084a4b3c8908999634c7689735548f302d0743d4f25c80a7205258537cbae962b67f8caf2692994960313c56b530b456aa2e48ad12debb1ba913de27b96c4f9327aad96a447f5af301a27d57d215a0575f264f5afa0a6eb24bcc570ac84f627c5a73 (by decide +kernel)))) (k 6 8 14 0x869aa3763f721c45467c5885e68a07d84e1293fe14b9873bbd7bc73b4e8dcbad569cc57ef466154b506271531b5d78e4c70c54c6d75e650ed70f736dff2d19c5e035efa903bd5a6d28c01c5ebcd560f09700f341c02e182e07e5f3f1629221e4011a33baec604d14cf46f27d9e15398444f933b40f8434f807304b95045b391f97ca88e5556ca739c2c61c2180ce9ca81c8ba25cf1189384ee74e1c01af73c82d5ee03553a08ec68cc09c24d69d74e70a8cf551235f6ba93051260b85a3039820d770e734549dabdd1be4d466110e281066aa9f0e07632da1ce29bcb6a370e713932db1445b8de2e1d0d537c2155e543be1644da9b13 (by decide +kernel))))) (s 121 (s 103 (s 147 (k 6 8 15 0x1becb14a4baafd2d7691efef8ae4e52b4d9957b1304d5fd464c66e29051b56396bc9689cf26f9afaa664f92c4e8b25a4f898754b45d5f4b57d2d5e4bbb2d2c33654464fcb24ca825425a1573c9bedcab8e036e764ac4b2ea654c12a8af73beb7cf9709f9a035631149853bccaad38f2b85b1384e1ec5c29d0c0680d7261925d82db2e4305289688c29ca7a8c9b564dabc6acfc189a265e8b0c95104429d9703 (by decide +kernel)) (s 153 (k 6 8 12 0x3ed0a0a211cd624d6190cad01d675b56817e57659cd072a6969b135e609267967981a2c62789da5ef3b57bad35a22327459cd8ae5b787d4136c68e5652d255a5619dbce690e19d152568657be9614526034eac79603366ab4ba7ed3d1ab74f39a444cc269317bbd3f2b2f5589ca9debdd88aabdcc9d17f5c2dfbecf3db6f82f39a9cdd5388af4ecb07cf3664cdf24711a6078e4f1b158d86b3705699ede6e4dcc9d1703 (by decide +kernel)) (k 6 8 14 0x5b52f2da037ca5e336cffac058fcf7cd779536fe5e3adebb96d12c06aad78f0db98d826335894595301a65c66f9ea0d986d7e626099a9575792d91115e64e8b627d7a32daf5fab9572da259cd62517d7c5caad59f89b311a14b3c46f9e6cc99f2400d35bc2d2af042afaed3b959f7f5b6fa93c1500327458cd7cd57e762b1c0e3255e5cb2542af5b95caf9f55d164bd43674301baab7e8f5589c415c66d8c4e2a2d1b2e3c578fd662358995af381a83716c193a2fcb074ace4b40f334a9e8cd9c2e961f6006e37f20656bb2c66d12cbe74a5d109a55a5654b4937b183769e5f4c16937b064c066cc10bc1a5aa79322cfb82395ac88c9d1703c4e248bcaaaa9abddab13c2ab3671992f0bc4e4e532b14df9b0d7211050f8b4e1b13a1a73 (by decide +kernel)))) (s 128 (s 95 (k 6 7 13 0x3569ae568a03a204a9b984dbe40d91e0d0aee5bac0ecb45a84cc3e3e5af21916f93af0f57dd46d913354851f9c81db67b65f9e7663733e63b7d23da06e336e6437cde5eb2045d5341a47a0d7e719006cd55991900436e6c35f83b429b3106e5ecc22c548765a73 (by decide +kernel)) (s 101 (k 6 7 10 0xda8a63a01b4125b9598d00d033b7864c61cdab1cad7c0395af8139e253b8d3266ab51ba298ca2a073fca2873fcfe519a28736ad2b45bce0bcad3d18d1d74ea91a644c99d967b4a3fc733c66326371ae35b254f47e371aa5d6b99c06d5cac37c49532b75a7b4c6eb5f980c999b3 (by decide +kernel)) (k 6 8 15 0x5691731a2b46b1cdedba7d5b966b4315abcbc9372268cc3263713b5d5da6c39926ebaf785af26e44cf20c166cd39a2ca556916d5c9c56b55ed92106a267a381a65244b712640392102678c52abaad32dab4e6696a0e6f59278e45979ad4e4d6a923f4fc48c54e0d3f12733c91292ab8732a66b4388cc4f1273019ad9bc5681727be5769e20e2739539f378b4660325a59f23f76f16de3cdaf157e1d7892e654fc64a4dc96c9a0d41b64e19eed61b7c37dd58ed1da9ccf9f8cd68cd9e669b2eb4e16f115322e327cf3bd735e2ceb2ae9548eb48bd3957c9b878738ce1e18fc3a75a45f16859ad5e7c35225e19341a444cc1b33a2d569b112acc1a52ac32acc3992556b5740d3a583034e683 (by decide +kernel)))) (s 88 (s 91 (k 6 6 11 0xe495775b87f27282304b5313d4f4f08a9917c923dc6c011b8db4dc94e70721ed8ca9a9355a7b6f235f9215e33ec9162cdf9d45598d8da9c5265982e55196e7859001e67a949848c95a9ce6b (by decide +kernel)) (s 107 (k 6 8 12 0x49e27db142a68378a2855927e8a9eb4ab8198da398db4d03527aa54d3d015e2e06177378ff54aee6c0f966b9db3500ab41b8fa569f3a8cbe5b832a6499533e8582a62a678eddac52a0b3c1c0d1255e0e03527eaa41543d895854e6b94062b4abc2d39da4968d06b0b7ce9d8bc51129ce03d30e67b5990b6f9c2d902ccd4d7ebdb36bf1579d56eb0462038650f9a7a78314e247ffa3b121d48ae982c7ad33dbb5d59960348b0f8a44b5ccb4efe962689dae011324c5c0f156bb324655a33 (by decide +kernel)) (k 6 8 16 0x12d73cc6873e487286ab4d955d381cc054f953bcd66343bf568907069561df0b25b3489b29a1a637b964a895266ccf6a97abe4f081e6aab8d763627f9cae85f97581957c360153a4914d6837cf9a73ec293d52a6b7b28cb73c2fb39dcb254b2e6bf3033b967cb9a52749c1cb659ad2aedcf0b4e6bb59bad1e83dfbefaaf5daf32d241a3f08754ea544436696bb6abb6ad0ce7b6899f3b1d4d5e62f175a35f55be668f993395b2f8ba5f902f6ccf9af01354418aca077b6cec4c5983f5eaaa44c454e69e99ede2317f2722af068cc2b (by decide +kernel)))) (s 148 (k 6 8 16 0x2f2295ee44a065f2a779be81ad4ee8c2a66b668894036e9ccf3e1a48b155af23b2655c1006bf10ba2d56a11ab167cb22da846ac5ad362669dbdf963656c8398d722614cf6b17b20aef6a7755b40cb848ed56614e57069cd05ab59561cdca326b55d8d89c6681a5a959a0d068d781a3c1aebb48bb2cd22a54db98564395a15c54bbe8a2c12c4ff2dcd56268b67c0c2bfcfe7ab2cb70b6c97a32ce9df2e585762a9ca917a0a462e1cc6b (by decide +kernel)) (s 83 (k 6 8 13 0xad9da05dcf1a72b9e1cd185319b69de295d3db3c1c019b00cba2f56dbc93acd6de44fca2f966f92f4c0dcf1a719425a71cd9ded9bf56ab88f3b14978b8ff2103b1b131db7cada637e3e49be7cc952fb4957c34d854d570f67c0df3879ad17807eed36a01e0c58256bb5103e3e49bf24e0c366bc191615ca8d30e8d8d8bf29298dcfe5d16189b702b04bf704e1c8f7e100acd9cad8b5b03a2d1201c959e6513e5cd9dedf2f479b206fb7a856f505189e4d46f90b02b45aadccf366e596608135c9158a067b6dbe5006c4c10aec754ff6c320e19f3a119747caa1717e38ad09b69f81d8d8985039a93 (by decide +kernel)) (k 6 7 11 0x356bc8b8e5f8b5c68f9227892bd29da6bc08430da4ccd9853e5d380dca1500e41b7626a348a56a12d31cc65af8cd90ab4222f072b508aa4745b0dc3df794967d68637db20f6af7f61500d89f9e24f6bf2d367b579d967b736c974262c19022c2b (by decide +kernel))))))) (s 101 (s 119 (s 73 (k 6 7 12 0xf2b3603136499e19337478dcb2cc108d103f1126d4d103fe6e51cb7e0e4a33ed8a39324c11f851859e2499f0c92150ae44cfcb61b7986ed4726fc5180e569644b81317a96a69b51bb24af5e70346495279f0799aa402c069ce6692c37d1ab774953976a25c098b24f4deda57b2ce98c596a65e2547ecdd58bc53cca545fe580e562bc1d16c173340b11260311873 (by decide +kernel)) (k 6 8 12 0x4502b018a41d89ccd0eee584d01935cb12ff3837801e2b83edfc9f6c53d2c39c57f999a5462ed446d926f25e2938d4c0697026c94503980c0b16e4a4dc4ad2c78083a2d4dafced307267f952efde89d53b4e9f73a55f8c5c44530e715d56c9f3de44fe10cf4f71ab34c093cad16b137dbc733ccd838978d92034afe1c3372f1d3c0828bc46035c80a15898933126d4f16bf819c96aad2e7c971b7cf0c73c95598b32673345bc9741f2ded2bfbf7266d0b3e3b1394ca4977295a2933da24e5259f11ab4e3251be1ed51176d531386f92f7021664ce2b01a33 (by decide +kernel))) (s 116 (k 6 3 4 0x1a558e344b812f3 (by decide +kernel)) (s 115 (k 6 8 14 0x1f9e2a187fe78b9395a5e8624cd6d268715a29121327b960378b35a9346995e246bf97c2e8625a6d12e549a106b406a464d1fc9a2a473e4b02d144f93dcf1db87b2746bcc92d493c0bd52e454670b856a4bc9825817169cf13b5c78a106925a4cc4b3481496937b6aed20d47112cf1888b321a3b5ad60374f8a9cf06a7726f979134618890f5bc90169b72a0936e54f312a18d34556d0126eb40b94a2d6ae809683466082397e61789da5a685c301afcc493792709a1b58e5b26309bb4675a681ab12f13b42dd76bf36a8634c06f310b8ffcd0e2b8cd512801a70b54e1005e6200b348896e8f1059a305b5e2d0241b4d1ccb7a1810d321873 (by decide +kernel)) (k 6 6 12 0x1a9d6e35dabe2569c6e9c89ea741a74184661c41af371ba12687755a9360ee5d25cfbbdd1349b0773cf9f24890370f33c2e1efce798f780ab619e8d0b84bada1911a9b13 (by decide +kernel))))) (s 109 (s 91 (k 6 7 12 0xfc91206a2d226f4d16fe6ab1a70362be4ba5af8a645dcb13eb85d912644dcaabe274c526d12f147e6934cba1a732ca1ee7ba5af16f5444e1257d1a787d5ebcef3aaf5c4bd2b5159858b71a715430e613705d34ee37956b972e8071e68ef9af7d57ef0932d7bb672bcd353a1ee69628fccd9a33 (by decide +kernel)) (s 106 (k 6 7 12 0x8af425c568def455d198869a2dd384b6384c02a752a4e78bf51b4ab0e645c499ede3fe698549adbc7835d9d1981371b0c1bc48446a66b45b4b5dc6ab1187584d802b6ce8cf16c72a86b88d8e60cb3c44a55e52d34e63b556e676ba33e21660c971a3d65900430e624cb6e9e1354e56ad0d2dbb1c5a69cf32ab459bd100e785af3 (by decide +kernel)) (k 6 8 15 0x16d4da9de8669567eae5f2957355e68de56957358e68de4b81630dae795fd0f49aac5e72b5786c35a8c8a516fce368973cc4d92ff8bcf06bd5144d92ca998d5271354903b1b3374c64eb8563469aa51a75ce85be1056091ad398acdf55d53145522d948638d21bd58cf21c1af35893d53a7b95e40daade846ca4868a15fa8d6f41cf0b667ebaa87d5331abc94b1fa56326507a0dadc44b160901c9216e70c1334758b31262a2dcdbd2a1674fd65729278a553d2f381a4b2775a2dea8eb11a35a161cf0b5a644e56911569f3fcee7729cc899ad72226e556d53bed91eab4ebb935a665b8d3ac572ea5e721c2391674d06edeadcab8825a74cb6d975a1d68cec6ab24edbb4759f3f37c6e1a8b7a222c1255cc78a092a7b5ad3e1fe789482474aada1c47587334c6daaf6346735813 (by decide +kernel)))) (s 125 (s 103 (k 6 8 12 0x14b4d6c70d6b733260355b80d6a6e6434503aed3bd19b77aacd2d349fe8ccd33df41aed1062623384a31bbc73365560367b80d56e6cd190e0b3daf98a2ed3bcc9d56698e61932f546ce52d5796e64784a522f500e80249bc73bc967cd9d5754d065b56bc92584ff3aa546fc54139c4de0a45aeddc3355d46a33167c464cd2add76c1e8aed527c495b5c800dccd84334c7725b4106c11f84fb41b272660351bd0d154db9e4d161b3aad8b (by decide +kernel)) (k 6 8 14 0x14ab5c8bb0d3ad4c50463374765b4ddbc09ba448ebab74c5096897a195c168b5f2046264f320b466880d82c869ce968cdda219a484161ced7b267912ad12e244ce4993f47224027c3b5125064e334f7dd9b93eeb6d9fa982c884cc08437ac1e213fb69f04f62c5a44c866c71a4735b3c868d16cfe1c5d2f031a43b18130ad46cad82cd6a77ada64778738499e8cef3c04688d3e71675b73b2d12343a18d3ad13046ee8cd8ba2ea69d1a8cb9a44886095ae65c8013a5bee64349970e6c98a065af3268cd76e2609c90d345dc99ab563904d579266b55dc9dd321ab3748092e74bb64b993aa4528488933280321ca58699384966aadf9d2de768c9d57560932f4b55d5336683 (by decide +kernel))) (k 6 8 16 0x1d969ab5ecf6e01e8c02e44e2bb3d933e011315b3c4f649330cff08b89e958af1c4804d59bd6899f47ea44ec507d1ed98203c7ba88f7c59ba5cb99323a7341c2e0cd98e47354cf2279e44f7a5531da7cc89e2890f2f4ff28cc09ca5923ce888bd315a4596bb776491744cac958b5dabb48b2198da211e869f1cbf2569a2d13cacf6b17b5c16d992e25cc6b97218920cf225f09932315b078164ba493816264d2fce541e65e8d19f2440926de1c1e1cdeb85a05e726c1a0141667a240fd53ad07a91da65a00e78356743 (by decide +kernel))))))) (s 119 (s 137 (k 6 7 10 0x6dbb42af16b6564e44ed6b530e70ac3e9abc6dda08d19d2dc4e1556151b51b87246b370b288dd06bcd36a32d752dd19e6c2cdb5dd5705b3cea2333e717a3149dd171b4c09078355f56a5535513ca5a9ca439e10b6b8180d8a0e48d5555a855b504995ab4cc63b689b6d738ed6a6e4e0b658e2cdc2c1e3c9a7c82fd792042238fd7c3537263cccb (by decide +kernel)) (k 6 8 14 0x21287a7246a1e1cdd6a0e969810eb519c5aae046ee444a676a3cb4c5059a6dbe57159e119d8d56c1ea9368f7eef0088ab6ab8a6d9a24db55c96ab278ad6a7c5cadf16116c9d872c16d4d198736270be7c57a6e2b6c74533526d8c5b96daac12bb6af6aa2f8b4e66b6405e641cf93446479b15f0717f269b8adc2fcb94c39b132dbc5aaf5fb4c3992d4f9c5e8376bb378205763e4b9f01adc3a8e532910dca649b27076341a335e69b61260846ee3fc8b7d273345bd509eabaad95c60f21c66711a33a665933893251b8f15996516c164444cec425933e4c50b713e01e31315a8a33c3c78a2478a2796629242316e65b2e327c5c416235cf545e654b7c625f161cf16af0563eaf92d3699d19a6d1e25230cf8f04a6e34cb44f0f1f1685853 (by decide +kernel))) (s 125 (s 116 (k 6 8 13 0x1cbf414ac4612ab70e6e35cbd4ea5e992b9775421a1749cd18436e3e15b7f142dd653720e6d4f53142ca1f421699bd37285ae44356b4e70a8ce36b908dba35babe771fe285ca79cfc839b8f3281131482870a6583cc85284ad4eee5cae564fca9998de6b3194c65cbac470b8256c2988bd19d0e1846ba73bad52871eeadce699e470dd61cf0b54853f2158e60feae16992e1d4638ae9375c32b648434699021a05bf341c267adfcbca65ad0e44410c715850674bab74481683467a9cee8a1599ce699e466b6483420fdd5215d5a0c7699eeb0e603 (by decide +kernel)) (s 107 (k 6 6 10 0x1c6a333274fa350e643d5727023dad92d2ed68772ac699aa377546f208705a29d75ae5b748bc5a7349a8cc972977873566397e12d46316d44da474db494bec6d5970c629c3f8d0b (by decide +kernel)) (s 115 (k 6 8 13 0x24d04c53f5b080872350f7ae1e05c5bc5207a0eebc4bde75d1704349fe5c03f0ec612d68b3ddf98483a1924468d3a6525f8492e70d0b24bdf6324b9c42ded376faa5bc69dd69cc1340cfdae44654481d890b54ca66b997630cb172e18d6b35ea14816335afe6235598f534394b5e65e5243b5b4755109534debb1a0d26912794ca1f5a336dafb528062309f698448f375b5dd968af79a6386590d37de9754991246975f561933ee9eac7b4d728af7b6569db7ea886973e5a67d0da9b65aba912a8573b9a3c11f59a6d7f8e3c2f29873 (by decide +kernel)) (k 6 8 14 0x1d6d1e2f45c2d24e0397b6b83b5ccfc125a33b18adb5b5ce5bdad6676b6d64b218ad238563b5061cf32c4a175885111cac55341be785666c6493ef602b59da6536534e2f0a467834614ae8024929cc46b9269dd669722231304eb016d8466073e480ad6bb4c5e936af8a6f4400ac229a81775c2d02caf43f4acdb6dd6d2adf804c3b5c80acd3e4c4d19a0cd429e9a13b446a0eabd09a6c44abad36e5136c0e1472432200e969124615873718ed45c2d3b8ad4676705eacf20398509240d4698edb19aeb00b43a7076d97dcf24e970ac5cb894391a784c535dd280783400d014af0b0e775c73 (by decide +kernel))))) (s 127 (k 6 8 11 0x8973aaab3e5d11cd06ab7f58e65cd936dde9c08c93877ae59ae22ef71ca49865d2853a12aeb567c5bad8ef93518899aef4d12f36a9cd0076a548adc7b940a92e26d33f467c449f16b96749906a61b79a45f2f94ad72ccb6f15250493caf49413ceebaa6ace879348bc648baadd2c3919b6e8cdeba0ea140a5b5cbc111feb92d16c5eea670e05ef443e515bd580cb467e5dadf3dd539d0da9b13 (by decide +kernel)) (s 115 (s 137 (k 6 8 13 0xe4a26468932ec4751fde8c0a17a5a3cf1cc84b6da67e57d22506d4de6fd5bff38235269b78e6b85c27c32d54d5f9c264617c0c91263fafd444a4cf71a24c6b5cb3dccd733d0a133c4715928d32f44cfebc3c25ad14da244b14226b5ce923027ae113da9c71af75ea6e9060836fb22e9b4d7b3336df634c89e57ebc744092dcc63b44888e4d6bc4e2499ea4686349a87895ad6a6e4ce9a6d6a2c8f349a6d02d0665d53648570572e842015cbb578a6fcdb6bd094a46f30bacdb27626d4f867360ae8796b45fcd93b176a785966e8c3a8f335c2fa10b6cc86cf73856bf4bc0da9c261fd389665873 (by decide +kernel)) (k 6 8 12 0x7daf7b256929ea3389e84b5853457a424738345beeb21be5e2919c22423af0c89c29a23de4fd4f587381a6d1e51213650849a81cc144a3733ccdaae8dcce258730a70ba04f49409c44b5092c42587381a6d12fa75d3ccd4db03eacf23414c69b256b64c1de9068ceeb02d1446dd53311af48b429a244f75e968a80298af5995cdbffb17250775c0d12b426e85453345bbd2a40f4443626794533ad614ea9d25082b867412df3eb2584b8d6b2ca0eeb46644c7265d6f3a207bc299df537c3a10d21a8cfeb40fb68f0e6d4df6dd237550ae1ce28ea1c339302bbd2e74e04b7dd7c3757becb12f8b (by decide +kernel))) (k 6 8 16 0xf9a0702eeb4af8bdd695f17b8dd747945fca67ca58681142b4e6891c2fdae1cda9a287118ea34ccf6b60b71bc7fd4a88c09d17436db4744defea9ecdd20089a5b23a183a08e09974b68f231a79590dc44e15238af99d2d15390d66617a30e61369247aa7a8581981e00eea76d0c76d325235e9263548f301d5321a624e59a39a46f79ce11a72b878f30e6c4dce692be12381ea9da89d16675ce4e51280cab0e6c5c09913 (by decide +kernel))))))))))))

end OMA.MixedProgression3

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H3 :=
  OMA.MixedProgression3.closed_to_case OMA.MixedProgression3.closed_root
