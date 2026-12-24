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

namespace OMA.MixedProgression4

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

def initR : Nat := 0x8000000100000000000000000000000000
def initB : Nat := 0x208228248208200000000000000000000

def palCh0 : Nat := 0xd7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c0beb8b6b4a687817b75716f69686663605d57514914120f0e0d0c0b0a080706050403020100bcba161009b91a1813bfb21c1b1911c1bbb015af201e17bdb7b522aa242aae23b3b1261d251fa8a721a229ab28aca9302f2c5aad2d6127a036a3a55964a42b2e32379f3165335f9c8ba1974b709e6b9972346d80908c914f457d3f93959884549d9a566c3b73399b506762483d474a409685415e3e8d6a55833c58925b5c4d353a4353946e77387e79444c8f8a7c8878867f8974424e7a8e76824652
def palNc0 : Nat := 0xd6d5d4d2d0cecdcccac4a687817b75716f696866635d575149120e0a08060402d7d1c6c0601000d3cfc3070501c8c2be1ac5160c0b03b80fb6ba09bccbc7140dc9b0aa1c18c1b4af15b91b13bfbb201e1922bdb7b224b5ae1117a8b35a2a1da2231fac26282ca025b1aba43036a76421ad272f32a929a52e2d598b37a39f2b61709c729e658c90975431806d969a84a1985f4b33346e40626b4a935e9295569b7d3c91866a6c73994894384f503e45583a9d5c478d557e8a773b7c3f83444167853d3553884d4c783979748f435b7f7a428e4e8289764652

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h135 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 135 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · exact h104
    · exact h135
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 81 ∨ i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 96 (s 97 (s 75 (s 109 (s 118 (k 6 8 15 0x6b6923452e96bf721aa5d2dd27ef15b5eb37c8ed227779e796e9e9f2cedbafab6a623f2d7c57bb4976ed7a75ce46c8d6a6e721ba5ced53d4bd8ea6a3334bd046b9824d4a489dd604e525dfa8eb479bad2546693e998c9766c5233e4936dafa4c9519a4baf89e2546edbae76fd6f4d8bba68b466cde631e2e6cf957e3526b226eb45f6a4dfe5f38b7d26922fb9bcc7496aefc226f9fee2345ff8cdc0f3ae73904937a475aa33383a494a8ca9ced0174e079b16958254a26f528c1b3c7b981da44e99b27cfdca8d195ce73d46425d19b9dcf5064d98fed4749fc990b9fe46b22604f12c58970345964eb97d9e0b526b226c913fab91f52fbbe8f14f410b5ca533ac7a59644c16f70f3ae619a7edd391a036a81533cbd7a3913027235d967fbae0a770a1e5c63ce46d091ae7120195362e8b (by decide +kernel)) (k 6 8 14 0x46748425228c849a243ce60f60076ac29a8d94d10171083b51e7089c7305816a5a3147976e03abb503da84b4c81e15f9d2c5472887983ba668bb701b7489a65c51cd1a2c0b21b07f901e3cd33236e9b575cf528bb3a4bd14975e93658b94982cf2c33cf5693538e7490025a640f45816993ca977a5d36ac09a8eb3448803226766dd332e798e6a335323add2cce54b1b1ce0b02ed74f03de7afd24cd7a5d5d351b571b46a55b8ecc299935baefc0e6a0974bc6b730201c163cd8b (by decide +kernel))) (s 74 (k 6 8 17 0x1ca092af478905393c8db3c59a97aeca27de5a9c50d19654e11a613591f0371225b0d2a4d317d403c50079618d3f33e707450fe42c1a0581cacaf538afd255c13182917239668b666a1e39a521e236f7e8bf38e3164b629b48fa586fceeb7ca1c4ea5e26e94733636dd6c7b2957e59aecb86519e5325b2f1b58fbaef9b2d25f957866b7a643417ab7a1964583311a2362988d11a44c4b11a7951c7369adc038571ce9e0bb5f96631545063363b81751ad72979a4996e8dd798963dd43c46cd37ae23528c5f6a76af3b666591789afd14fee4bacb92df38ee4bd23e6b3246eac8035995838996625e0f86a364681d4290375d73042bbb2998a81c2bbb0f379d28380e0b62c183a1609e3b508d8bc6b5dac3c18f3 (by decide +kernel)) (s 67 (k 6 7 12 0x427191aa3844605ff263d668c8d218177cb130774f72c34a9a560ddf2ab808e7947cbdd717c043caee9fa7186495f299c8f8b8fd223c48bba91cc6a3c5ce23151e0c4be190d04e27c9e9e2029a658b8513d4b3da1c7ef75a2d7ef07519f3 (by decide +kernel)) (s 60 (s 118 (k 6 7 12 0x1f99cbf7dac553d0f94f82d7eafc3501b75ed695ca5691c39e7498b2a7b45b647458b7602734b8ef4a3156ccbd666fc592ccaeb7045c274f718bc312ea68a9579a927498263798df6e620b358063d264826dcd1fcdd6c384e90411721b037134e93499ae88f34b74b92e198f3 (by decide +kernel)) (k 6 8 12 0x735021edde1baec4a4b3566c131bd011694f55045f634b303e5a20a781878b0146c562a45f0ec30e7a939a15d97e9d9dd3c4837dcf0f732322d29dd7e90efcb1926db73e5221bf532148890694dc62a87b527784eb18f0aec6b1ea41cf4bac987afc5090a62a734d9a970ad340f2adc57156ae0049b64a6a46f4e288b85948b06f6342b9e748459665374f07c32ca379da4594b81d8d0a02d8b326bb4140f8a4ca0d0b39b27cb70cc57bb70fc7abe890614d76a6dc01cd53add4986d169406e83b1a0dc6b76623 (by decide +kernel))) (s 130 (k 6 8 14 0x1ad0beb29dc9bec7fd7337d64f62f1a3d3be327f9363c8b6a5eaa5ec5eaddf72179934a106f49bae013f48594226e906d3bbaed349a569922c521b4ccbacfa9567e097449dcb345e4f53f441b49b16cb7031c4847b2d83baa5685ea426a5f45836990fab019666f06ecb42aab020e729ad0bfd2d5aedaac9b6dccd6a670fc335a0599399b80fbf0dae47aa5a90b4db070a624c93c7d4f9f23658262d72a5ee6c8c78911694d32454dc775132d1750572ce974e7b4c86e309a0c6da8db1609b3a0136011e2a7c4a8e216145db836188dc12de2b65bae6b41b927865b64645a53acd676b65ba745eb83c523d2996e9d10cec8775acda3c26d1ec5aa78fa9da614f52c7be78f8354c819d90c32a9ebec825a1719c3fa704b3026521a9623 (by decide +kernel)) (s 137 (s 32 (k 6 7 11 0x19a67a9c55469719a2c32cc993753b8a893498a917ae97519967350f32eaef2a048c580d768ab53bc89006d499326e35dbead4c958617b5190164e0bd40dd47eb010b09b79e1da817a462c07a584debe732dd0b9cb162364c9d96e3665c269ed9a81a15d462364be19ed76f75e9245c8da98e60996eb914b3f2e9314d5ae66ac69148d76c5711258aa8cb205b0eeb (by decide +kernel)) (k 6 8 15 0x159ba03709b3909ad4dd9c529d942b866ebe5e3c123251d73e26ca27820e97394abadd9ce41eacf6cd701e2563912d474ce1215f8e994ce9707bb0b6e9e089614e4759052f1cc082d2e69ce63983362ed41bd649321fbe972cc14bc19609699d2f6a0685829f253adc3395dd019c2532034204891828f878375ebc0e137801d8b5db00c90b01468ce930132d5aed1270dc7f96af6b60b53a4d327f9838130cf80b2ceeb22cd61bf1cf2fdc199ad53cedbbfeb6571acde2ec423ba6436cfe389345b636464912fc342d2cf6cd194842dad06fb38f83bcc534dc6779a0fb0fa75431b5cec9d6a8837d9c131e643 (by decide +kernel))) (k 6 7 14 0x3345977e919711aba7888cd9e2c3e72cdd4d6993251201d7215871c7db7d27cd4e07eaf549754f9b1614d2c8691f837063343859619f342bae062bd4160ab1e8454e460b2dc946f4a63cdd5e68f032a75ac29a66cfe85c242b8e5478359a9419b2e9c0cd97126e384dd645f0e13a97675fdfcfb391957a9bc7c198da60e587a9109de72fccf3b5fb3a490dbad2b1e643 (by decide +kernel)))))))) (s 63 (s 115 (s 71 (k 6 7 13 0xe6111c0d1daf5b1118532654ddb9a90d56e9ef599d3ca9c167b556e9344e904596d36cd3c180c196e820681e0e81b98ae061ca76ba1ed74874f7234cc9ca5298a6cf2a10c8b51b800f0f296d82c6999381aa4432db0790d2d7690e54188e4b51a7cc10916d468d107f3267292a25e51bb69b20aef3a76a55c0ee4f54ab0446a3 (by decide +kernel)) (s 83 (k 6 8 14 0x217be16a18c73404f317c44f650c78a39608189925efe1925a88083d0c665e30f913350290264af7f0cabc676b7c9efc0c99620c004ed6c148d257af3934d48c725e2434f24db2610aad472bdef36d9d5f99466a0cbbda17d5e2a426ba33b55195788afe6bb17c125d962a81369d39506c4c97b7bfe49d145efde992f58bb2d7a79ccc76fd33d9e15e541d53c1cd74ad370ba940c862c1dd849aa9241f4df273d5721e331c9093b56aa8acfbb1b9039a62a8083f39533d4fb34cf92e0be5156a4128c0b2a7895dbdcdc0e6eb35821a296bb529f5a274b92f5ce8cce98cddaeede001410aa372ae06bf2086b51c73 (by decide +kernel)) (k 6 8 11 0x32dc10bb208fbe64ab06cb0a95c0d9005a5e5603dc95529572bce9e2980139c0ecc928c82f2b2672be501e6a0ddbdad3eef42b4f90ba598ca905ca7c9860e96e5e9790df9d9f4af3e76dd2f12a37480aeb2662a7cc5eb152a62bc3060b592198df9cae9148cfdceb37bcf6991f3c546c1f85d184ccabb1a8f957bea8ac14d352d2cce2fd51b04a72cddaaf34447fa5c73b586f02938e10c28cb376b0df54698ac14d731e9695b0db3fdaddaf67fce18d86a5153b5aeded69910e09eb2afd54f33a8d32f04823996dbda8701e4c56e37da739328e41655e0e4b (by decide +kernel)))) (s 119 (s 83 (k 6 7 13 0xd6af0e770a69563724951250604e1ceed36d9f915386af4db335cfab05af30e749bafdb28bb5bc3cb3ad298a95f3350e75a26cb0eeaa54a3c6cf86e57db28b4ad86f6d4e5d10c6a9369a0fc1f499a7034674959a67db3a2c69c307749932498e1faf01d264ca9c3a9926e932ebcceb02f94cbcadc1cac2993cdb0a64c4f617b62faa59f2a32f1449d749b67458a95e2ae93a326bcf070e4b (by decide +kernel)) (s 85 (k 6 7 12 0xad83de6a735244e1835ea4c9c31cfd6326415a64f2e44cebd490f17846debd8990d21a7590de1e26ddf904c4c89a0f17ef05eafdc89fa8d103670ccc698e998a9d16d624176b8ce5604143379a54d49d70483b665b784e48f49bda432cf9962aa7d2e18970aa7a9fd74b59b7b46b1195763 (by decide +kernel)) (s 84 (k 6 7 10 0x2d683f79cbcef0e76b57da439eaa5e214635caaa8277c939672a1cc56b720bf2e1615898d373b9150b85c99bed29a44cefbcd5f79cad26ecc46839cdd0d7844689a54b4a0e6794beb22351a27492f86af11f9643 (by decide +kernel)) (k 6 8 15 0x24c77d5ca6e98efd5a395d4bd9a5b60f5e67495890252880823e4d488d669dae7982c86a351b0c1e0495f49dac93091474c9ba94baf86e97ba21c2a8f12bc0847c5d574a354a34ece08eb92d41e38c159ed8359aa0dc2f7422eb71b58b81341d57036a93325cc40d1af6321d2532941e4ae33b6705a33c71235a8c725cc49d71ad56c10d560b8db873e20fcbc4c1ed7f92002d1c48de74e9234d66d9641d164ce9289e3c79ea541036f1925a51f519071da40b7da144a17992d88216e6d5c5106b9cc908d7e5c1695e64c6c179e3c86689b5f2aa02cae144b41d93c4f9679cd36f0dd069d7e5caa278be1aade2b670bc7d120c4603 (by decide +kernel))))) (s 109 (k 6 7 10 0x49c3f1e1547b1a27823ca9c471f1cdd4b9e509d63354e7dc968b82dc66402d7275ef23df4bc6448e7351ee546e69580dd40f4a51b56aa3cc02744d15ad39ae34ac06692efd4bae8d9c4928a9d8db1ae3318f0d257cedbbec5d312c1f1643 (by decide +kernel)) (s 107 (k 6 7 14 0x990015d329cc469d70506358cd4e0d25f2a34ec688d126e158912e2b11a3ccd9cac815a3ce0b4c8f724aad969cf028db2f67f3ae35bf34da778f771e65ce87b2e0947e8fb50769c0d7e4130ed46b867ab97d0edbdb68b9ad200ce982f5dce834af536b3446647c65f98d381b4df3c182419666bbf24ba081c64c5ab5f63b541b8c0b (by decide +kernel)) (s 125 (k 6 8 14 0x227193c9834c569d3b9aa5c8e248582f94b7bdd3475f131d8f718a4c46c65b9cb215320381a65498e486c910e19c65a980ab70864358f53486d5059252b8ab708641b31e28d2574ca510ec6a50731a66b04941caedf263982c8f674c89827848a0fb4de3c13cb612dd9582530e4272854946a9789ec866cc16b356406348cb74a4331c87072358d3f54a1d3b67c5ba52f2ae57af9435109591344e0cf297aed11bf35541b59a2cab01a252b15d235aaf9694c2bc5d5719df052df16086f3535821afcb35821bf36f9615a533a743 (by decide +kernel)) (s 121 (s 143 (k 6 7 11 0x994cddec869061a1d08f5d212259133495e4b8b5aba57d271cc49136792cd9ca5f83912697cca332ae87b98e072c6c773a9a4a7b9dccd7a5e55aac69b39a2331a7192bf8fba1b7a1ba4e2fc7cd392c8b (by decide +kernel)) (k 6 8 14 0xb931b0bf28763a998d02cbc47fbfcebc7f5312e1eae6ce3e39ba91e149894f8f1c8938f8e623542f75dabde29c224f8f9cd37d241c49434af13ae3ed2fca1dd32264934ca44f2266c21f1e091e8663250e014d264e88239e5da466cd196495ef6c12c96ebc732264bd23c2371bdb723f9962363691eeab7237f6f16d5ed36ce921c866bce36e651b800a6e0ab1cb9c73f59a95ea3ba714c94a6dfee53035f8c385b9dd7948d74a925e6c3612dccabea699f2efc61bc7db17991381a64d606372ad2fcc8572034f1818de4b31c248497aca51cedce13d5e538c22703352bd2fb2c92948e624c8b (by decide +kernel))) (k 6 8 14 0x5b614bc8996d224b369a27cb702ecfafb7a9e640844f8f748ad1ae2a74d04325b139513d0f993ac89d16bb53245e069b73244dd265d899d65344f8589cd6458aa1e560166f7f04c09f28870420430ebba659b1a45074a71ce12b9842845c1d29c2b8a3c8690d818521b9fd97719172cf53099af0de8f36742930b8c8b219538da4944f53fa6a5e9227c7089f1e8935325f35db25e2641a645ba4450cc723 (by decide +kernel)))))))) (s 69 (s 103 (k 6 8 12 0x9cc53aa2936a011c20dcb696d8266a8321bf321a0dce9ba8096e33440051b04c3166f41bf30671cc2684d1381df983c76f02c40847f982e808efcd6b2afd5eb9175222e704a002e18014c1da06491dad06435ac339940235be140e8c2a4e4b2a60cd2b81af43be0fb7d4d9a40d6a707027ae134084603e51aee982dbc0b05760337e67cf3399b2fdc41917a6f0a2ba166bb2e7ce120fce3d8c4b (by decide +kernel)) (s 133 (k 6 8 13 0x2e36f5e117aa09e4a004fe8e92c657e0c56eba4dbae04c4ec6913c44fc585be8529e595783a180d4c91f078e295e345917d4b0363560f8b72608e5c68911a971c882bfcae9435db746215156aed3a644e8b91c3ebc423d917252a1629305cfb5242b549fe5783415a4149067422745ce4423c4e3297d139f0428e4e9eabf24ba0e0775e67cfd51af33030e5e60faa042be89c68352c06d161e181836590e864344e9921b25e4ca88709265d6435936447c190d8c8fec6b54b8e15f9250379b05a8c54b92b0c82e33792265c8221ed7637ac9416511da6d500202982fcbad4a59c30545c4bbd76a052ed546f5824b790ef7982655836790dbacc81474cd5069590d1a60a0750e952f6b819f3 (by decide +kernel)) (s 143 (k 6 8 13 0x7cb573615e2408950cd448051e8b0ca8e3e8356e5c963b9a48e2590db38cdf3c8e6ccab05c4d012bd11a096431ca9743e1a26102313811323f8e456bb3f522f6bdf2e4886a29992e335ecb620e4838b3e95063723d913c500deb3e0691c6f59f77b36745a224e9d25d1333cd904793f3928491cca124c626ece06f911cb6c10d6c45491da868cb31b347e70d47633cf1f34abfc81a2f11ae21d99a91c6bc3e4341494d4ba1bd78e97466e5688f258a443f147f9f3e6b1604dfaf10f4a33ce926b160a37e764d134315a8b4bb8d01d46f7e28928dc3703a242ba1c327f57458335daea8761038628c8247660b074ced20d4b948376069dbdab519f3 (by decide +kernel)) (s 53 (k 6 8 17 0x268e5f977b1e062a79aad2be93d62964c5707a1a366b4caf545d8a57382a5f033e72ad574000cc5213769ab1c8700017e5b29f294d235bd74af4f406705a8cd28f100abd57cbe3a344098e4743464eb901033e64b75e11380c198537cf1f99a1b5ee5cc68ada2d552b88a1c8d11bc0bcad964340016c35ab75b8381027033e70c223d559a3423a1a237a2837e70c1d384a35a5e4916e055dec9c22301bd639108d9753dd33c880c88b1d11334518005a8a201833767ea675ae3cd5068033f0d117f99ca923055788070d6ba1d8d5a7c81726f63a00ccf22049455eb915e2c0779abd1f2cf307e2e7227b1bf359a1dece036b7ad720dcab9a8316b25abe183c06e136ed6f5d1643 (by decide +kernel)) (s 118 (k 6 8 13 0x296faa56ab4de4e6a670270c4bf55afd6c66a45ebbd37078697ba987522e6386c364625d0e96bf702e612973c5ee9833b5a2cb3dbfc26d730210d4ee2b40793ba4cd9d472af902f674a067008f755b1dea553754a950c56d8d89d640e244b4b75bc9763d2d8691761ae5fcba6fc7927789a464a4aee0484f9301a036cb625ae17b5d2f48e2b9924db9ae979efcc09d33b1ed6f5d2d7bc269e6c9c431eb1a7ca0dc76d32d5c0137ad076ae2bb84daef6fda6f6592890137aed6cfaee04226e4e8b (by decide +kernel)) (s 108 (k 6 7 11 0x1720c068e0c09b00f981304e9d59900258343f5ae0be11dbefcb8cd4a3b7e0ead5b2dea34897420734d1127e6e94487066999212629cb1a8b930b483e1bab563364eead59a40ba0e06e309a7c8a6a78ab3a403a18e5ce74fce972712e2a0b (by decide +kernel)) (k 6 8 14 0x331de36c07af8fb14a82441c18e6ab4c9d1608205e06643e6434b36910d3e7741ce64c99328b06649d2fd51dda9cbaa8cd8ee352a59b5e3937adf2d7b9725ad4e7daa6ee5c76d37b7fd706b7ae8b14c0a513c76bd76fba6ff903ff34ddeb8004cf9836b04c267402fadc534dec98a437f5de982972674a2c1990d10434418c0b837a515aace989d2e976b8ca2ece13a4dab7fd720b1adeb09a6752312df537fc880267cfd6954b8173e625d8d46cb5ea14e9e590d3ee434fbcb324a002f3237e65b8837ae12fc066ecdf34540f8434fbcb365cc8de7ce06b915a6f77bf3067096afe4ab4e835c261384d86b734a20deb82d4b (by decide +kernel)))))))) (s 51 (s 83 (s 60 (k 6 7 12 0x3121443794eb63c72ebc5a37a0f5c6e37eaa0f49f296d823a93ed71cbad29c6dc4cb77a1ac99aedc4bdfaa8c966dccf281ef266caca27bd20d29b8ed214e3b2bd73a02f72d34eb7acc9f26f6992e94be4ed629a2d138dd73272a6c981273ac49c643 (by decide +kernel)) (s 53 (k 6 7 11 0x236dad43bdfb7c73aa8bfca53f2f59979b74b85f4b4a9f97ac07e97ac2695c24470578e2333ca31d42b03d284376f2af2721e31c3abafc3fcf1ff375d0d4bf692815ca903c8e42b1678441bd6e3 (by decide +kernel)) (k 6 8 15 0x3953ed27dd2b4cb8f54b6c97279664212f3488758970f538edee365baaf5c2719c34af92a42a41ce29157a52ccbdae4996e2341c7aed32569b4c978cf8695e13866437d40efcf5d2e2b8de0b098577b613ddf69c2709ed695864abb0dc63de75c728b61b0497acd83db9c670bd2dd7b5fd749b2fa5eea36d6497091d470d9da78ef465fc9dad5ee1de4417f97e784d4b54f93de04c64eb911a43ab7e593a2fda041dd95321a497bc59850a453b5e1332fb6a57f54ac4b7575f2f8f22398a74bf9f43486f935497b261cc557805dad7be8b3adc68369a83c883f7df1325e2e714e3014b148a486090ac83665ed7b9c6fc769be417fa905192e1312a5b84be6f5a5663 (by decide +kernel)))) (s 71 (k 6 8 12 0x5494107be36bde2cf11ae3ce368b7c6efa4a9629e263ce938b8c289373b92bd60cc1051648d8ac66a38e61345f6e4eb9dadbefe21ee6c724859ca900cc30698f324ff724ff7aa644ac81e284abb8b304824bbbdea56259cdc9d33c64f14896137184bfc44e0de4b8e62258d3e51284c8f86957eaf2783314c7341c6d14d25d9a96144c90c26a65e82351b93027cb7435e36d77fa14d6044dc9fe48fe363977c9e34c56b9391f2c203261f374ed2279866800679266f59d68dd492207f01857c49b80718e58b95073db7e8431cdd63cdeb6b14e37844f278648e20067903a8d126654c1984d13c9e1361bb9092f5865db9d20c071ccab (by decide +kernel)) (s 67 (k 6 8 15 0x3f2ecbbc53c78a45243dad4b65b0a518416d326d6f5a8e4bf2a77bcf8258a67690dfe256a7e2727255945be447dadef3e096436b2a77bf39b97c1dd33a4a9cc1289e2dccb14f0ec6895035323d6e4eb9aa9f0952ba4a9d2ffc91f151daedef32c554e4a0cd2f15aa31daff24715d25183332ca9aad8dea64ab583792ca68efdef257a1f3e51afa4ba6e4c54c94982fd429fabd10ff24732227cd462581311b41f38c0211e870c952f107cc940bc57ea8488c19929a88e142a866a277e64b2b45f2da1cfc886fdf6b7acabac84dda32ca8cf8dc269377e32ddad13ee6590dda2aca9a169922e0378b4ca648980dbbc4b8be1a11290d8a9664354f033e6b98cbf3264ac2c0cd46899991474944dd641164932b3e35a8f6b7aceb (by decide +kernel)) (s 77 (k 6 7 11 0x74ba42988dea2ac4ee985daa66ea14dc7089cc8a5faaa8173a1af2347d7ca9be96aa07f9755414cdc70a34c86e9d3d46d5e232af55032bd1540e72ca9c7190e548157ed28311a9743451ba008014f57574b960832296c352f0388519f3 (by decide +kernel)) (s 79 (k 6 8 12 0x39bb5e76931c9da6c99cdabc69aad8efd59cd23bd6df77b28736fd20d374dd477eafeb11aab5474a6169eb369e5cbe531e64cc469cddaf95c87b5aad539df74dc6791aee4d6e2920859b47b9d64cc92236f83deeb72fd5e2e5f8bba71c6eb72675dd34668c772daca04878e63c39b743af098a7102ef7a11533c883247391b4c450b1e60b42e8079d634cd42b1bae548f6911a0dc9a962361655db852ab1a679960041223b853ab8da398ef8bd6d77588d2177881a7f5e2735ea0b7cbd41e35c0bee29e029f2d08c6ddebb4dbc933ae398e44053466735eb6f15123717294f49ced51fe48e94bad578f8e97ba0e0f3c6d2837ae582352cab (by decide +kernel)) (k 6 7 11 0x448a9d67dce6ede4739aa592484217a96758a7cf41c04680dd439b58a81e77cac017cf4ecfd7cf120530acaba192c5e7dd12ec4489c0639808028ca497ad13e78f321ed74332f11ee67e30b2c3ad14391d6b4ae113985531bfdca9a560ce4b (by decide +kernel))))))) (s 67 (s 83 (k 6 8 13 0x758a21a1ded28b40895a8f952f1270315a2dc0b3ee0b8dc0f803b5076b4f2a590dfb833a1a8712fcb11abd0c674b6ba12876a0e353319246f29a37e3fc1341bc66b912f149b92608c9c962ce54f2d35c68349af36d9997356ac69469b506092496b95ca5605d36a5eecd7324c39c0d0e1ad32f6dd6c6bf2ecbb5b27c2f264ba0ddae86afb592c66d90683981313bda3bfa19d6aac41db34e3277c67cacb7e7b9f279a0cf19fe7cf7190deb (by decide +kernel)) (s 77 (k 6 6 9 0x6a4744d0dd40691cc6859af1e47c1f1f1339e3d332a23faa978e2da6d7623b29b0dc5da7c351bd6eaa146a10b146a8026059f3 (by decide +kernel)) (s 119 (k 6 8 14 0xf9856a1a32f82ad84a514b82e7367bb3fc91efcd9e9590c56d25c4e40b9cce40b766aa2c82d464ba7dadb2dac868b60f52f89d28d22dd2d4f078a8b7e4d96eccab84f4dbbc9bf17f48993fcb6b23da8deab6443baedfeca6c48c8535784b576ac7690c685865c0d263f006daee4b86a3a1a206ba8b592e328084ad3782f32210f41b7e6a5e0c86e293321a55a21c7eea59243b89dfb9af9fb590c26a2436210d19a40c6b5d67586590de1a8c09f25144fd76ae29b917dac866a4dcc9c7fa89e4b848507df9faf97c78e23daeeb749936bd6160989c976afcd4ba4902e26deaec9acd8d749badcad9e537d95988bdaee7245c47794e15ab991a88566bafd2466c1617b6266b25cd5a990dacfb73e1a8ceb (by decide +kernel)) (k 6 7 12 0x21a0406e8509c390dfc98d0bc66b8109c26bf392726b35ac26d3741bc0eb15a77917456b42d2b3584d5e747e7c706620c7264372be3c34255a27066633502a0fc21ae4c26c96b59570bb78a8128ff2887146a407d2d1240df99f3 (by decide +kernel))))) (s 83 (s 65 (k 6 7 12 0x2562ad6db7a62cd74dd61fb3503dd6d381acd25bac9406059f7c5b8b7cbc5ad5e298b5e9bf14767c8dfa0adaf3583369a042e373978b1baf3d5acfaf0efc64965c33c71be36598f921455c27547a49d0d76a639263a4c98b302ef237c37b56bc818d47f95e0cd20631db77ed325350a4a640abf2deb (by decide +kernel)) (k 6 8 13 0xe426b2a5384ed7a582e68432ac26fe48694b2679822632c1e874a6135db9e60b3ccd32184db2f37dacb78a3cf91299924674c69e2641af277a74c9dd2f4c4bc4f827e275bf086a1debc2f6963a52d2f58dc877799069b2d9606419c65eb3a764d4b749661249c7259fa60a4534cf09c2a652990c708f5a735c83796252d690f17aeeb2ae1426a0e1c64df64437ef4219612892064902c941bc821f574a4008eb21b9ccaf423319baca6877024194df2ceb84aa152aae548157d4765bd764dc6291498cd5ef40158a76fc500377ee435eb52f09e34920f4a58a6ef0ac69bcd7ee435e991ff048d8a3e6136d62a599aa5391f2b9e9469470340860268d4a8beec98ce068d597e5bd674ccb (by decide +kernel))) (s 79 (k 6 8 16 0x85138d7ccda7abb4a23dd0b1a6f4e3315c7835d0f3c937322ad519d695c27465c5eb15a3cc69e642843447ea5c7712b27691ef1b5eb11a4c73da518343dc48a37e50db48d321f0c86d87f19bda9bab8dc9a574ced3c71261b74deb80d3bf8e95e24123d9de2b4025f4cc79da71277a96a1ebb67ea3c55aa5059a8537625eeb47bd925e8590d438a61a6765cd3d009e654e8bf14be5a67835acd78f65d28d6cbd2df239e96b9c69a5643c5fbf2bdd2c69d1e9e0f408291e1d695dd7431cbd10c62f7a82c56885005b0d76104bd49f98a6afb2e7923a563fd465df1990edce99cd7a460700a408c69d0cab (by decide +kernel)) (k 6 7 11 0x55554acaa9b89e87c25d21414dd0ab85d3c428c52a59f712ec9dadfc8d73a0fecf27342fda3a0feceb045214dbeeb3ca0c20d36f21d3365ab43c1ffeabd65590dc51eef4ca14f6b3a1962a6bc39015e73f48971b2810d32189743 (by decide +kernel))))))))) (s 101 (s 82 (s 83 (k 6 7 13 0x176bcd9af0b8ed26535d55c6eac05b9b35279527d1b2b573a16e6a6ad4f724ae38a663872805d46b571665b515cb31f5eaced4cf9583399bd784d46e99b277bb25d3f5e8a8dd40969374e24dcb31b6cd9692d348bc57ea45366c324cb0eb466e358fa1460a04059a69368b72c126a4d944863769e989657c3 (by decide +kernel)) (s 75 (k 6 8 13 0x2f2c31315c439705d18934cf534d11a3fdfa80b82c93af31833bce9731a646e23359aabd5bf0499251baae9311f0d06ab27c169c79c27498093af81de5871da6c06e5ab9369ad5bd62959a4c6125b96eec119f0c4ba563aa80dd180d05c6dd93868311853a5468a481995e290c95e05c19a0c32ea2cf52244aecf726eae5d1aa066637668f521f6c638f7d3a29977ac5257e844865d9bd226cf1495e6cc6762cfd2e40cbd157a12b44993f20e8ee7ab6aeeccc60cc32cdcc89982e19e2cca069359b8644fa361ee44f100a234624f86a3 (by decide +kernel)) (k 6 8 15 0x3d4e826a375384d11b9f25aed55b67a5c8e5e8c06e24cee5850e836a8f86885791e25cfc4a53b194ebbaed4ab55d0e7a2a576a55a8c19f16bb7d56ba9f4f6cd06b9625b2a28983c851833a2c97d44e748a6cd0bac86d11e9c944e644a959d2d32513b9e0ce4b25d27decbb7d3765e1d40c51b8c321415a75fae9de818a3466bb742a64053508a25d005147a9b73acc6a8d31f08646e598df27565588f8b6513f1e2951896eaca2355af5d945bbd73aeeb650a6ab640a4af16eab4a3e9583351d16a4f12d7f041c358e80468c8c55d9faa5ea3e3c53228b4513d651446e789685da95ea745aa352b53d160cf2b (by decide +kernel)))) (s 77 (s 121 (k 6 8 14 0x10691e25b66d3779040248fa1110f72c46f1e8aed3a202274ddc90bcad06d2553200847c7a96a149d27d2e5eaa324ab9c259929c828c8f790d0226e74a1ae3e2c89eac96250b84c84ee8c26eca64f8b366c59ae65c1166acd539e2a83274a4dc2ba892c554f27a335da824f42c552d56e85188d59c2b2b538e4b97952999384d91c8568d7b250d46ebdc4894f8b62c56a893df6b930d73ed88cd2864d59ba78fcac8b (by decide +kernel)) (k 6 8 15 0x59d3a291fffba281336ec5a34dd0fe2f4913725220d7241b94c0b9862d868b3cb99f6432f494e68cf48b0c08d59925153b0dc6b8d327994546c38acd5069d371a2341e8c06ba9100b8b19909460831ab36adc9a0d3a35b4ca5b25f11d7f3844e834dbb1f94dcb9adb6711ad3acc981304b538d72f3355b99352d171a64d462cdebf4e9d0686dca42e938ca4fd1d036b8ef9a0dcac8b1668350b56f9fa722cc723 (by decide +kernel))) (s 127 (k 6 8 13 0x3d22773f930a8b8cda887b9e235268a1b4c70bb751b0463066c5a25dbc1592e9a36445a87ad3cac26aad63ee9dac254b9d62ce8b1515a33446c341c786113b138a44b53360b30af2aa735a9dc999adb9ac40ccc9b2448f36a9668168311bb345ac4de530ab94cf4b4a859a9331a2dc95cb830c79584d33dd18b82d17eb06910dbdd3a4d2498c911d27eb5262ccebe2cf6a0d320518cf6f0c3265dce6374e65d4fa2a4b8d49ba740e6e9eab831f062d14c7032f95a73a5b573cd8c3a531ac392d08723962c2bfac8b (by decide +kernel)) (s 137 (k 6 8 15 0x14b490a10a7ba68b9f391384d13996a4d1d3df3f588ef55a7890a83aed804ad4e0b4b51b8df6ba8dc06ced6bd782feb066c5c964a64dcb1e6b5f93951856a976ea0460cc8685e8c108a33eb727db54e557782769f8a3320dfe8736437e9c99964342b841ba2d94891c9e97f42309b393ae0ddc865ad7d19a160b8bb5d1993210a08cd6d7095a98b3d28ce0789b5609dc9982cb2eb320246705156bb311fd68d7118d4e0d45b41ba16ea0b15ad611ebb1af6a66b40fd114d505b93d2e4b567cb2799066857e93205273c484df2f561b54961342bfac8b3db5dcd5494353f4a333dac4178e54b7571a31399ad3aea350e23ccf1e59829321c074ef2edd890e23500ceab09a2a24e3b570add7cbf4bb047893af6aa310c351aa706e64c12450475dd5c621abfaf8b (by decide +kernel)) (s 92 (k 6 8 15 0x543cf6a1e10268b5715bf34092544a5f2ac6b162341e6541ed6251c788d8605b93b49a88d06812e8c5daf1e05dc6dd0b37adabac91376f1e214ee5c2732a1a6a90510e23e2d4992b4d0a21c47c7e5799e3e2f9661d4fc4a0ccc5e804614d42b3e1da50e35d2f26e7411c7eac010a7d162b4e9c7d130de159acbb392e890e235268ad7e018d1083154506bb416c688d078352c56a1c2b56d8d4188dd9ab331b442b497a2343ab3b4cb0c6a1c99f162b4442edd59e5302e7943937e3c28c6f1f448711a56c59e4d695e158851833 (by decide +kernel)) (s 72 (k 6 8 12 0xb4c0d0649f394491685965421056d4f5788d689249a7c96d5e666b8a60bf4ab3327e975baf2e1303d2ade2b122ad92926d59ad76e1370685e96ae3db149d269a0d71a8d4256664d99de65b8809a8362f6623769a8de0e6b4aa4b888ae4be1b53f4de64b96f0424f2d46837a3d56a52b33db478938b154bc1bda786c7c9664cd9fa85709b8342f4854971c8b09a45a9464b5045acc26a9d088b2b1edba8f346ad23dab253ae3d0b56c97039a6ab41885495a6d3a88f8b09ae411a0c72317259b34509ae4a2c26e855ad5c9705ea536e8d5a9dee9c9c968c11a23566c3 (by decide +kernel)) (k 6 8 13 0x154eadee88b17dde8c56e85a2a9746ea7a52bf42b392d158f56f44743278956e6351be5e7b409a708b2ca1706a73a831b95c7ba233a512ee74e7c5ee7831f7456fa9d61d38b4502e748df52a78cd3a362334e645e240bdbf4ebd3a8cc9da752fcdd244fc0264a6c3a06f74ed335dc1b052acd4fc3b4bf1d5ce4596614898b3269cc86e96158a4db9283309b44a4ed23cba7494629e8b94940f4677cc2695709a55d2bba3166b4691519ab302629daea70a63cdbe254eacf87897e055a99763ed58bdb18eb5f322b352d39da50b12e7a8e8948a3509598cd06ed44a978371af8317a5c9703 (by decide +kernel)))))))) (s 89 (s 107 (s 133 (k 6 7 12 0x432ddc86422e0ab4b3dde2aa5ede6a441347bee0cfbae06c1d4b0ac398a85e8cc571b99e1dc55ab1b99e64c26856a329b17996dea03bc32dc5439edf4374c1d32a34664e93a78ccb311b17aa9420d5072df5504df03d5dadc90dbad010db190db2f602b8187329a5dd849c66ba669c119ecb63819933487750ec05866e6c723400cf2b (by decide +kernel)) (k 6 8 13 0x1aa2ded646fb6d6d962cb059229ea372458b302f73b9b04795321a2ce06fb4b22ce46a894d9722f2e46eb60f6582116a3772a313c59bad76f82cb9ad9a19735c0cc9e27682a16172b52f36984ccaa0cae6b766892a5f2172b22f92e23397887e70b083814dfb5b17435ca340afc668a4d0a2511ab3b2c97af21b67460730a11194143cacb2a4ca32d137c46f967b4d0eeedc4e55ab346fba2559928e9349566458b33db9de09c6a1c29a37c2ad511959928f9349567b949a64f1307b541d0f2b22ca98338ca30c8adf01e42f1252e09e5d3ec61dcc8d35aa0bcd15e1dc46acdd98255b85e09def07c4d026add19e2b9f4aedd5988cc9460b07fe417c8491ba8e176e2302f144126e8cb53b56c5b93 (by decide +kernel))) (s 115 (s 69 (k 6 8 12 0x1ab0984a33ecd105675eabf3d544ab752f5340ebd485e84cd6e9f9964cf09a4b5722fab2cbf345a57bb047492ee897761a33ae469cc86da4a99996d8248f113b910da198f4bd4f5f09dee464f16e929f8b6eb3c9174325639042f0a6d41459d615a298e0a773c47f5f0d33c1747cbdd07e5afb20411baa84cc6abc3e27d916fb931aaa17e1e0fb21de1595d9c299e410c4655d243884a499ca914d570bdd3f322c5454736d5c546b2127eaa33d5423f355f8c3c491efc6661cd120a45817b93cfd3919d763 (by decide +kernel)) (s 45 (k 6 8 15 0x46a92872e895683428f244fcd18a44b097e7acd36d00bdf9892bd47a5c0d13a7b8462b79cd178b51f8a5a4d0ad44ed43a2503b385fbab086a04755ea8e6eb215782a773521f1e640aa2d76a9113b20884968ae444b57c66ab6ef7a3578a213b38cf69c128f1510aad73d8684d19a8d4206dda28c47f5ce51815abf59299fa44bf588f19a69f8a9664ecfd101605693673f484d19f65d6f9721ce54b11ab344a374e217c495a9c50944755a25e8d5e2822d5468946e84febe2c86a7784f1055564a144ad5e4bfac8b31aaf2a8868f2afc4f799292e97f4e7f2629402f5cdd78cd7522ae605823566b9e2cab3533d7257aad962cf538a7771a90e5dbfd654c8b2cd07e08455199fa3609f65010d23a8d1957a2d0699e3364b2a31302723 (by decide +kernel)) (s 75 (s 53 (k 6 7 10 0x1ab751953e8fcb234e78a9ea312af857559e4f3258e48057f5ccd8a2ac8426aa85faa4b51a42af1c90da18e450f4b15b1476e2b5e9aad43dd480e756ca31f65bbc99c640a469684e46e0654552fa0a31b2b8d0990ec64b7b2ec75a43318281e40cfa5aa90d27d7eaa0769570ee81d9c304161821d565b7468b785a863a7e953bddae60804e4623 (by decide +kernel)) (k 6 8 14 0xb269b7fe0cf2841035f16c62cdf314e2acd0cd3acdda2fbf5c188cc659dda87b183a7eef7ece9e20859f1d3d4beb0777135e9ac03d813f585858726a313c1faeb722cc725a3478be3c9847462350834fb242c604e1abe9235d5283a2f064488ad1043eba4f65423321badeeb81baddda04f122e47a58fb742622fb7c813152183b1c9654d1767de93599eed15ccdf4f51bd4fae9221dbc25a82b8c789ba11f58beeb9a389106315a43176497d9208cfeb7cef2c6aa5482f23e27a36bf2833d051bf7aac8e09f259bc8d03d23a2c09b93 (by decide +kernel))) (s 133 (k 6 7 10 0x12d162713acf8f51aaa575ab8ccf28c2a27347cbac41d170331b77c9e394668a6dd47c792aadbaf5bba42aef923674920a097745fd7eb097671995404370e4392d86b0d6220e8b0261d278f0a03f10a0e7c97e5df258cd2085d06dd6a354ba2e062b7e8724cd2717b4fcbbe93edd4b66763 (by decide +kernel)) (k 6 8 13 0x3146ea5c7f2856a353a592e3a5d47174495f590de21e7af9da84ff69330ae50a7e783ecf1e14fcc382e1e8b0276321aa2af30a9a7ef12c74405d539dff363a4bf145178325d953d4a77bac4abd1f55ea74b15b8705c39528bdab18ad9a411365523dd7f5f25c9472592a93f7a14fd21b40c75cd5628fca161d34721bd5ec607b0264bf984fd743d5d533b9ea37e78332f95169b76e3b72015a8abcf22aa4674a0ae8fa59e629d484e3feb84871568571425a4dfebab15aa5f58e970ad09d8cab (by decide +kernel)))))) (s 109 (s 75 (s 127 (k 6 6 9 0x3ab9c69afc4f13cfc4883251013958a1205e09127b06919e96a3e5b3931f17be2ac13a502ec545c167915aa0c8334b82302ed49ba82dad5c3b89046d5bb3 (by decide +kernel)) (k 6 8 15 0x1896a0ae8a13440f7666b6ef73d392790d8a23d17ef2476a78ae5ab82f142615fa8131e64f56e3e36835705a1119de436b53762104663d51cf9e8cc46a0cc9d36cfb4c6a4bb854625155064e66b5cfc590d6691c4688adbab5d2c29ed5aced4610cd6957d7126e36add5af739a8976bc29d25d9b33a4c1feb778929377e92330a7196e6d0506b4ffcdd62086c3b1d2f51378a400b7926fb1d19884260ba76a82dd9499a34850971dd9a749c9232d5094b67851a98b6da6ced6a7158cd6be2acf11f6629b9f6447e6eb6190feb34ce4a3f27d86191c95ebb9fa5cb64e66b1664f92a348d6873971636ae95042b5416ecd490d39b260b91c9bf3360fd2fd58f23b8e9509c28f663e2d504f828d19cab5e85d6686d3190fc699dd988c4b (by decide +kernel))) (s 63 (k 6 8 13 0x2d78bb9f458b4188e7923c97889cd443f3a2c724294368164047c5c2947eeb8f51d574a7931d1e4699d46cb45b2e30d805b58bf311e96b9d60e481891ea39bada8c87984b0c87b4e698ed312369c7891c9916b58f951c565b0c36ad71e639105c2413b7d0e9787aa0cf3edcc45694e2cd9fd6b354ba316b8e54ba77c21b772c4a13c4b8f8b12d46a7747eb7e625c852398d29b5e3c0093be25c623e9d628f26721ed6b4dd5ce679af0e471959a144207309fe62bfc90fd53bed2539dbb58412e949da4371aae1f8f8bb16b11f1763 (by decide +kernel)) (k 6 8 13 0xc4a9dcfd3c36fd7ab5786dfae86886d13a8eafecb851a2304a5072eceeb73febe2e949587f7d53ed91d2f2a8aaf1faf0745f2a1145033e24c6a97c7d155703472e366eb9b5e2d874b8b07e250b9938f8b35a198c36b5ea74a30d0a457c79b3fad66e9fcabc36057cba48903dc743e4a943c5f0510138f8b12e72b5b1354e3a4a0d21f9325a0baa6cdaf0a72a2431bc35b9e8c56b564139e27c8e342643456ad60a6e0ab05d1c084571f75ccdc4298d1914bb1a93 (by decide +kernel)))) (s 121 (s 95 (k 6 7 14 0x1321b77b86d2af5539a563e84949f24498b42759e2e1b64157f93179a0fc2bc2f5103527734ce3dec994ab56679dbe13a798c9606c592a9756571c6956034c4062c4b219ad89a65ab086a11c6b8d31a534b81fd02ede4793e12c5ab2c70950a5d89584712f060a94fbe33b7b323303b1897271dbdf9631262ceb (by decide +kernel)) (s 133 (k 6 6 11 0xe4924738cc7383fcb1c89d8c48176f1167c5abb4d9b8fad8b352204c9069c30c6dde21a6b8d0757e976604d7367d78e84a27721b27c0f123dc76315403992f0c40e312f2b (by decide +kernel)) (k 6 8 13 0x1abc9aa63dd6e34291ba53c4fde64c92c25bc0d2c738981f251bd520dc6bb789565815c2604b35bf5a1341b0de4906cd6e374fe78ed63c8bc3391ca5143f9755d67ef867e6c6e37ef865834a97560bef799a58b4cd565fe72fcacd8526ea2ff567bccab61a6788af45fb90d9da9cc4573cad368bfebba2eba5b82ad5990d12f23f222c66bb7ab34b84ab7fad8b3190d129dcd66ffaf9254a4cf26b633cfd639c7d9f6469a73cac8b5db57e3579159e999acab35112956ff5f2b9d156625a0cb3f4ea9df884556250cdc6d90291e4ba9b549435a45defdd4838d40c31165e567b4f691e83625d8e12243921a4711e56437f222c7f9d2cd487d6c5e2a5d8906956accc783 (by decide +kernel)))) (k 6 6 12 0x25e3d151a36bc960e1cc97402f94b391eae57e6bbb16aca39ae951d7264159ed55aee7594c5a5c966a9df8b81b0dca9cb0dbbdc27356723b9b97ea9ad55d2ebbc96a4d586b6d989643 (by decide +kernel)))))) (s 85 (s 121 (s 115 (k 6 8 14 0x6d15cae166ed350bc0d8b5624d863723277a117992df2ec779bcab342793cd9266ce06d46007b7afb1b1c1416c6a35ac524bff2637fef0872868062fa3629ad30e05ed262f3b1d3f7d6d8f2b14a6d60c4c174e4bb49ab5acd599169b5054dd39ed22fe986e350f25ed23471afc41b0eab25ef5095cf25fbf32ca9e895177bd62b381aa55324e186cef26caa71b25dc6bf1b9c0f36a306b8f2bd1027e653967b48b61d8f07d95ee8724a17a2dead9ae7b66ba13ecd66a1e5f672a6be0d870fd0005a0010982addf99dd0f83ece9fe5b73c54276539f288aaf9546172ca1015468cec67b50be966b5c6e73e5b35dcbc581a537199179580e4994dc6f5928dc9b3c55dad6267b76b5e053fc8ad22d4797ca0aa7a8b4d030553b5783b5b67c5d3c7760b7decfa4a5a136a663 (by decide +kernel)) (s 95 (s 63 (k 6 7 12 0x249fa607bf36f0669046669b73348d6437070ae4b67d5e700d00d66a17cda0312d79f65ca6b86d4e3f36ee335009c06d64a6911a2a1c98d6ccf974f2382f94913690c66b042e43d9ed60bf79a21785fb90db98cd9ae1dcd37dc878331e2a3ea7241efbc91c2ffa17db4e698cd1a3a50fb44fb1a4437e703 (by decide +kernel)) (k 6 8 12 0x1b926f90dbbdcb0bc86d9f6bc595ea66961dad31c811a3a425a2e790d809c01a3bf31b5d8dd3a425caeac0d2b42759467d116991fd818fcb718fc819d64346a724db21b67bbf4b6b0ca510d1181f49cb51828d70139a6f80a9f9d9c1b382c559eeb3add64e578a69865da42f467890531b590d3a01d8f122590c532badde8c79302b390d7ab3e2a3372d46cacc60a0e81487b7c654e7441b9a64956b1ac86917faaa857e4559cc66912f06a5df3 (by decide +kernel))) (s 91 (s 83 (k 6 6 10 0x1b518fb769f586d2bcc05e9ce5aeb02d9d8dd456d9ed7fad8bc5bbf08c73a039e5149b7070a7d61b6c70ac76e69c489cf2b (by decide +kernel)) (k 6 8 14 0x2973c4f946352b03ba42facb1ea411e5697f95a7ab186d225f04b35b946335a6dcd3c3669958aa9e54acdeb4db15c8bf6604d7be6535ef5662586d9ae0a5e6340e55b162b35f2bd5b8c2bd5998c29ba55b9a56b34c1deb157bc16ceb59577983a203847753906cb0e5d3f5368aad60b1e44cd9a3634ad17abb0d226294db35c89df374ba74b22eacc4b35b8dcd8ac86ee35e688c2b99017d9b5311be583cb58f36689566dccc643ecd9cf68f346ce69cadebecc09ae8a83a9d3f5498967594de4f5ec371b0329b0187f344f533da07aa73d52559b314aa54baa6f9cad7a5665590d0523e56e5d8c125fcde0cde55b1fcaf469d200e5e562a2c5ad3457ab33182c52013fd2ad7221a2a13eccd702be62a0980814b474868437bd5989783 (by decide +kernel))) (k 6 8 13 0x3172f7da077da25fe48f8036fed2ae948256039542f83934188664d2c10aea2724312cd9b17085789badca9cb075788d9aff9366ab89b3c1fd78a276212f8bd1acc42e897ef546c21ade6b4c70342b99e468b4af0db5dcc65788cd8bc805321aab34cd8dcc698b7ad12037a98eeb55989a64a05a25f9f65431651b355cbd56f9bd783b1aaaaa9e14d55482b956897bc0f898dcb055afa0c480c17fbcaf960451a2478c03698c8625ab3 (by decide +kernel))))) (s 115 (s 137 (s 69 (k 6 8 13 0xaf34906a57d94a5c8ced3dcbae669da4a81b602b9050e590d23a130b82b53510bcd3d2fb29dfe836e96a5d339c92fdfd9bdaa5b5c0c570be96887097a039cad6f72a58cd3221ba58cf0988ef59c666be9e0e93532566695acd450190d5041dc70988ef4b72d8b15d242ea5d9521fc640a176a0285d59cd623bfca91e6ce0e57d664cef3bb66ba56a4d3d2deb25216bfb38ac1526cf9a6a7a5ca44731e22d74fa1c0d11fbf301b9783c4992b318d5d72846a0cd32f234e6b94a0daf7b12d6fd6b4d6a30c668b143241784f15a8c7dedba462139a603b519b8b0acde21cdd98cfeba1a5986762e8eac66f9105bdebc49700909d8c8b (by decide +kernel)) (s 75 (k 6 8 14 0xa947af0085f29bdf898380044669348d391b758335d8b41a059cbfd3583267acc142f8d5ff5b901f5e196511d7590b1933500c53aff5b630509ead41ab5b29d56232af72f43c88ff92f4d8f0cc8dda68ccc96b64a499260b73320abd1874bd7b71828323539a645d24422e0bfd8932e9ce062b7725788fc47559e7c82398fea0511ad7c324acdf008e62df8c35d8c5f035305ca08e6980dcbecb1f9362f36fd7e372c684c866951a2c84eff56173833278b96257e53abd46b579055d21e57b188d4bc5d1b4c19ce4d26fad026c454f5b8ac11579af6beb5a995772296ab6ef0a2023877655d2c97bcb5307036d6ad4d2836d482c66c1f2ba9e43e5b59a7e5bd66b5dba102dde011823f5190a49059ad4c8682ed4b72f4b (by decide +kernel)) (s 51 (k 6 7 11 0x836ce83716cec44cc94298fd2d1eccd3fc8adc1fd1a7a8468ce2f29eb3ecad6d5b8463d4615f58931f367427c5a0dca655aa404666be50d6bd3d2c2f65d0f411a2b1e8c03e93d146e5de50677840854da8c374f76bd2ae05e69f512b (by decide +kernel)) (s 63 (k 6 8 15 0x1c9bcc903b98d8232767d61b25b86c9210d4be215a634cb5bc0c57bf5eae96f4e72dc0ef792cf27d9dc63261c826d4c9f2f940f23d06ccf5772a32cfd729e2de6ff725fa9ac477832ca9fcba4f4f9578b7f2c1382c36c173668a9f3953dcb7e74b02b352c0a8dd474ab812cf62a67d87d46d66d898ad9cbb73277deff6739a6d4d1367e3e3247a97d905c185689449958d166b59a8f17411e55f5e0d6a92ec392d4e0b93a4f4bc1b0df1a2d98da0f8ad667d7f2f56a92f341ee7e85356bd282fa6a1e93d953c8741becf965cff3bb48be9b1249daf6dff5c44bcd72ecf6f92272e2d8767db5f99e2ac39509cd68f9725d6efcf93a505ad659b4ca36cf6c4da988ec56b5066a9fb90a21b3464a5eb381a2796917f58cd827c813d2de9e33e4e923f40206a1781e935306ff41f9687329ad4d153d06ccd2b (by decide +kernel)) (k 6 6 11 0x1b98ca811f7bd052fcd6e65f16f911f81fbb88f54685d06dadae53faf73b919da8deb44f272988fd6a9efcec7aa2354477334a203e57afa5a8d15167d521a5e2142006fcdcb (by decide +kernel)))))) (k 6 8 15 0x5b48113e599ca72f6223d168b83b30ebd48a8d753f2986d1bde2b9f45c42a348662a0d5992d80f4ecbe4ab1e847d148d52a7a1e451e2b7e9f96351b228f5266b489968b7a675b13fdb6c52f679a55ad5d14b9ca50727e5522b38955a2c889b6321a849ae0709b32a70a27b3a97a069a0e7e6db3d1794f76a0df6596c9d3a08759d16c966f0329cd783455ad12d372be0c546bbcdd1ff364cadd3b132a48cd2692a6cb95dafdef4ceb22c0998d63cabbe6c7a54d8fce7a91db47b178b40ff4c445c28117bd514da281ba5955881ba78d7b159b40c34f6e73d1c0d36a036654c86ff7b3cb6d9d49b133ad14396d21d5f035ab80c14b81c40ccc53678a4a8fcde6d9e05c0e0681c52ccd86f654690165b5f9c0f2b9ad2b (by decide +kernel))) (s 109 (s 137 (s 75 (k 6 7 10 0x9ce6d6eee9ba26ea414cf3a4a356f52cc9eb3b5c74f19c9c6e6e9d105c9ba90532afc6b1e5589102b44273320177a625824b3352f2bdcb35e599b52f224c07e982ea402e4a0792c168e0bfd067625fa615b8641266b44296895e8a1623bd2dcb (by decide +kernel)) (k 6 8 14 0x16ba7b9ef985fa14bf385bfc04c56d9ebffbdf83ca763c532a374a2e5f260f4ad86b5e412ac614e722ce2e489628047a36e70b44f7219bc5a3c433b41b7cf06a4c5fbc56adca5060b0a759327a5433cf65399929995ec7881f4a8f883a505bd6e5d2fd7b3eede2f1caf6bfb3b260ad7f35f472deba561397af15a7c340ee5d0f0795ead1bd579e407f579d2dd7b324dafbca0cc8ccc46d274ffa21bd35341a6de9ba0d72c4bf1ab5c36fd09716c35cf2a03e97d50f07f919ae581ed466b021056b65b96296e64359975b59934b81b8a976ba5fd6f4df334dce4a8b50198d1185329a0772fb38c3351b5c2bd1934ad8b (by decide +kernel))) (s 153 (k 6 8 16 0x1d40ea3f26ddd824218edb658bca64b8bcecf7d4d1ad7950220adf8b8bbd14bd071b407f7135e8b4d7367beef4a2ca998d31b94ece7b746e4caf5e8b05567642a69d91ae7237bd159b56259134c8fe6525a24f4dcb01ab4a3d139656b95c9b1e9b161982eb34ab11a346482ea412ed752e403a4d1ff5eed2272bb3d5a3ffeac4b7a6acc79fedb3c3219e2625d1d3244f1022503cbbbb2f9e542ad7c44fb52ae87c4ec64a07dafd4be2c795f4341a0499fa21f248f95e5336783 (by decide +kernel)) (k 6 8 14 0x1a9a6f336e6c1e6c1ef4ce8629aa72ce68a6d9d2957b51e743b572cb6f535f04366c5c2d31a334dbb5e05f4ca9a6488e4843cd49dafa7d2c301d2815561b5699980d05a96b366292db4fd1e7434cb976ab596d5a7cbd66cd8b0da0375bbe6c62368096c37cb337c88d2a644022da445a219b35279cd2f0da09dee19bacafc4ec76a15ece6c64af0d967b527d9bcd53b3072f427968dc6b8d954a7e7676190daae9269cad586cc86b5a268b524b91363526ac2a7a9720daf5d5981c3691e082995f2faadeb256bc82d744a92cfb458bb3a9bd3d356625865eb2f072fb2e15a99bc2977a502bbf2fead87631285b7cb3a90768a4aac743c71825f13c18b3 (by decide +kernel)))) (s 119 (k 6 8 12 0x353f567f26c64b536c2dcecb4786e9763cadc6e397d963cf186f0b67c9362f37bd394c2bdd9900ebb503d50ef62695f26c166cf46c68f13aae72204b4db6519450635eaba1adc43c0d1d2e258f2b11abc11b559a413a455c0f9428259a44b06acc59daf9167035779118741ce54f2188de541d274b0670429e4356663949adce63b4782b59ea6d3536a0c566b92816d4ee6b73b2c9672a20f95a558ceb626d37c894d6a136a704d7964b365de773d4d52f97afa5a96c5f2f1577cac86592ce73dcf57eca96218b2cd9e2b5cf2b4198c86964b3032c9b3facb26555e9391672b8674b899d58c59ad3 (by decide +kernel)) (s 103 (s 137 (k 6 7 12 0x273b7ce5cb65966435cf1381c3689f4b066bfd7a341af446e835e9f5a28528da1e25703dc91f3953c55462421cb15e3c951bce54b4511b96b5df3e5dae5daf676a3c0a76bc953f896b6e6096605a9d97b1173e472ce068f2962f123082b2e06fb3b55a6e7a381a0d063a0d21c176b48e6ce06c5c0d83957454f1654db2aa6e59245700061e9c5652e590c79ab3 (by decide +kernel)) (k 6 8 17 0xc691e2477be72fd6e243cd94e99514ee0187a71eeaccb277e35780b2cd96971a8304b3fa391e56e37e94bdbf512fe0ec0b2759b01489692972e4624f4d8996502d076ad6ca034ef36060e5fa7e4cb7d0f4c8b91ac4259d69956f078202146554e56c4435a61b5941607bb406b9603cad9788c5b2a29dc03d1cb05eb896acf463cc09f2617f2c782c07a75cb159ef348f0dcd692b57c900c3d1c160a05c0c1d39073c4b2ceb0b69b379a3fa9bf2748471b286c5f2d83957151e5b3362933ad2b4c9b166fd7caea5c49f6e559e3dac4f4e45a397ad785a24f4dcb9186dd3c2d21ac701a3cae16729503a9b0c96f090f2b366b58b3 (by decide +kernel))) (k 6 7 12 0x7b486b17074c91c68e836c8ff6e3473af2b31ba78091aa9c0122c3e25ecc36a97eade9b134ca66b9e2c00e67499838d63fd7291c6482ed804b05c8f2b157aec58136502f8295732b4095cc86c5b298dabf16bba334b21e5663 (by decide +kernel))))))) (s 77 (s 121 (s 91 (s 75 (k 6 7 10 0x6253b8a9d37571d2d4ee8cd2f13394668cc9bae8354da9ce5988cd44bd24468cf6d260f498ad141bd78352f1689d369173da6391824f6a0c4f55aedc5418e4c31704c9836a68cc299aa776127c5a9cd3cf6bd18ea118a967c47291e1227371d3319a673da8313d5643 (by decide +kernel)) (s 45 (k 6 7 9 0xcce3e4345a78c9324e8c1c4e9f070a7c96a7260669abc06434542734c17522fddc44b34202897fc8d386c506c190c0b754db8a830a64946eb5d098ac3e7c3246431540941252d21956e3 (by decide +kernel)) (k 6 8 14 0x1ca9fd92094d2d06ed0467436ec3669aed4a14d3620c838ca6f64816705eec776534098e291659bdd8eedc624cb3a34368d08bc9d8afcd2bdc7909130272304e82361218e0cd988c72a4885371d578e022f8b63354ae47a1017c8860a4307fcd668869a807372342243d99939508458302605e2c506a5bca509904a1907303d5aabe7a2a334268a64e93a04982434a6652f955ad96529c0e69eadd1aa2259a2432ca53044556bb53b8d403225119e245c7923366bb528734c10d034d3af036198e4c6826b46ab554108d34491253466bb60202123e5c5f2218e4684589371e284b480d21b8c06a11e69821b97d91cb8fb2e590f670b17d39110327f3549c11dd53be8d668d722f13278302f2b (by decide +kernel)))) (s 95 (k 6 8 13 0x10d4bff3f90ac94076cfd2e9d2ee10f869577701a248ee35163357e0835e2c2801aaa46b4e08e3c294be5a1a34e365f3c69cef415d65c00c8bd57eec15600ff500eec49ea80da24dcd2243371c8d576f41a67c1817590388aac8769be41d1c1a2471ac5449d423b8c0ea35278a71c2cd2521b5992178bf79a21a24cd48b680b0af133dce8cf158f8a24c0f24fbed26fcaf51f6cd321acda2fdf049a33cdb67cda4b9499a6d9a8c06c5e2e733e46d523325b3a31c9de4489dd8028908b7560a35482a8c9234dc608cc860344a700e4146011ab3 (by decide +kernel)) (s 109 (k 6 7 11 0x2a5cf54d8f0f0d5e1b443a9545b01ccd7e644cc699d8bccbab001c28dc36ff7518ed6e137bc80c4998c1369f311449a9ca2c0712644d5986dfee8b8a66090ae6ddebb34c22604cc6e357deec1480109009e0f1421500d02685ca87423a4459fa98789aa2182907c66d16c8b893c1e578ae58b8a07892ef763bbead7f1019b362f8b (by decide +kernel)) (s 75 (k 6 7 11 0x6a4ba1ab86a9c6927354891c6922a8c86bb74952e34ee2b6a9e99443b1a2f9733e13a593558649f950ee2999264e664f11219d12e744e962b2348b10fab82619d3d506546c3874e0a42ab4e6034da81d7af19fa2d7a74cc32a701c27b555cb28f90eab1192e2d71aed8aa56a40ce9a242ab22ec1745bca0c46eaea6375d1a7301a33 (by decide +kernel)) (k 6 8 12 0x56b3848666a9798c86b5741ded46690d08f64b54a99a605aba4fcc1461021b5583fa743508ead4f27ee923cd3865805bf089b964348f57aa5439f11a3f3c1b77b31c0d0219a24c1b65b46355966fcc95c644ec60371612157bf089d3344094e077e396a9ccbf7448f55e0e103cb15300862bb56baca5824c89d8cd6cf8891ce8cf120c5329b0d16c49ba9134ac8bcacc6a0d26e835000f120155f9cb321a69cadd3c590c088990d0272d8b (by decide +kernel)))))) (s 109 (s 137 (k 6 8 14 0x214820738e5ce5347955ead85a93411b7295c624ea681743ecb9f8bf178d9e1687c5d95ad0d1611c25c6a2502d69e2b5b11a78c2d16c47c5f13c1c4d6511a329626fd721d8d15a8d94ae3874ed50583055790f154fa4e02181743ecf65b9ed7eda638fb3e348783e2f2b31bb9fa7e729d8f7367fcc1772cd885c2b1f0bead12714a3529d640e43e2d8b59a21f8036680dae94948e65c423209de44bbf0d506d665a160b4580f39bcf90d28a353b993dcf50ee239a88da6ac49b0d7388238160912057b4fa33a1ab3 (by decide +kernel)) (s 145 (k 6 7 10 0xa91bcc8a7aa56b90d5214e938b9eceb4d46c912faaa79002d1022d146c912f8d570b546b902f89e0f528786af21bab57897a69c0a8fd4f536a6403e878334aa68744f5e5749c4a5e7424f5683056b90c9448547635789512368b7ad86a9dd94012a21605ab3 (by decide +kernel)) (s 153 (s 75 (k 6 7 11 0x647fa075a7892a3e705d101493e6a4f10380d852efb5a16658e489d51369249b02c334cd19430c991100b5d49d2609d24880792d73f5f4ce878d2d7aa18ad32010ad11230c93712685997490a213a947466a340e2053d9bcd916f950844c1eae8b4503884652c10c90b51bd3 (by decide +kernel)) (k 6 8 14 0xd53efaa15d52049ce870acc1c852091b9f8b35506aa0a364a51f5adf0d1dea738521a11646e31188d1a76385a399385b3e215e482abc50182147ccd50f4dc469706aaba1cadae36e55c92f5e3402b8d1138520a90ad060f8b853e193e27497e29f2a21f80169eadc5ce24e9b8150de9c2f1e57d31c996c130ce281e3ffc51ab7d9578a013a52af72c3689d294ce87e923dabc7a93bfd4489929b9f3c4b90bab60b4e7ab60f0a6493bf56a022635a20464e87d920a273d49c5ad92f974565bfdb8c32a35399900b11e37ffdad5234ec794cd2a489a7ce968feb5fc110ba21ca37a651038d938cc805d0de9e560a0206494856b6e7d5a35e26415c5897701ed6cb4c98e5c00c57a02e3d6b78ff2c09750099017b5b2d327c4d8b (by decide +kernel))) (k 6 8 14 0x2fc709de1bcd9de16e7645d0ba6f4b407650f994d1e05fe16e7e3fb43dcb23ee3558ed3201789b7c4e96120ba48162971d33c47fa858ff50f3502a6765aa408ebb9d88d46065c87fb64d0bb546e0475da8249b11b64ed409cbccf9371a54cf39d0ce6f2d1278d5605aa41039d5214c973b8d6b4e5506f7cefc5c94eb3e6a4c958f0b37a3e65458ca370aa0cf3274b74fa5ae5d580fd249846bad9e43a39cda3a174cd3988d422cd03d0f201401a33566a90bef6d25cb09aa61b9d273a5f2023ee3ca53ee24fab01867cf4029cee6cdcb8b62d2f (by decide +kernel))))) (s 103 (s 137 (k 6 7 10 0x2edb3e579ae1ba56711a4dece34d8b84002c3fcfb0ab977fccd6432da5b72f777dbfd911299e8c0021cbd19a40231d5d40623966acc1c4d7762c936a01cb3bb0d59e9e96e248691382ee5e25cf62ef31534eaa48c5104debb92b3218f3 (by decide +kernel)) (s 125 (k 6 8 12 0xd5460aed432db910870ba0074b51a650f2b455662b05dcf74e27474374913a5a036c9d1f2bb51249d98034e8c35666b271a0ad93a3d30183b0566c4de98668ef5c57af82ef5dcb5ce6699e65cbcac36b2dca6c5e65cfa8e91dc8cb74e80c9d3ca62bd78281403a6f4d59813c485009c6af0d55803468ee358e0302ed5c6b0c0ea3bcda81c9768cf478973c0905dd255fa186dcac162f1235d5990d2b (by decide +kernel)) (k 6 8 13 0x2b2a7acf7703a80a61935dbd72232e6442df126a8c01ad75c9530278910014e95e8c551b828d711239665916e0405039a916544ada6e2b0e59817cb6416d519ae9280a604092582daf606a8311f983ca5067471a48c327595ef072e3cd03e698649464d20e182c07a3351a4e42bf02b85913366b01d648ab2034670b0c2f8a2cd26f9751b4dd39a30062396795ba65bb2e8c0bf32df13f901e8cd40b8981345024ad8b (by decide +kernel)))) (k 6 8 14 0x8abc85b3c2d642b32493a4e334107d5f232205e62ce925ddb8819bc3548b54caecb64b4d82d02f302759c4098f3249138dc3e2699979168371b348e5f048ab3aac8663b5d3ed5001315cbc59ce52f16356a92192eded7fe4866314f135e49d085d4a86b9a612729595cce9f6e27a9e9b1324854abd7751efab77af659aff3abcba1f101371a152724c8d5678b95d0c93c598c863cd69bcd0249eb2eb738f5d2919c4e554b2a9502743150219387efac9d3708b52846a4bdb991aeb59c7170268a821a6f35aed808119a5795dacd2312fcbe1108ded503704516696ee84bcc16a36aff6812468a953be6c4c960f5f3b8132b9180ff3c5cbbd66499ad4bce9a0e5e54e656c44b67dac952b819259323e5af5c0995b13276b10637cf45aa346257a3326759f3 (by decide +kernel))))) (s 121 (s 95 (s 61 (k 6 8 13 0x392879073c14af922923b8f6f9ca1ea40915da21dd6fccf203b19e6af00473a052b21ae4357e62891c9fe732fcc09a172ae203f715738a817c67b5a2445e7c869eb0190e15986a1de0600ebb1a930ce676f955adc53151a5afc56fc10eb2200aed61924fbf77a0182201383aac104ed68347998c86acc13c34466a43dbc72407205891f98a877028524fc0d1ad2643018aed3f0328cd2180390d59b166a0953c29c48d3bf2b815718ceab75de4577abc91d81d603c74bb8d504c9c39a7349a291ecdcc76c571ecc3121001ab3054e3835819a877122320e15c65558983086bdcdb9bed61c8db609385c4b8c860362c8b (by decide +kernel)) (s 65 (k 6 8 14 0x14b4959855bf7beeaaa286a887e7a59a91ff5eadaa712b7c49482b3b3dcbd510e3c46baaf13608f7e1671bbae3762d86bf7c68fd97e765df31491e6b437e157d99ac2bf4d9f358ab3e2e06592024c6f8e3c4dc9cd0a8901448459aa8cd600908655f678ba38dc6f34e3781956a4e14a687702d5b07721278ccd4d789b932573c6606558aa179525fa8e6b62c157bb57956e45335b6789375451235228858cd83e8026a3058c814531259ee7c01a1dbbc0eedcd09bae3725f8ae372ab1f50c76589037c849e8b2c877cc064378a5587552b0907180c8694db6ec7a92c00cd696719b4df6b71c64afcc2b7db64436c7c5c0ceb (by decide +kernel)) (k 6 7 12 0xe4a90959bc873fe4028ecbd6355e2a537e77cec60bedfa80e6a07504afcec6c582779d503448ea0186430c81ec28d59e640e8de580a48824b3dd4c64305123ab8dd5aab33735180d59e2ade175b9d18e6a25d0b9031b17b7e6df2e85cd698110ac32180c1408128491bf38533b1f39dbccf7cdc89692d1218dc6a3b1bd3 (by decide +kernel)))) (s 91 (s 69 (s 83 (k 6 7 12 0x32e2c04805a2418aa95a3331addc8093499aa3744a5e033543a57351a775d5788930bbae9701ba49be8cdd375fd779d3c3093b4706c02319a946f1049031e9335652be19a25080dc818e152f5ada3f66eb57a28924634d3988d74b9639855ada731cda4874a24dc763 (by decide +kernel)) (k 6 8 16 0x31b0dc2f44e853d59bf046a320e2afcf4b31a8df4f729dae7913c476a11d6cf3610f12758f3ec9036e44d2b44de48693463d73b4e980c97a0b898190c512734f33e7e1f12278ad789ec8569582e59b3fadd566dd303ca0f0ea5ba576c333a42c976057e1d0675a30e2b0c0614c9380e6e0c5fe64bbc52be17e602cb154bd06d730e5582e59b321d56393cbf701559d0d40a14060a477e6e590dd3ce988e60a212768100cf2477e6e58e4e855ad60a1306f955e4305f875bd7634da4791c3002f9cb142e35865580cd217bad77f2d2e0403427d9bbfa777511b01544b8df991f417c84980cd69571643c588dbcd00953c5c280e7235c411df9ca48e3c054ee14757ae221956acf0663 (by decide +kernel))) (k 6 8 14 0x3e5d5d74b0a9da0372d581b6c73b4ceea675679b51ba274d26c7e22456603c70e6dd4bd56eab783c5c0983d5a2117ad4983579d332b5bd5f385122b3b19560340fc5ed6bd111570a0742e0c06e10ccff9002bb44960034266cc798a40b8de01a6cc77af5633ad15d5f99981e96eae7faed259121003c93643556f5355a2bb11e66cf4980cd5f8eae7fadd5d42b757e7a590dd2e040331b17e95ef8dc083dde9d5f9aafc4da179d34b81a0daacd4d42bfac148f8b139710f321a44c07658ae9e834288f559a857d689239cd3ac07d4fd37454795a02fc9697e763be73972e8dea815cbde448e5f2863550586e5c79a16a94eef92230ecf54fb75bc886ce76a776163bcc33cbf30ddb8449ae16ef00c355a45c49a240fc598c86acd2b (by decide +kernel))) (s 109 (k 6 8 15 0x10d91a7eadfac162b80c36820c5336e9591384993b56b6cb79126032be724def2a72a01b96091da096e09089daec5680be69598f94dbcedb1bde19b382c5ad66923df67075370222b7a17accd686d43cc64b6730c4f5996a969a41b80336e437e9674e377d5be5f162ca7e6091d599ad367b5b8d43dc690dcb3190db39281d5982a90a72b9557fe7cf86370064371a15c69466cdeb31a4c1c87143f3b3e38cd74661c122801ad65590d11b959abf3284695e84acfd24112accd9be494d9b160321a4a15ed69b721ab3b1a56436fbfd733fed250266cd4b86d46e7452e4a0436ec580df2c3588d9fd64a29239314251f9f0d044e059b336bf35264358bb1aa9170548e59ad252a7e76332d124dd4210cff58e97853613315a5580c147beb386bf2cf8a836655d5795e0f8b (by decide +kernel)) (s 69 (k 6 8 13 0x15219b19572f53a89eabd66b7ba75baa44eb58f331af9d6695ce71b5c0336ea925c0a247aacabc190dd3f11395f55e65fbe6446031e6acc3234e3cc912b5fb5b654936634d19da6326cd39acd32354677555ba70ba73156be4dd4e0d3baf14ee6de06911ebc50ee3a81a33faff2b7dcf566daec899b7aca1301bd9c19d603750629dad59a35f19659139190d15c1e9112198ac1ad6fb2c78aecb8218d38cc92326cf23f18785e3267a8c9285df843dae14d468fcc49d8c8b (by decide +kernel)) (k 6 8 12 0xe682b78244ecbe1a04a722f63b5bc3469b831be4d4c66c03b1644aa69b3c13c79a72bd9663be683488ce55aa40027121cc800b2f1200174640c63cd59ead938ae9ce9a5eadfaecfbb5eab1ef09d1cfd5a242055d5f838448d40da4bb15aa1cf91a308fa3b5fb8932198cd2ac548f31544ab73490eabc1f243ba821b7dc1955dad06f846a6a94664358886b9645ec5e5f8acc8663e2d953b90dc655609120ad72e4eeb55ab322ccb (by decide +kernel)))))) (s 125 (s 65 (s 103 (k 6 7 10 0x10a6a42062a2ac598c54558bb3c558e079f38ca90c7b5badcee5790d1889396ede7df96b1f9565b0c0b15c60f70c598c067b538aa47557c81381d56f9708a4bacf30c5a4d5bf2b01f16b9050b92daa85aa61d0ff9f25cbaa486b93a153cd25d80ecb954602c0019f3a4fd00d3c05cf2da3c1354c564331ab3 (by decide +kernel)) (k 6 8 14 0xf9cbdf2c5da5560bad6577933c175aa6ef9322ad59bad5a62c06a37cbb379365910f52c580ef3e7b50ed21fd7aa95e0f9521d577924b719bb01bdfcd52c3a98257d2d2ab7d8257e560ab362b2f3990d6e39225c664bcbf02949833b5bbd910f945fe64d59de5cb6a94838d8b31e3692195d9e4942e0b773ad998edcbd584731bd6c35f6877f2526fb6f3e58d15297a51acac072b2b9585685df6b50d3b321b891a0bca94949f64560aeb3cbf35dba981857959d6fb5c8342a54d58a8aef33ad8b3e743 (by decide +kernel))) (s 69 (k 6 8 15 0x5554dde27b4b29d08f6f0e6a972ecb4eb5491e4615e320769d3137a18e2d69eaa173ad521823790b3debb485e7cd954f95426297662921b2d5af9cde986df6e44b53a6ec0398da272fae578955e3a5791ae2557f4b4ed3d4c6cb7ae32edcea09859e4903853731a321f30276bd90e37304182dcb756e79e1de43538e97066481ab0715d2ed5bbe08155fd225c9e8064331d0f32072a5a6b172542248e06ed41cf9da536d5ec0976e374fc6ab4dba007658655bc1cf9fe6c3ec75e2d791e64a80e4ba26a716bc8f12b5f00addd6b002cf9bd36263b56fc4c03e68ad6e2ee5c2d7afc5f647711013a755d58c81a1d01d1e530733d47cde9ab306ab14e9b2ad33e52d65cce9701f1372e8604d0b (by decide +kernel)) (k 6 8 14 0xa90cf65bbcd581ae20b3981f899903f9fade9b174731b22f8c465c59ad1e934703c832ef3d7a882e0765a650442c76e814e3ec8979eafea86f4d59817056e417f33bda9073dc01dd48be0b0cf6b7a78917e19b7996c7badb3fb9e6b4d99ada1e2817be31197c592c17c60848c3e981ed7a0c1342f934375bc46a07a19574a9b5b80721fa5430c9756e9fd9850869316b006e7e5990cb56663 (by decide +kernel)))) (s 79 (s 65 (k 6 8 15 0xb4926853c90c699e48efccc69802b51bdabcadd426902a6135d4866362c3685092ddc98f7c243867d931a430a113d9b77e91478b9cd4d9d372aeae160ba17db5184ba4fd243452ace19f6508899d27311ab43b4d8f59a98eebcad17b20cfb2435573aac1604036cf31a345216fba66435683b442d78c103731957881216034ebbe7434a938eba3ab25f9b115a9d40b2054dd50fa73576f04d5a8d7582c0b0ca71ce47f2198f1fcb70ceaa6cfcb411986fd4a2cb7ad8b01da5e80bc82983fc849b3c99f4c423a1a655d1fcb457a37400eb7e74b78809216bb558bc95eb11a431b5d95684658a426a9e0b042982ecd54010d6b56763 (by decide +kernel)) (s 137 (s 69 (k 6 7 11 0xb553a134024321a85f1d2e85db9a734daa3ea32b5ac7d4895f67266a40cc56d9c038c12f7b57edf2f4c62d2156e58807f443dac5379b59a6492e6c294b8d4ed76435d8476a5a43e4f5fd344d0e95a82b506a921cd783 (by decide +kernel)) (k 6 8 14 0x72611380fae1a31f13d8f8bf27afe4a8ff68cd616bbb1813067caa0940f11a203fa72f1b551bdf8a003c468d82670a376a4520fda022503c46037cc641fae05e53b3bf3be7ab756e134a28d11a2a32531a2321d5f4353907ad7feb09bb5995ac07f13b186d4e22b9eb5b81b89b3655105833758250400bc61789ed60362f920047aa75bece0ccd3ca84090c477b58ad52449bf134e7c951a40472801b96acf3686d56e57bb3fcfe5ef5cb97c4cd2adcab21a25ef73d46336d7ef7f1701aa00984d2573c98f59280e511dbf3be783c5d04348685e3b78e4121a80678daa8eaffc80deb62ccb (by decide +kernel))) (k 6 8 15 0x9aa9b1bde29de66798d01608eb5d53d5c46e4fd4baa54197635cd97134d9bd63b6fb8ed3628c538828176bb52fab58f32ec7832ac33f587d604d1a12128900f85aad7990dc502c539589e9546248a6670b4a434cf2ee05e0e1728cf226c3b184dc3bd02f4c5ae68968b97af2bb2f172d5a14def5a72707c9c386d1db6bb7ad8bc715a78af5d0cacd9ee48bc8f2984dfe4abde6ccc853678a4cbbe78a2344f47363d78ad795da92891af8a5633381b058761fe56f7acbcd9fd62936ef9b3ef986d5666372bade7923fd118dba2adebcaf15e8cb018e5fbe1d69e8170e65df7fcf5552df95a2635eb14997692bf0e7b569fd331a57e5eb5f13b18b3 (by decide +kernel)))) (s 75 (s 137 (k 6 8 14 0xd6b5efc257bc144805ba90c078ade146b48e0359b67caff6dde03488e65ed6ea4703e51244807d223996c3728c9eb9ca1703d2c5057762104689394f57521da24c875cf1a6e8c02126f3a4907501e931695865c69146cd60424e5c5d8d495a4f948eec9af128f85093d2c726a05892c655d0c14112ec246881c2b9ad9cc89c46086e683bccde57de4b9149582e590eb22434cd326e69f6f64b5bc504909408c35ce9e24f6b6ad0b (by decide +kernel)) (k 6 8 16 0x51aa3a80e33a82e6c657c290b3c832d6b8341eb3e72512cddeb420ca97b3ea51483978ed629b2db8035a60a0a4de2b023cb56879f37a605cd257ade3b5eb427525b3b5eccf73f5e3678a4b3ee351a847a72d46b5e41eb899918dfce8c32ec6af150f5bd301ad3fcbd703d0f3e62ce951bacdb1acdb3bf3a57aa57a4573b1705d2b9e84e954e24766eb56849796186d706cc8603a55afa11d83b652bc7bc52d443a9a8d7bdd48765c934daf7e86a0260413689325de2b7910d980c1229a5ce316a505e2748070a6ec91b4c12303610feb05d381350290ec74385038ed256bd99d2e7736654e16cf6047dcee6cc898ed4efb4eac00607b51f342d2b (by decide +kernel))) (s 91 (s 137 (k 6 8 13 0x1185023b3752199e23418420fc4d9b8024af96c28d2095bf3e57afd99a3ac16e1af548908604958570a49d461a40b0af9749f9c644805b5ce67294c698d5e042359afcf56d290120108c0788770285fe166f6b2ad96953f0f36703ca8f9b59974b04e36893b8d5615ce48efcc092b62e942690367395af84d0a19033eeb0cc88eae34ae0bc40b54d2cd375c5aac8e6ccd39c2272519e3558920b84841030c8c982c18161584d9ca9707bb01c3d666fd2c86fcf2b (by decide +kernel)) (s 65 (k 6 8 14 0x1d92134fbed27dc6bf9370054a047dd8b7544bb74204a0ba1efb83ac06a304804a4e158b3e74a3902e26814e60b21d5615d290c7182734c06a1e05a290a5218ce948417f5ba81e5b4484371c245f4ef4ec31a43459ae8af5059b03374b697add4d84371babb72005e570a6aedcafb54267ce92056301a037fb953366a4cb6b5e429739c1f4ae365a05b160301a878a44bb30544d1e8911d564386294a100ece7229bbca80643cac14069b323a939cdd11eaf3e42e831ab7ea4a990c06c5bf3 (by decide +kernel)) (k 6 8 13 0x32dbbccf858573f132bec608a5ebe6d0ae2e55d8d49c2d5e697e6136160acf83855ee8bb7b2deb01e562dd536a05a8dcae7ce88f24209eb54ad0f9c5f7b8a6af3652a173242c567cf29856a97aa28cc51f3caefcf54fbc2d85de529d3767f0f9b170aa5dd9f903cf9b97e5ebb196d072b65ac5d16f4e16bd3376235af4b3bf3d4857857a2175a2d13160332f13daf5950d6f5f833601cb6e095caefccc6a1c80a4841615d576aedd8f91b97b13f375b4c56159f30db7cc5e8e3c70e05c2857a94e09de8fcf6ac655813 (by decide +kernel)))) (k 6 8 14 0xfcfe7063b7e53fce2e77523ed794cc6659a9a92e23816d6047a64ba4c50117c46140789e2e707898b332254e3f700f4d49c281d4b9928d03aa5f9e2fcc40665e5307320149bd302e6ab7d280df8093521e203e57afc90df999663be6cb486b9f1be763321663b7e255c078850800a4d8b1038b37a7459e4423616b6cb6409e15ea15e885feec7b5b2d25c6ff76365a4b637a6fcc0b92a2a721b555e295ac4bb582bd14efcec62cc5217e22334ad6d4fd9504af58142967ece43dae10225b390df998f2b34880234c1ed5d2a28c34b56e58d2d6f13e62231db838a8eafbd8df99290c5b9b9eeaa703de8838fd275d93ad1b50ed2a7ee7443be6435b89dc768977a02d041cb757a8596dcef46634c10dc6c580d2b (by decide +kernel)))))))))))) (s 90 (s 89 (s 115 (s 69 (s 133 (k 6 7 10 0x5b5d909a5d97fb2e669eeeedfe9b4d76f35e12e64ccf25b619f8d865df63938d70983b2fd32583b0dea11fa7b32f463b48f4cd9364c9fd5c103d189c1592f0763e198d9127c2469a64017741a67e816f708f01e8e8b (by decide +kernel)) (k 6 8 13 0xb543f259205b0dd5421e59e3d8e499996d91be7d547cc25a4b5461cfd56a4b31ea6efd480c98edf5304d13370fc351e2f1d0b34d17d5df0952e12a342eacd9c6783ad9f8e4db43e3305d6966f0eb6e1376a7332c8b8dbc0c3ad1a41e803a972b052a83d3c990f02cad624f178ec3badf9a2701a4ab01534531864cbd97b167e1f8625c2ad597e4d8f16c25cb7c8d58e36ad593bafc6c269918778271c348643363da6b5d0d93c76e1df2cdd879763e19abf30ba8da8c25c86c8c69eb732c8b04b687305b605bccd2a6b58ae2406eafcf8685d0d85058cbb38134cb37ebd7993336abcf9ff7d2817f22cde8d46238513937a25abc89f470fde6de560654e16ee346c2513c930f86eb7412606893e1e264b75ba216cf64e1b8db22d62331a13 (by decide +kernel))) (s 75 (k 6 8 15 0xb6e2f1ca925a28a8d176f75c2441333cf1190444d76ed5e4b5ae6691fc31dedd7119248d447b4cc61926d237a91ba3b4d4b0cc6dda08c8b21bc990cceae4fe225a4796dda623f51025dd62b4aba1341b2f5f27d244b65fa95e61904bbac3327a12563becda2fa94623d1b2a1731c116ddeedc282fbdee8b6564f2a7c3068b27be546b175a92ca9813b182a09155d554bc1029c4d6bd09e24402dfdae7c1391b528fb24b7cf5cd6b727d973f674b9cbd273d49ce4b7cf028fa73affae2e950bd6d7664dfb3a33525b64ead6be5e1872c6a35e8a349be8e0259aa13adb5b47770b979cb371ae4b0e28eaeeb0cfadf5d6591c6a9eac8b8526eaba33533ad684e66c77704c0e464c3337664b6abaf5188cab (by decide +kernel)) (s 57 (s 71 (k 6 7 12 0x25224525d65a28bff00978b45f454f092fca6a0bfdfcd92645c383b2e1ebccf25118138e62a646592760c6c853e8cd3040753c288441928506f120639e0cd23405bba0c8b2a72b27404b4cb88d1d24474dd3a0c7b6a35980711671a3a5066923c39a3671a0d65b74794ceb (by decide +kernel)) (s 131 (k 6 7 11 0x106b9c1415a9c27eb755275b1a8d51bf5a931301aabb7406b84874b6e64b449b0e2c66bb77223751f57b99253cf384fac32a467c9065c9d8df9c6d7ef25093233c710b15b27115725b279268b7096e6637661992427334331c72d4623 (by decide +kernel)) (k 6 8 14 0x113d7b8f1a434cb21b2101534205d9a8d92039d76351bb455d6619f6722d4b649de4b4af03ee64b766235553dd2ecf94cf91ba4bb98666a334af0ef2a164aba0f9543a446ecd1255d068d776e591af233ad06b93b4ddfc7896e3652aec4ebf95f9ba496b8badd2a5c9ceb55b87749d625b2f973becf7423b48d77228ccb1ad32aa546221c29f26961b2fcaa8346e08d09820fd620c9470962e646722f950eca35ee6ddecccb99972c92d23d4b41b0901caa9f74ccec724d068d7661771183f52ac5c472b0732d4675e8c86f539fb419046a19823483bdadcd18d08b53c170e654a6732d66435cb45bbd1845fd6790c91ee4a5ba50832671a3968cd462b800860946865f2a13a493a351b976411c73 (by decide +kernel)))) (s 77 (k 6 7 11 0x15b49b88d0547a3849571af522dcc573ecbadce7bdcd2837cfd198f523454f89a0db10aa0cba5d03525956ab72924d7c25031384b993745ba9512454c6bc1b2546f72a59b25d915daad81afe783e1c3a06a4f95d1254582e171ad1279a852e869c792e0ce9c6a4b451ab1d17c4ceb (by decide +kernel)) (k 6 8 15 0x55b7798d31a7957d7f0dea5bf84042709b0eb75b07b49f3f57a02c403fab7cf0e3f4f4266351da6d2e5f6614db9d7c5b8c94331ddc90a1c3ac06cb544280cef8514c396077e665a97d92bce95588ab509ad769d19e5184af4e3bc8d5242393453adcb15bc1570ba1efcd969d665fd71945bbce339dc9715372492ad6aef4d13f5e9c58228dbc2a156e401be4a8ede4bead46ddf2b0433dc8a5bf32daab5875b744253998d149857b93eb4262b7828de08dfcb0251a070e7891a15260d60fe946f500e4b3aec60b87154264b1cc33bc258e7d992ca9e8d860427eb006ce1d1f7c3bdc064bb05e56662b59bbb74a653eca281d9975f90559835c97633ae8b (by decide +kernel)))))) (s 107 (s 122 (k 6 7 10 0x1322132e39513ccb7db21032fa48a4b1aca9ee72a66964cbe678a67993e5e6e8181646b92e6b657027e4f2548cb93f99c264904b08cc1e491ea4224bdc99751e8e93e71afb9caf39137972b92c6b2ca648ac98ed23ccbe6f5dd1bccf32733496cb997944b1434a4e4b9aceb (by decide +kernel)) (k 6 8 13 0xadb14f9264520c46937adae78bc9845ba0dd6d850ba8ea1fd3a5b85ad39c249bb0c13224f2da858254f22652aec5f332525f1b139332f94c9cf3da6527a1d6b264337a1ee311a2d454a4f257264be7560b3c1b0d9382cde859ed9a727966b4cfb2d6cf722cf6b84954d29e8a8fd33799316d35685537a1f632bb2c3982546f9ea3609f2bb05987304a2d0e6a362a4b41c664a2f3aed21ddcfdce521e036b91a8daeed9ceb04dde45b48580b4c5fca1dcc9d9c9635cb34cc921d56a6443119791817dc8893f96a375a8791e7c305e18ab669346fb291cd6ca8a0cc8599163b5683ba2d827331a35a1ddc8013325a0e0b2cc3706599af823e32024b8825a017864d8b05bb4a32e75b496af0c9c57d376f0ef5b4b264fc7c947dbf8cd2e564cae4b419d7a3 (by decide +kernel))) (s 109 (s 75 (k 6 7 15 0x725cf71cde578fbad966998237566ee76ae9509d92a87c6c11ab323ad5a46667a561c8e2751b84c8676122a9d2b1edce0bbca2af386cfa734e9233873952ed598e724ddaffdbd7d9c4b86c3c4f1cd5ab66614e36e2549a3d58643335c8e96ef89a05e2f467a5d244096a3 (by decide +kernel)) (s 63 (k 6 8 15 0x312a773c9441b3454ee79526b03e55ab9ca9e94dbaab97f5c57c2d20703f12a7da1e02d587331a778ed73e0b038223d1a315e299ebbdb386994c89eb6665ad3f5fae279afd73196d23f91f7298af6cff04c13a2cff8149e2f0cd9b298556ae6fa583c39ca40fea0f3c6c1e638ac9692870dbc8667b3aba1a071e257290389750b9bad83cc7a372f8b41a07dab5683506de5c63911f432dab1ad1127df219598dc89adcc262411c5e8d324b78b73b2ed715bac50b9f9aee633632a306f9da8c71a139cf57e3c29fed53e94c6853e2f07c3b192ad3890688406311aa0060be7a0127d7091a11accc49635498e3eb2636b0139dcfd754a36ac1b04b4926cc183cc7c5e8d6b (by decide +kernel)) (k 6 8 13 0xdcb57d592954eb3409aa3bcd7d71b495ab11b9608873feb823ff73e6bf4996b4f172bc67b2e70e357d93ad1a2a74508d5f66bb9d68e6b72f8b15bc46601f51d6e0ad1ac38d7924b92742e834ebd1f65069d7eb50b8afe992ddbe4ea419e3c298250b32ec7d92ac0b435e3ea3a23eb508592db3f6446957c5e8d6bf5c4816a96ad4e634869b228c39a03d669b726ed5c2c1419fc33cb9e6453c9457f5c2d9c86e29b3349d6a780e46d2e88a72d464beaa58004897b1896b4cd78e1b46a29cae0e39b3a5d213dd5ceccd33c761a2e2f0cd9853512b67d04b5c6d7c0dc3d2b8e73f4c3356678a6cf8684cf3f79e7ef66233ecb73c4b3743dc64b46b8afc6b9e250b6366f0ac3049e7e806fd7b1e8cd99d7c5a93 (by decide +kernel)))) (s 121 (s 75 (k 6 5 10 0x2732a57b1e644e70933e2fd775aa6c9a331446b4 (by decide +kernel)) (s 69 (k 6 7 14 0x247a257c9744ca1992e7482559e6329cf69d971946e9c1065ace191e292e75a8dfb29cccb59a9345f90df1919b2c324bb5ad524baef4e6d7c4ed0aba1a9c85f99d01e3375a3149b1166cfe44c1acff31986e800764cd9a24df0a4676b8127304b32048719375c00ef2b7a51cf19909ce721902d8e14df992d03c384b449d0d03c8680f3c39b0cd6c5247b5d8d0b (by decide +kernel)) (k 6 8 13 0x1cb03ea469b78109fae8b054ce1d4684250e308075ad321bf46792efef5904997aceb38953fd197c463354611f1cc53acd9a4d21a43428c4ff9e3086e30cbc48d08d7af140192d8a6d71960fcc79c6592cccd901690b00d9833aec6859af13ca4e9de86d2e8e4ffaf93228b8da6584654a7f7da457e0304ce4a0fd3d66a4de6da48992a323b98cd9dad360305ecb8ca8460031ad789bca370a60bb7873054ae1cc6e3bb01acc3640bc9b19845c57675dff758ab67ad655c640a176f919976342cf2f43246225e96932c0625890382ede1cec6b4d8b (by decide +kernel)))) (s 103 (s 114 (k 6 7 12 0x372b34ce95c250ff582fc2af630db018e0fd58418d3168b571a810fd602545963cac555506341953f10adfac96933a9cf118edebc9963167e32ce5f678203656c88b66703c6e9fa23fcfc962e3bc671bb1657d3ac927798a91e62f2a099b315b140873b19d64b5790cb3e2bf24cd55cfda9acd3e0c696d7e7958d723 (by decide +kernel)) (k 6 8 13 0x958886b9e4595c2cced3e076b163b6bbec21980d94869addad860f9d46e560a933ac86937ecfcbca9d8df24a018f5be0614c1fa36f0b63ddb29fbf0bc3341b4ac3eb1a649b7d5c318cd63ede03124cc6a2ac63cc123c0db1c1af1b52b51d25953bdd131862b5566b6afeb95e4c5677f8d038771a8a1e763f1a6df1b1c821b3e4b5f0257ea2bb1e27ef01e00699f2495926b395867fcf72d5c928cc018c178aeb6f75acc608c26715b9b3f91006d0d7631e6aa034ef6212ddbccbb1c8d8ba521b671e61dce6c89af73d435cab545795a53 (by decide +kernel))) (k 6 6 14 0x22b5fc78065da00a78edf3db2d4092351fe6cec5a29d61ce574f3361245ad68aa7ca84b168a77fa8cf72cfe4bd7b249193138cd9792e5c3afcb4fe345cac8b91c73 (by decide +kernel))))))) (s 101 (s 75 (s 137 (s 109 (k 6 7 11 0x1d414511a0d80ad63a2c424dab0416f30c924a5d278bb1705ee417c6037e8cf9c95622fe424dcb33f1f0f73cc95a679139495ff5ca48b80d8be6839ffaea6d955199f8dab42c104b1f298aeb04a3335b1465a6446a3 (by decide +kernel)) (k 6 8 15 0x15b45867925af0af4392f4c9506bc79ae6f364d53d7f1732e66b115224cb45a656fb19bd7c9767bada02e9fb82d9223c4b05aa574024b66c27c59fc49a17d5ba953b775226ae495eecf40a6c468dd12fd469d3cf94466c59ade2f77baf5ec48cc428dcbdcfa515181329a27bf3ce45ca4935fbc764656b5a819d1e392d8b2a709d30e0882bdd9916e4428f2b067e9c165c4ab6e9f95d4e65967cf3c95e4a8c32d0bc4fd625400ca84a4812a732f0767b7563f9c17ce449666a20af221adc649614c1a14953c4f633489c960ea9aa79b99066b0f246c844d129de4be2447430a64589103ff47a8cb51e57c3 (by decide +kernel))) (s 121 (s 78 (k 6 7 10 0x5556ad317a42a2ac5e9146c33e781542465aadd9a51b4b64e812d9bdd6999c946d3305d3259f61dd665b368ab2892cddd6937cfc1b5ccbeac0759ea5a1cd3a6337af8a7ad2c15c803808ce5742ad63896234af95d1c0c97a6457d5623 (by decide +kernel)) (k 6 8 13 0x332c7a4c91d7638960b2782519e6503de23aac56ab2f44b90cb01b7bd827b5dc8795499740558bfe64bbbce0aa0254e4eb245d1237bcaecb69b893a78910005549b3027603548eac701de5a85c8a09199b93c5439e45446559d32bf1a6d8167fcce5ee4226a9cbf066cd0bc4e260600dbccd7025c244af760c024b5333cfde761be04b04586ced9fa71222068d3712f7203cac8b01addd001e540e036cb0803a9305b99b359a07464979c81c33a7a336e6ccd929ddaa1309bddae72b419ed43a3384b71008e070900a9a0c9f3c068d5f01101c9655a664f0179bddae446568349be7a6489b9361853 (by decide +kernel))) (s 145 (k 6 7 12 0x4a04ec8581948581d5d007286ccabc4993d26481b5325aa06533a62aebe42591e2aa3d1e641bcaa025c1cb384a9470a6b5830c76f8919fa8c55db852868976e14b268badf154f0a59347a802304148188d619570b541cd85792c16144ce0f29c96f58288f2920503da84989e002ba102403ad61778861a6581e7932828ac4b51b93 (by decide +kernel)) (s 65 (k 6 6 9 0x294abbed1e62361766f5bed1ee65c2d2b3119080c29acd52326e7eb2501c170ad415c182ee76e4f92d58955a9cc1ff9925ac434e4c976ab7c63cd0b (by decide +kernel)) (k 6 8 14 0x22ad49f0d9ef7d0d0a9fb5b59bc0b2e4b8a4441c96f5e030cb572a32aad062ba3066097afa01a15d400e128b1c0ba512615c16ef1007bed7ad4625b93451ef278ed7be86848d51e8d69568aae8b778a99ad72de89762946e200022347acfd22701246cc19e5302e7361c3ccd6275f9eb851282cba58620022d74311b05bded4098f2d9c26ca0f84e0cebe2957d1c207117457bb705aaf83626fb6e8564ba4883a64b6de0eccd1aa598830260cde68640b8ced9380e9a28bb71ddd59563365403132bf13074ae74c79a170b0b55254ba9ff58082e15aa94060ba255ab66614e547bb52160347335e6c43d10ae0aa303ca6dad37a0c37ada84b85a8070f2e930dd7ab03dd5aba50a67914c5233ea0672f5073751e30ff3d465a8d99813727e3 (by decide +kernel)))))) (s 69 (s 103 (k 6 7 13 0xf5f382d6387259c3ebf591bf74db2c05bb4b21179daa50cf860b640920603258566813c4a8fc67903eab3ca31680f1e357d673528142ba51898b2478910a781ad309af9c6f6457e26cf127c349a9356bcec305b4045968b5796e934399b3e380d1682d0668dd12d467c3fad13ea24e070fd02d9e6a6a1d1078c0f62e2a2cd26967d26ed624e1c8c8b (by decide +kernel)) (s 115 (s 78 (k 6 6 9 0x5abdab2b5732c16dd66374f16f0585fa98df104f580e8b45aab05e1eabc0063902f0cba0085b9ad31c17758962ba79ae042423 (by decide +kernel)) (k 6 8 15 0x9b6680f4783c7851670a6312f920115001e8ba5a0bcc03e40b33025acd7ee246762e0be57ee8901a245bbf28bc5ea526233896ecd9436a73e5c1e3e572f581aaf086603654e1d391a74d3cf20316e2a00dbf0c540bcafb00fc3f1d16b9a60edc1dcdc0c4630dbc5f00ad9e6360bcba662cdd7168b62e18978594d652a78abc1a1d34394b0a6c14935ab2c33f48a23980321b030261b447de9b4400c9249ea7e396796a3f13b809268a25eab3b3c8472324dd53793ba449a3747402c4b166f947ef1261b4d86e0369b45f1240f86b36ea92491269dd9709dd0cef76996e7a640f1db270105c2d8f6df09316724d16ad42b56642bade9519bd31198c8b (by decide +kernel))) (s 121 (k 6 8 15 0x144fa560036505be520078b1445a6e0b834e625853c4a64498e44b1407e345b4dd8a4785d1c940e6370b31b144af87d7731b87a5762e46082c76a0a619ba13d1203a5d3a53c785d0e8b05053261c24a771231a3503c2c930cd3a6ddac4925cc6baa7381ae7eb8592f79f2f4f8048258b315151ac5446d5ae607d2d6796e77309ede182445b74cbe584d86d42136a57d054244e6eb14c3d164bf94664bf90f6c17121c1257ee09b4c59a2d5bd335c2d115cd4466580c8b (by decide +kernel)) (s 127 (k 6 7 13 0x45af5d1699644367137bb64372977233b12b9d2df1c983db294c28c4c369b29b8b3a2eb22c4a02d73c78ea2df47e5aaa9ec50370b4aeeccd6e125782d140fe05448d482413040c4cc22a3758b4f2e5f13de627a280c59853a1d29266b468a8bc5e99a299719e6190d8200f11ba37a6c4e1687703e97cfd198e920c97a2c290784e805ca57951d1220c10a70a6cf2f462cc8b (by decide +kernel)) (k 6 8 13 0x25587cd039500883151bc86851a6e0d86a7e2c0760dff350603b2e946b140e8386cf0469059ffcd2ba5fbc0013156a31ad6d93103e916b3e97b6618eced74ea598018f3a39e5b335c8dbac3e8b13e186e039553c4fa501872183e1764e32b5ec9c94da0375a4985ea70cc476493670a63a1ad62cc958b12a7a670b23e89f75aae9fe30987dd0a5198851ad324ddea7c1ff7baf90f76aa50a76be7d0d449c1043cd4b01925af756bc144e05853a5f39e40b52c4ba1b93 (by decide +kernel)))))) (s 63 (s 77 (k 6 7 12 0x1b267d90c515cdf3d25ca137392b59bcc02675bd72b4ef2a5ae171a93ec98ce13792ae2b54d2877d9ed89f9ca6f9f0455dc8b6c960b70b318333cd37b23de5b6d2bcc480cc96e73de95da53865f09ef0270c1ed40dcc6e4e1384f7c27bb992970655309b55f0f4a70b70a9bbdf5c2206357c3 (by decide +kernel)) (s 83 (k 6 7 12 0x1f32ad5f4da4c9013a4dd497f3450259754c1bd2bd387097a30b545ab318371caaa376ad55af7a7c3fae1373d5ab3f06b50d15346cf406484cba53af3c9604e9307bad47c435663066ea4bf92a57a7c38196d06e94c3ce94bddf4639d1f7f28373a20edaf5ecfebddaaa9a3f1b1345e5f125fc81b92746bcc95cf06f05a29dfc2325f5b566375a95f8723 (by decide +kernel)) (s 71 (k 6 7 12 0x5cc25eb9cdee722a5dff5829b2c735b77bb331cb57d6f4db22b05cac1d29fe5abf1833a54a12c17f4135283906524e9daa0d89f8ed5a92895c8d7295da9959529b53d3156bdeb05b47aa7c3 (by decide +kernel)) (k 6 8 14 0xa554dcedcba2a783f0fd335e705b23f59a9679e07ead587fad576a3ae952fa6e6a51f6af1c8df01c8cb53d77198f4bf57aee1288ba2a5e9cc46c3114eb6cb37227e391ed7eb4de4e74c16bb0169275bf14b5a5da85d27c8ce0df4416ab195ee6582d4e76af4c98d582d722d2902931abe1fd743f4da546c275f8cc03751b09d70b137aeab09be709ba189c8d09a134ab7e331f09182d2a529d4ad57f4ff185833acc0d7ae63f08588d3a5eed4c5e9786f5c0d57802cb20f6980f5dac88c8d1962d7e1a52dc909556b6660cfc70af982c55a301cd16eb066535686f7cb0e03d7a5a8ed6d5abd382d2c16e4df3346bdcba16f97ad13a14fc55e14dda6e4a5d1fa74313f1a2ed76a7f35bd95a951ab478c09fa416ad78ad592701b782cc629e1833fae4b (by decide +kernel))))) (s 57 (s 71 (k 6 8 14 0x99b19b2e75e292d4381353d46d9e9b5898ded4800e55a24177ba960dd675d0def5c86da1fce158986d7ae65fdc5f72b772a701fcd89b99a620beeb9a4dc3d2bd2957049354ff9e8c73879d33ad158845c8ed2a7997e63ed53d2c80a60362b9d6037dafb6b923c2c16563ef74a35053a5100b833a52d12ef55d49a8286344ad3039094f0ba192db9b15ecf3d705b660374957ccb871f6c874c0f0b4a66b742be4df68d6d5917c3076bdd115ed117444a347092fc537588e05594d2afc096813c2c540e534f203fbc17a304122d06cb295e653606ccc2d1824da87127676aa30c9165b496b5ec4f85aa080d3599813c2f0f63db79af5e958bdb374c13515323c7304a37daedd00175e01e08b6886ac936c4a785d16f7219326a308e9833 (by decide +kernel)) (s 83 (s 72 (k 6 7 11 0x51b2dd3681702956bf4804af4a41892a7817a391a2a28724fc275b7cad88564d736c9221a9442d39da519a2dd68a620f5542d288ad5bd306789b3fc65816605c1bd343d28b567db4b04a5b3457a60391a87b57c3 (by decide +kernel)) (k 6 8 13 0xf509b0026c8c69b286786b4d941863f5a39d4325c1bb33b5aa4978a4a2294692e943ae46098078608324dc819896e3748119bc0151da095eee5a1724b5c22a14ff294e4608d3119605e599e172acdc190cc626836565ca634c96af7c7fa71eb95366b96630678aaa59fb48960ecf7b5db3bde16381f0f8a94b3dd16c46fb14bb3139bd315b67c37da5de18dc83b31a89669b907661e6544b7e524eb5e60cdf6b94ad02ed2b469b85f7391e8d4ba5b4b5626d855c0df2ccf8e535f963d5ee534c75b4cf0fdba6c9897694e3e70992497f24c2c6699369be4bdf99b3306653519258453466b175e23379ac73a3276962fc30b4a64357b99c72c17b9718983329ad54dfb9a3919d3 (by decide +kernel))) (s 77 (k 6 8 13 0xab5140e7582d414ed69b8177bc0806b56e5e46992977db6795046c1313a6723054ec3626db3a9e17c35a6d90a6862f6f955c988dfeef5a2ef18bdaff77ae94abff77264b7abb97c3f874ce542be135e237874aec827ac098a656b53878355b0ae5d06ab46823148d1032f57d1d2f9ee4d4b14a0d0c340f72775fae1675d0dd2e43bd55ea98aa3fbc1c2e43beeba5a394e63982c5a2de977b68be23c2e53f4dc3bd66801064c1aabb745ca1d775ded7aee495fe6c4c3d8f4ebc2ec9e674abb9d0e6969882d46e5833 (by decide +kernel)) (s 85 (k 6 8 14 0x13f513447693ae2207296266466811cb88eb9a97c502310d9ad0160356a59bed7dbacd42aeb7fae970f4c3a689a63edd6623066878a4094df668a579ed39c957ead4e4e54abacc927a309a35e66e1dc9c664be8ee956a5217f5d2a5fd415d56a16a4a378531ef30236d9032ac47431ae9d752a967f698a76be5280f7f48ab25ae4ed3a311ad359ba930f066ca1981a1674ed30ac4cc3d7ea453bde8ea8dfab0660a0c95b04bc3ad140ec4deb5188d19a77da589bd6a35f2a3066bb60507d56c8d0b6506f8588dcb (by decide +kernel)) (k 6 8 12 0x2903928dea59acaba503d37fe6ab50b0c8853bf1101d3789ae4c5d0b91e670fc48d3af7ae5126811a8f86298059f157a2ac96997d1a2c8ee16d83cb046bd6499024e188db4b9e4594bd180c46ab55680d15f8a5fd6cacacac36a0a72b619c7c2c96f9f6dc96ff1c9f2b375da34037ae41d7b59e5960ecb25f468a07953a6676991ed6a5fa7c9a7b2c052c57429fd40311c2c014d24b4dd685f599743 (by decide +kernel)))))) (s 77 (k 6 8 14 0x16db4d0f94e8a3686021920014ed2bddab47698569a56c4c92640184f348f15d03649079ac29da656c25ca2cfb6a924e6bb2ed0641e58cc8bd18b3842bf969c8f31b28112488d5f2e938124935e8857eda0b75c22352c0ba1b9355b081f43e5a3e5355b4b6a875a57a96bc0fa9e67a9bbd419394e162357b88dc29ae862cdeb1cbb072fdf0bc5c676ba7721dee9c5cae74c9207b9352d1772f4dcf51ea69b92d320ecc7a7858b3250ddc473ebbdef5c98331833248c76995cf46f9f43b9bfde8bc3f46d10535c8ae5c83152f5ff3c18a49354ceba5b73569c2857c252a181399a494af7bbdae4bb91007893f9bd324ef709f812d9917c3 (by decide +kernel)) (s 71 (k 6 7 10 0x7880dd5389fadf6bd3f2c7a6cc97e03e18e64f542364e0385e87274f5a5e1f64d2ba57e286cb3391cbcdfeb31af7c247d8f48f25d9b387694ae1411a75a39180de983237803311beb5cc88116e75c8e4b (by decide +kernel)) (k 6 8 14 0x6fa2df9274b48b391e674f39b214f100385f3ee90beb31b64c883c9b2d7b64063c11a0e17c3045bc29d63ce037bea62bf4737800cd9b6748eba57476829d2d4e6903e58214ceb47235c834dde9ac36393421befa4d99d60354e4a37bd670fd44efde111734cb9d7a753c07ea55fea46ef415f208d47235a6958aa5ecb013be91d364b979381e0a54364d2590311ee556c836257f5fa74f4581c0c15e0313aae0bafae86ab41b2673ae21cb06725aa81fb9f248d52e5681f6411b8d1f299fc365e027a498e1a753c427381a2d5bcc689dc69e468b2f9732deba38799e6a55db3e180e12b7d2e9debba88d3d9391d2bd7338e64655c3fac8b (by decide +kernel)))))))) (s 109 (s 75 (s 121 (s 108 (k 6 6 10 0x425bbb3725e3e49861966eddc7992d2bd12c7e2d6b7ca4d9a1718e03bca8f2667212bacde74e979502e974335a19fa00f055c966305a45c06b778616e663908f5eddcb8ccd12c392c4b (by decide +kernel)) (k 6 8 14 0x32076532ff379da667bdfc709d6fe7ad6f47b59788cbccf119f2bd5f8c79a4ddeeb43cfcb89e66a6a65b580cab754ee6422f9cd8672bd5de7a983a9ac332275596834d980c06b25b8b4c1406b73f2e79c2d91a570949b5db8bff25cc768930525b47127f99eecc12373f2ea3a25c0f89a4ed78d99c933192df04b647792e02a9f744bbf1430cc97f9a3de4cbea12625a664804da85a05cc6b772e79635a8ef367953af67a4b28d749651af89e966592d1bcc9e30c864073b5493b5c7d56339a614bf578d57a995977981332d6982d2ef1466f641960190ced30c0597e079de4d76a6b75dbdc693f0632ac96f9ecf45712025b8cdc16c12c9872079ced508c6e2cd1ffd95aee93e331a4d939ed61989c9b355ca752678db99134ad0b (by decide +kernel))) (s 65 (k 6 8 15 0x1795a26070e6f1e35b6d1eef44be7ca649c9cbb891b9a3350dae3cb6ad3219713cc96c938af0b14b6d8ae55b9a3356af936254f825ca9805a5a9cc4b39a244eff5d0d4b4522dd5429698246e7191c9903954d66916dcfd4734c50f89b16994501cf0c8cadb78b1ad4705ced35eae2ec4f705a34a471d585f0d1be87536d6a71dd68c426ca9dd4bb2996b354bb8321ac9695e67f16aaf4990501816d54375400358ef5ae589ab5ac2980d7380d9a6d7fed33cd0799cde4c176ac99ee7cf9ee3dc06ff7826ac6b6536677161f2f2c079badb3e92e1b99cc8980d6ee6b67b56035bbcf71e6638ad0b (by decide +kernel)) (s 137 (k 6 8 16 0x45a1c5cd4c997ad683da27837a5719cd3274352ef3041eeb44b5a848e3a4c9e099449b734749da70db683491b9c57858adf3cb88e8f06cd6879cb56b912e97ce0928db7276d9c99ed649bbef3a5e44f3108cc4d9e8ed5b8d09829772a29bf96189046f775a04c4b03de8d668d5ba89ef40b4498906ea196ee2392f46296a3c8892c99c2d5ac29a64292344397798adb689ed6eb46ead679c562356beac36c9fc423533e78370a69775d8266db5cfe3ccb5180dd3eca52e32566ee5c8bccf79a12c504905c9986d713de2b1e64b4cfb2a02376a53dc91bb5b964ce7267b9e54e36ad0b (by decide +kernel)) (s 145 (k 6 7 11 0xec92b379e456d4eb0a5ce49d629a969897f964dde4cc4f53a101e7ce16dfa27b571454c368064cf3a5f2f0f25b3cdef97ae7a9c15779124d650cee949b84deafc684e9429ad70b446e4ec16e8d9e0eedb6956237084ba1fcd9a31db6d46c28b5b2d92128139adeb (by decide +kernel)) (s 153 (k 6 8 14 0x1a5de2f34e508da3f8c96d1e08f4d960828658164931b048aed5072a4b93b52f3449c9ca5e08f4f28ca47a35af134ca10ae34dceaf4eeb5af2db15e892c3314ea5495226d5867c7572205702e86258ad2ef3ddd7cea3462b5c0172bd7bd256ffea4fd335fa545de8cf4f5ef4e09c567cc468ff596d8127a7e06b251bc4f8c8e7af5035f8f2768b14db71ff77bcf7f86b32cd257acdcbdb907f5096692bcd247b75c3c4b7a74365a3913cca122b438559963ec8b62b4c946db44f9179023e6b90e597d5d4d6bd281c1ce3edb6ef7424a0e5b9f560a8de9c131e60b675afc40a15c4f2a11b6792e11b63127a60ad4cc0aff963a13f1d0c76e53d29509a89adeb (by decide +kernel)) (k 6 8 16 0x46515a828844cce6b9e0cc1be480ab8534c85308c9e9c33e4a7c20e6cb4abe8d421e635a9365b4b51f0e2d73e153f48de3cccba51225a15c96a137ae86cb70856b5e84d96a1735ae6b987a136f06064333dd9884c32cde7985b6d82dcbb5ab901925998535ac3224d52a643ccc6cf16b6501b3de2b5cf9ed5caf9eb7f5f191af3ccb1e785e8d1bdca562b7cef71bda899be5cf067574a4b5eba1a136db2465e57abd00a3dde839930c8368d0316b4cbd50e0b6514b0d72ccc1683375ac2982b55e62b3e02c5e3cd0bce7e7 (by decide +kernel))))))) (s 77 (s 121 (k 6 8 12 0x10b597c86b25b25cc9e1f4a84d06aae8d227430a64a3de54494a84d9214c46d1c97644de809aa6f2d7aa7270b315daa44804fb2a4a1af61a2cda9e0dd6bb80dea71353bb813a1301b6c1bd47735abe0db203429f1645d22728dfd5f0b0cf57220530c82d5753da9e0e87e359bddd4936d3705adcc06f9c6bc2c140f0a60f25ab85122978311ad78b3b28b42988dcbd956692201334b5e2cc1f1795d0d7bc16891094951ad331bc59a56b83c5e0d8b (by decide +kernel)) (s 91 (k 6 8 11 0xdc0d7d64799cd11b81ab1270c1e0346f55c1b57596bc29c968b714c6aabc138130aeaa740dca6b00a64b45b98c1a9605e2b5f6b9dcf307813e2e3cce6e2917b0d58e61844a6624eb22c3caac172e27305eac29828e406d350e51b24b083f9275dd6a581795867ab94d2e19f0033e57ad66803da44bac40285775618310a5817d9c28ae55b2141ac045b84cd71a226d5cab55777abe9dabcb7daa7b4d82d3c55d6059d7e3 (by decide +kernel)) (s 126 (k 6 7 11 0xca84a4e17493eea5ca8a57851a0f3252326a3e593b6449a8cae26e1eb5e66c9083229e7ce26e1e03626f13bbcebe2c06e1fc47c32fc6aa7c34990b6f1e75816d932093a49f1461b60febd4925b2df39832d8b (by decide +kernel)) (k 6 8 16 0xc688d42190a981283f495e6ab5dfd3f94c9f97cb626a5604165874cb92687e5a600927e592da681d96a9af3cb8516649a4ad365e60852c46831c80664a32e6493ee5340f85a7cf2c36c970b0d02d55687cf2c36c975dbd2d0681fe364b43c93dcf901e7ddcf51c176be43de128384e1ea1ab6e6c3528fbe2b6546f30192a0167055930d589341a67020f0958e05af7256381e2cd290bcdc46c118705a0d42e5c419e66b88d01b95c1309be24b6ac9992bde294514b530629732f1ff3b539b95b104d83d28cb4cbf1e73ec97725325e6391e6caa16b9f34604c9324f487166cb54c3489ad1960ff04de4b6ac6b (by decide +kernel))))) (s 79 (s 65 (k 6 8 15 0x1feb6d8294c8dcb21a099e60347324f8f7348bb5743f56da5494fabc2c7fb40d69bb96b30da34e1ab42779e3c17aa2cdd6bd66ca4ddc506ae15c43a35c95fc30185331a442aef43fbebcd4207a19d609fa39e1b7e917e539cb81e1ac56b5ced4ee14b3f0d0b951cb728f85d39f53e78bb6d8a1eef54cdc7879ae9ed7a13456e21295e87884719cd6dbbcc6b82c1f5ae11ec8ba2b05e11703d0ed578c19954b585339a27f6bd7294e1d380ceb25e887c4ffa7f5eb7a17959ac5fa09295c070cdb9cd39a7494daa8763d8c81deb1cb561e4a735b9c16846372db6f9dcf0ca7375718e517af01a8f2c32e10bbc8934f2501d5053257e1ae973dea8974e4af580e0b5ad8b (by decide +kernel)) (s 57 (s 59 (k 6 8 12 0x36d149730e1cd903598dc13dceb46cb4a4cc383fdd1fa56bda8ed42cc6db6494e8444e2bb5da2dd38e73b8b22b8c816816f83059e41f9ddeb8cdae8e294e8b4ac7c578598fe9929559fda6e9e04fa3d6c37063bd02e44f15af356bf0b4231cd74ba107d52a5294b894c1bd333c583e79b64c743c59cd46e6a73fce7bf25c76d11f533342f29f6f640a9401b3dff98f33535a44b231b5685a2c54f30b54b3052c30a68b8b3cd145b986e619f3c398659bcf30b8cc50ad9e7a5a8d6b (by decide +kernel)) (s 53 (k 6 8 13 0x1699ab4fd33669e970941b7e1e2b37149b3149b71fd8d64b568f47378e6cc29e2bd0ad4ef69daeb9b0d7a1e1b3148e479796bd0b066cf874ce547b871578bb31545983d18a46fda8ac56ed0d35e3fd020dea3bc9b7c3e2a7342c107063c0a7c3b192d9e12d9e75739f3e8b28251074f4f56ccdb6a28b7ce3331fd8d7d9bce17d1f2598b43a08eac86a159c99a7315a85f6b148075f236eccc29ad679b4936d9b8de9c0a7afae0c96f1d6beca773188d7ad19da53b8659b85311d0cd6a10419ed4398a67263a192db02de735de72a3c9da92d73ce620c6b5833 (by decide +kernel)) (s 47 (k 6 7 12 0x35f5a6645ed7bc0d9fed756668b731a73f276b0ce0d6b01bea6cf33b79cd124538d6bc2cc6f1df24d86b7525a6df8ed4631e1cd6a662d6e342ce6d33d7d5499130479c7367391007bc86729860a23666b58537ce13e509833 (by decide +kernel)) (k 6 8 13 0xb99a89a6ba7f13a59ad9884cd214c322351be96a37c947f4f7388d5bfab62e56c36d1ae2f07ca5ab42729e0c5d2b3096f6dd2c7f0d6a3a5f5018538c98b3faab0e5b5faef66cc18284336ef5730644c58ce1ec663b5dda50829692272a1cc1997db5405006a17c31e66b0cdabc88b3f30e9b6d4599f5685e66946d3c323fb17b6936f4b1ad46191af58a3ae9ce94b8e342fd6afbcb33fcfaf56c30a6b5e536da6be579051af79e0359ef05f1304f5e6ba5a22c66651bc51a22e09b1b57f9ea0ca339cf50662b71d282cf78a70e28e9e174b4b35c3f5b029ea8a1fd8d6a3a59a41c70cf1e2939b6d3afa4737ab1adb6e91d1b686599e5371a17b966e29d2ce9e95aeac29ad3 (by decide +kernel))))) (s 69 (k 6 8 13 0xb934ddea00f90b4e946f9ac1bd1a40f5aeb97af89a2d0c56bd6990d2affd22d8d9ba2ed00d14d9d52d62356f54cd6f58b31cb1c06d966cc39ad9cd8f58642b866cf42c86b1e79830cd97d8b01b35afd6bde6b41aac18f323dfadc4a1047521f95d6b6c851b38347a96f222163cf5998d45afc25366f5c2bf2ce4a6cf06436ce39b279ea0d9ad655f0e53c272d5e1e769ae97c4e16fedd6785fa83147f91e7e729b173b518ea6df0b31b295a066a35ca7787ebd05a0670595663 (by decide +kernel)) (k 6 8 14 0x9214060d6036fc409a09e27adc52b46cc59be46a954e05f066df87c924e143f484c19a377cf33385a13966315ec6628098241204f8984d31928fe1bc52b4cc39ab46cc29f0ec6634c21277062dfebeab5ca70e0c31eb35511b671670f0e1356b2ad155ca6e5c961b714d3c4c59b6d50735a90b31be4c21e14057e4f306236ce55f0ccb14e0506dec2e789d28151c32a2c4570a2451a325b01ccc6f933f240283664af7e0e1a8dc38a16bb1f0fd4af9cb9725be78f8bb40c2bc786332d8b (by decide +kernel))))) (s 85 (s 63 (k 6 7 12 0x119ea5219d6b86b704419ed6a8947fea599c3983705a6713d0e5418b925eac1bf9cc6b588dc02734f5ef5f0cab4586e51828a5e911ce5471344f195199de9aa92eea0e465549750c46f9ebd47e372cf6fd41eab17aaad685faad617056bab7ad2b (by decide +kernel)) (s 69 (k 6 7 13 0xab0782d05057acc60b699e0d4f0a76406e9c0e14d2b05a82bbde4ab5fa85359d8d13229d170e34a59f37ce77020add6f8731833c56a951e72b15ad2171347bae5b2a16b25b17a179cf968e734e6c5685822f8f94ab4db62b42f39a578beb69bd7303d62ce968fa0964451f3cafcb041e604c52a725c219c04c52a75c853c217d8ed7bf4e0a9f43c198dcb (by decide +kernel)) (s 57 (k 6 8 13 0x72997e51035a36453f4e058301ad7cac574ab5a16291a46469468b770486538c350f966e4d84635a1325363053cab8e2953f4e7cf060b571d86a548c29d8eb3f7a2b5277420cb37f4c534bc2988e953834b788d55618311accdebcae4b4c8141a24c95a255a9743b553f4feb54fcc95fa3b1b2d0c882ad4fa1dadbe44e0ece4b707f67ae18d6b0668a1c64e80e75333a5a3bd4d6a7b6d6bc28d91641352968e86b5743f0a2be5d38ad523739599f56b59d35c8a40b41f314b551d16e8c29d2d2d0c96e8f1669488accd1459ad684d141985ca5b84de835e8588c520f56a7b536deefe946ed593314b50730ca9e73496b518d0b8ac26bd0cd6e613379e756b5a8dcb (by decide +kernel)) (k 6 6 9 0xf56a0614d5adda54d588c2695ea34499c7814ec8d932e347dc46d0c468d21695d6429858a45df20f33085952ae09ef593e60c51c2a9e803206b5e048588dcb (by decide +kernel))))) (s 91 (s 57 (k 6 8 12 0x14a87d670f0a1e40fd242fd6b37b4dde7cd4b956226fa9e1374b11aa49588fd2136ef52feb7e6096a42e145553d69290cc4699655daa7ab50d314b53337cf1c96bd69dc96ba499b5684f722b5ab0a763a5a50a68b799ee45dabc2d2b1cbdff48b50f147ccb6c264b0f5b333af6ba553fd68bf8742b1daf5316b5fd3390a6b7d25998753ed325d4fcadebca76914c373a52d15bc72a78f6d8bfcd8cabb5cbc28f963d0e0cd558ffce2d7ec29e2a571229605da6d2c5d86add648ab6505e4e6cd16f46e5fe78ed48b796ae0b24eaf703d55795ff2a35603609068c2980dd21271d0b34d249329649d23fcdf75bde75a5603 (by decide +kernel)) (s 69 (k 6 7 12 0x364eb9a679ca7cfd3147dc06e970e0f37a605fd6adef42cdf3cac7c1f0c7295c2e1c28637e74a3cf524d871f3691e694ce6c1e638ce1e148cc16f5aa95f0a7cc0681701bc3c582318f305821ef29926f5a967340b499434bde2cfb6a9e0798dcb39ad360fd1c64468162fb39b6ba4c382340b8674945c2ca6c3a30a68444c53496e6771e675a5603 (by decide +kernel)) (k 6 8 12 0x1cc956cb45bc23c53c0ff4d93a66332c46ce4f960e9fd1cd03f080689773da99352e5204672a18d22614c0695fe6d748736d40b46603fc8651b80ff3c4b18139da8cdbe7274d93d48dc07c3854f03f24f83bf34957c9e2e04ca7b5c29d3339970a673ef3971c2810fbaab5e94e1d8fd2d4677e7d74b79f6250799a5af1c852080b31de74bf0c06cb66f023a6f4d14e8494b35d370e016de736d5d54bd274a1cdd54f3e0f0c016034ad8b (by decide +kernel)))) (s 69 (k 6 7 10 0x295b6c57e745f3a2c8f0ff4f9e408d962fd0b56339be73047917ce616b3cd8ccb7e78973870369f2c4f18b14d2c598ccbdac52d48e8fd3e713cadd715cadde8a55d4235ad55af0ef4bf7e8ec6a3 (by decide +kernel)) (k 6 8 12 0x2354e0997cbc7e511fa9914f01a87a6435471e554f3a297250ee6321b874e6d38e1bd3fc81e05c1263fca1fc332d8b6dbc704b121139a25c61425a206b31ba75ae1cb059aad2160321a679258ed7b842614dae556fe55260e5389ad5e9c7fa54f9dadc839aa597b23fb1af158ed7e17daf86a3f182787ae1e23446fcdb2eae7f5326a580d15bb8501d3f0b5b3c5664f1355606b51faa2fcfb3eb4461cec8dfc3b56cb96e9521ae2bf54213faa33ead461b70f4582cd3c742c07e3f573c4d13bf3a513b2debeebe0a3a50ef49b5719269275dcef46fb7860362d2b (by decide +kernel)))))))) (s 85 (s 115 (s 137 (s 69 (k 6 7 11 0x6ed7cf9dcb7c81c97c6e7d73860b940619b085eea95464cf94772b1ef04c938a7dd39743ddad7f0f062b609342b56b449b997b97a7add36873401d6856cdf04a00dbfd6b11db96c583a71501430e4640f81a4b439ee7476385a3c335e6d35dbb726bf2499c0d0e60e8e0bc4d9c9bbac168dab24b7206bb1b884c92490e6dc862f35ac8b (by decide +kernel)) (s 63 (k 6 8 17 0x56e37e525ae64aa7b53f5526d953f244b8e6ebbce542ded4d19d592b5e84b5048dc99a8d13fd285bd08960bc2669e4a975465d08cf2f56197ad15a854fd54fda6032af92211d1f0d3d4808a54839f0a4a9ee374bf5f0a35afabd9ba0ab996a360a9609abc8b5c27eb8b44768cd476a2bf6af2159ca5e9c0d229b11933d66a35988e8c920387ca0340720af24bf7bf88a8b5f565b75b91751bdaf57842ae97ef7a64cd191aa5d0f971fe37d7a716334b315332c8bd9ac5f9439a2a099a240fa4a7d0df2a158a44b059e549878201e8dcbb532b5c261b7c7bb64f842674af7f170c4b (by decide +kernel)) (s 51 (k 6 7 13 0x1e9c49d719bd788d0982b59dc9207ad017422a67cc67aadc77ed95005d08a994d42017c4e57f085c64cb814d6aaffcd783e2f59e647ffe95663bba6a30052872956b6a740a9fa5a9d2a0560873fa5a3279ce56f6aef9467d5a2b569fea8cd09a2ad7a515ab05ab5ebec47c59565b6b8834ab41b8312d3221c688bad126e0e8c2986568eb8842d1d3e1719f3dab52282ede9a8dcb (by decide +kernel)) (k 6 8 14 0x1a7b3a582e5828375b956f7e18257b92d7d5a289b3a274b94e2d667758644f6d4cb3232672913e915f4391a89da689e2d86a11115332e72876e355cd82cb24aa4e580f4e4904d24584f46650f912d6a627c1a5c82f225ad4d476be951c5b0cb2dcfab25c2fcadc108a3ffd9ba0976a3eadcb5ad13e9d6633452034e1164af925da2b31d8a0076351a8423b57bc8f7cb571480ec70b6ab581dcb52c39be5869f31225a3df7bc7fe8ed32af93b422dd2eb93b23ca8b229f5ad4f72e87e3 (by decide +kernel))))) (s 121 (k 6 8 12 0x3ae71d745b375ebd84052df6bedfe6acde6b56db6c7ac5b51a44bb5313a2c11ab6ec7cad63ffbf8626893a09fcadf1f5312ee6cd1a92b4ef42373367b7bc8576bef30caa6c4ee6d572e60a6b4eb81bbccd3e7565540d61d53926f5fcd45927348587b36ca371a1205538df6381b0763d4bbca1c16068d7b5ec603de751d63f90ad6e60b54d4c1669e0d43b5056b73366d59ad565538db3f861b8dabf46eb1c6d9c0982c43bfc6c32ad92e36aba1a35fdd8625d53c1badd4b372e6dc21b34523ad83c0d7e58ea36c7426d950842eedc026c9e5563f26903aa8587836490dc3d99d530f2d6b (by decide +kernel)) (s 141 (k 6 8 14 0x29455eed4459d30e08ab50d7430e25e2ae48b5eeb96aca9b2448cb649b3756ee349ba178b8acce0356d35ef5cd901ef5491249199d576ac195066cd316aa8b6ccf48cdc19f344e1ecb19b43cb5afc79cdc6c9d1301c68ae5ecb0159bd3de67cdb6a1cb30365bbccd6ab173e32af0713558578672f566532ce9ce979bce1680e855f8d6b856a40e3489a690dc3dd7ea2e470b668facdb4d1ae0654c09a247686d22d968df211884d96a1794cb237fb2c5a212c546f2caf3e543a167ccb3237a7a9d4bde44d565a2fd11f45237aec5b2d1ee35a9cf29ad545bd3d49f711a25ea42bc8f29a9385b492dc1810281f8a833e61b5148b91d53549d0fbae44b5c9def5a6da3e822d79ae4b207c3e8dab19ae7a2d7773f0fb2d6bf1b13 (by decide +kernel)) (k 6 7 11 0x14d81056b8a5401c93d3cad7bf06572c9535c89635b4d6a1310fe4d1f05825df01522681f468a5cc566f54cb6c1743f1e733db47d03eec9955e72b05d1e54c09b2bd74caf7012a028b526a343bb2f29911ee41cef32397030e87a2a996548369100f4fc97bcb88a814ffa22e87cbc46e33039af3f1b13 (by decide +kernel))))) (s 103 (s 137 (k 6 7 14 0x39a59f392d567178edaae0a3cf06e35723cdb9a7339b89e67565752ecc25aa38ad1620cb315982d51c5e4b05d964be09559828f3c1b8ddc89d42b079b7372d96cf0a02b5066b73b28bea6f9f94479dd9ad721cb96703644b046d0ed6dad9a68a873fc68a862c14ca59ad703 (by decide +kernel)) (s 122 (k 6 7 12 0x75b3de2f0505cad36cf3a182d5638d3e635b2d62c50211fe3c1bec3db34cf9d5e673b81186916db479a235e069d31e31379b835267b4f9034ebb175260346b82d9660b4eb9f332c6bcce5ef361cad892bf1433ae06e5e4a4ae7f8cf992cd75bf04f73dab7e0eae2b0ca2749d9d67eb85db89fc69b50656ac59a7df01d3a18b3 (by decide +kernel)) (k 6 8 16 0xbc8f77488fa21a343af0957d7e3b4e1201a40deaf2b8ad369ed3ad13359cd4a0262cdcee7c675f323df2bbc8f71ae95936c6b3db345c5a29ba4f3b8d9ac59836a90b9c034c76cc562b61be13731e69cc56871ab8ada09b46b61b660915d643be1f2b0cdb992c5e7de4315672b85b3822b058b873f19d70c31484b232b71a04d958bb166628fbc8566f4c130c6541e2acd2678bd59d3f1cd6ca2cdcb71b64f35cb1a95b262eecf32ec2e31711ac5c8b91e2727489e0062ee7de58b8d71495f3fd453cd919733ae57c071db8b3ac8df272a60b408e782d73ddb8b35ae59c6669587dd69e6a1e6f161f78ca5f35979f75ab2dcb45a4414de6d67fc998bcb29bc36f9c3b9d6f343b9f7921d059e0c0b (by decide +kernel)))) (s 107 (s 145 (s 75 (k 6 6 9 0x14981eb4c9026b7503c3695206b58a499964cf838d70b0e1607ac398a7cf6a190a7c4ea6c1e142aed51818a7c8b91a8a9c7f72b3c72c0992977829209233a4f07a3 (by decide +kernel)) (k 6 8 12 0x8d21a35c896e593a32f8268fcf9ac44a6c9d7b382f468d574746870ae4aa95a418730605d6d40ddd7324c96cd12f11a252f13d1c29a6752f4ed4cf4759a5785b6ddcbd33af440c97fae1446cd3119168c9ed4ebb59e6b4a381de46f912dc9572834514193029be512a7a80e78302e06b706b97954313c1ca81772561c185189cd1334daedd00d29ea36996b501d72a834b0623a1bd689126442964ae7950c96b9c89f0a9ff5f2a1e12ac474381bcd92f87cabcdc1c830a61b4694fc25105b6d53eed5ca96b4e58136db0785e8c9f2c10d645f25b6951d36da29846f4a33255c95cb5af06bb598273229b0795926814b69aa20b3af47e3 (by decide +kernel))) (s 137 (k 6 7 11 0x1b2879e365b9dab9f85a1e8c9dab04014db69d76db9411b9f19affd073fc6a35cf9eea35cf0a20d599568b2b51d1a0c52ddc133ded74797d969cc5379aa21fcb4664c8ba4b8d0a755c7ff7982ea7c29ee8a8a64e46e5a2e5f65813e5a4aadecb8be7bca4f6a967b55954dc680f3bf2e9f962bcbecb41d4d73d4e7b5ebe5e665ea076d5302d8783 (by decide +kernel)) (s 133 (k 6 8 13 0xa8a86d9562695996bb51297ca68b1a8192a5ebdc36a5f2341a301bad1a25c2626048386d1a62e04d1c17a9459aefc6273346b4e95a2ea5f9cd11739c3cb46a0e834695c24364be8d1739a5e8ae7813bbd80c562886caa97a395de12cf325dca97034db25d2fdee641b4694bd1b13454a73c09af315a01c148d7152ba311bbc959e6d346a072ba36260482f2b34cad8d19a659a1768d665ccd69a3587385a68d70c0d36f90d68e862b2aa7e8c54cf8ac368139533e7b82795050e072ab90a2303721a52f46c4d79cad1ea68506989cacf399b8c920d508186d1ad1c17e3 (by decide +kernel)) (k 6 8 13 0x95a6f9788dcbf7bcad5aca4af39dae5e7b476c882713b7db28d52dcad5985fb7292bde6c4df69316839a35a6c330b7bb136c990cb7be731afc7796cb53b29ef19a0c391d9c2838d7192501ad4285046d3372cac970a7bcac0d59c13026fb5b3271593eb3027b9dcdb3627eb48681684aea9964b295d66098aa5e55d65068a245a8d180db297ad6437177b80e56428d82fbdc072abcc46a92d53722ce695c3080e14aa154d6ac87691f236268b0bd45a4aecfa5b9472c09e570caeb7d1b2b2b08ac68cb14d9795b661cd13432cd775cf027275c817b66bcc5265d46b677991677020d6db50e359df0754db28207cd43e0f3bad7e3a4ccdd0879e60c68b265d161bf31b9fcdf2c1a2f321835ef77a79df16c9645991b131da099efa2041315c2d123026ace6b (by decide +kernel))))) (s 121 (k 6 8 13 0x8b56b52d353bc811b0121ae9668275281acd6004f235af4a58a92539e5eb5bedfa2932859925ab22f97ce8b55c6b325250656f14f00c33642ddf45e669bdc06d5033ae56e519d36b57f3e5e47cf315b3ca53b95e6356e69fa6bc8f4242d48981a2586a5f8debc1a3a70382a9efb72859b51169b7401d4f05118ab0cac9695eacdeb452ab145a289c694fd108af5f8d36b1def566259edaa0de8256c933638da5ce79503c1f2885640d63c0d63b536bf399adb5aacea99672b31853 (by decide +kernel)) (s 137 (k 6 6 9 0x10b17055e68b141a4168479a5414d33f42133f421abc1c22ac30a08d11a1bbae71992f4a234583dcb22e1e5b3d86596af079588d2be1156a147dab460e84c28234abc1ab3 (by decide +kernel)) (k 6 8 13 0x2528a07aae43579b5411d76a3dc160590ac1f63156a82a7ed534aceb626590a08d91a4588ffa9f2e1f1691614b2c1ccf6428c7eaf89d8c59dab4db562734f4e7220af83bb70581058a80120a709ede258eaba25e0c59ab37db8a37b3753c69a3cbfc866fb446b0e499562aa7e25497688e0e55b4d7280a7c162a27426d34f6a771acc949b2d32a4e5f254a06458ab00a6db4a6e9c16c3e45bfe6db7ab69ac7b1de60783166194bee8548f59a8a95e93900f2b05a99bd2a5e57c0c46b35aaebeb9c81daa0992e91ad79a2e73648d409caf316625ca892f7803364bc3186c93c8d6cce9224bdd99a3955e430379ba0cbb33a4a061926d325489d0e5e96a59d7e3 (by decide +kernel))))))) (s 77 (s 107 (s 125 (k 6 5 8 0x79864b6f49739324674caadf2986d53148530979d2709ea0b1ad86c1e0a7507e5743 (by decide +kernel)) (k 6 8 13 0x2b69926f90436cff37e73ca5ca568b87cacabd7a399c3a1ea87e3d4ea6c73df085468c9ea4cbe148c55079e870f9e0f47d49920ef435e88a52e567ba5e099ef99c281826ef1ad1bed8392c57fcfc665af315020a7c7e429adb15a8c558bd9fe9367a7804cae4705d6738f4a73daf5c52ec02745d678b86d026c358b458291bbcf3977d02795c8c36cd761be4c532246d1681c7597e70b9d2f023168b35e933c40e3457e795cd6038498355b6101e1190b9d1ec906eedfcb6482e779a7f43cb04a73f19a2b273981391b25d88086cd20749a02b35c5747937065e771ddb25d94981a072db25dd83727ba29937ae6b4545ee6653de96947e554bbbc574197cce66c8db25168a65e17a9451fdf2ca5c7cba37a68a659934572652a6f543f18b3 (by decide +kernel))) (s 91 (s 121 (s 75 (k 6 7 12 0x95a57c29d355d1ca5eb456e0b794e5ecaf05afb66bde6190cb33a6e25fc1e7aa8bae6c9b9a3cc8861924431bcfcb0497048c36f1a456e604dd5d516e72b68360ce56d069af078582c849b45b0d7ae102ed918fef3226605432c305a63c1853 (by decide +kernel)) (s 57 (k 6 8 15 0xeae74525be463426d34b82406f858a4b90029fcdf29e40c18a76815f16e16db46bca57c939ca5997475acdc2ea9f7309ba166fdee08b24ef7054e6670a77b70b6ad66a5f4bd49c71e2dedb0de0116453995614f46c1ef2c0c71459b4352ba2105cc26a7049a2e0f0b23e95ec9d1dde8368b0b6ced33ac069b53b8d006ef21b980a6eb294ae8986e9785ba4c6c3359b14c2ceb4a7f374fd7f30bb8e799d424ef259ae616840a0b7aa31394e1e95c89e2d2bc88c689d015deb0514d17c49031a52469b8947a0a75314cd7bcc068ab0de70e87aceb6ce5138e90a74b5455a2dd4f4729a2cf5e0d4b (by decide +kernel)) (k 6 8 12 0xd4a35166bd49280e92956419aea5f93edbdc9cb84a66aa5d339ac7335dc093d1a8b48b05283785009c8c726a45c2d484d552814c08e56ff7bda04ec614c26b4d4499d8614c171f3d7aa60d4b02e92235c76902d9408486370b854ee14d553ba1765c502c4845e177316769d4e2d16e2985bada40b4e60387bb9271459916b342998dda616d5a253ba6d1a0b722ce9d53bcacd36536785a5324990022d61c971e6a640d679c5a9cdc6391cd1720d9d2947ec974ea031c8930437d09cc0b52f2b (by decide +kernel)))) (k 6 8 14 0x8532796505bc2a2993bdb2702d1e5e56d9d164644109776481273ea6d905aa68a07f965369ac20273c1924a9f8db23bf12e1b7cfe2f2394e52bfec9def35e5e1ca80b94e77c3d91eb95159e2c1f970a0e8b7dfdef5fdba82f0e3bb126599186de4a7166853adac30975a960c369176a2df9a2ac0bcae95cb8a9fad972eb98edcbf9234ba126496103b2d5a7351b6b85d16f064912ed7de60bcef0af7927c972c8bf198f958f35e92bdc589535dacd00facd94d795bed1cd9f6c9ac08a6d2af3198d37db0cf414d2220fc70b511f4b078ed026c99a037c18174a15c16bff6404c66cf066b57839acc6f5dadae737aea354baf208099851b4ac14b71a05e8ba5c3cd6f58f3 (by decide +kernel))) (s 121 (s 63 (k 6 6 11 0x3f20b5398e4eb6939b94e12d140eb992ef523932c6bc261fc35af4a617a1bd57435ea6bbe1efb66f3ac9776985b6f84d15486b32cc99a5eb686932b6603 (by decide +kernel)) (k 6 8 15 0x18a05c5bd8959279354ae0702cd08393af8b81adc6bd292932e960fb983d66c97779f2ed7a5309bac91a681207b54fdc18b3908a67829369a296d50364e94c6bc2d97cbb0d9a9a7879a9e5ab6516645d6516bd6a36552cc9b0d9a91452aa7b822d86993168171ad46a9d0a7a2a8f070a4b5c6e01341b359d603248d43291ac59b52138fe523f95ab4ea3326cac993e8e868d553456adb691e2a5c125b316689c2e4991a4d02fe435a53c2f1489236b9a97c3f15eba9751ee54fd9a64e322c07e3dcb803ee653a74a533dcf8f7204cc9b0d1bc97b941669d1bad3813326a31516f4deb2a3f12016cd5ef66a49f90106b94f564bda6e25e478651aa6fa347f735997cb745dcf294faa8bc2c16a6d72ca9286a3d3c1ab3 (by decide +kernel))) (k 6 6 9 0x253492eea79ad19de696aa57af6cc1275c8a5bdfe536d5677364f79b67e36dac4ea6e9ca6cf3026358f3 (by decide +kernel))))) (s 121 (s 95 (s 61 (s 63 (k 6 7 11 0xd76b0f42fcc64c6eba7c3c38ccec769fad66ab705a37bf3a1a2347a94a6e35c6a533268503d492e6a5a46b7da748ce79de76f55127cbcba4d18f4c56293caa3d3698596676d5276bd3b1e0e768e40bb39d6c9dbc97a55c2e8f7be2d83bab8f0b25ec2d8cebb6603 (by decide +kernel)) (k 6 8 13 0x95da7e59d0f9da74460295fe7c8e1f889958004f19d8f0b159e029c73b6d3a7c58a8d49d3be8d01bd322c97a8340790700ac675e29175aa291a070cf164dd8afb592d8be78943a763c3c3385ecfc7a164dd0ca73150190d8a9e6d767fce29164a45e9ccc8a5be45529e27cb04f33a6099e38c8bf1e2bd725c07c50392e9e767ba86497073d258f66d10e566bf3d26db4e99374723d8123cd39f57e345a0a2228fb62bde69346f4a72395b2dcc6aad425cab01198aaa5298d66bb5e366ed630789cdebc8d0b654ee2a352701cedf1bd769b0793d2ddefe3b6645ab3 (by decide +kernel))) (k 6 8 16 0xecbde47a16a559965af52d4ab32480d098b5cd2d22db68de903fbb3432cbde2bb526fb5b23ba998e5aa86c5b64572b314967c0a6d8c592ec065915fab38b9adb6f1fe78cab39a0cf1e1962fd3d7ab3b2f76a510b8f49a8459d114ebc9b69c625200c16d575e4d9598640fe70cb3726da8c6b46a9c6cf369adc12112100dc6f96a538e78b35c3d59bacd4a44804c96ea74724dd5d409bac9322c52c4a301e271294d0b819562b544a005c801bd90d83d8db6d2c0fabf2a1596fb6575303ea7640362ceb (by decide +kernel))) (s 91 (s 65 (s 133 (k 6 7 10 0xf4f2a13578c72f439dae95998e76fa5dbd99a93b1d2fd74a47f57f3e5367ce95daa8b05a1443e56a96d444db2a7c0d6ae6b81a2e97a28616c66c527a36dbf111e83658836a9a32268a8218f5f8c76911ef8562663526d9745b647980daa59e6cd1e5603 (by decide +kernel)) (k 6 8 16 0x1f2f90015c4f754ecbd6f995a6362cd28584ace145406930c81e8b149856629de29375acfd9fd42c98c92fdf496b2cb652bb55163bbd48efea9966d9d0d1ffacde2e076a22db24b429ad7d931f17a9a2cd350814b2debf19574b07651ca949781ef3061bf9ea301394079d5924debe535ad9f1b56db5598a70f0191341a579148daee8802ac8949d2809e2518b5618e6b1ce9e9c9da037db2c91a9c666ab226b9da07b0dcd59e1f135eba163cd368aa53459f25c59a2f9eb5b50ab5e84c1049b6099eee307c5771ce9009270314d5092444991a5301a8c24c0345f3c5449ad69cf0b45bcad70cb3c32f96a227e76660b8dd2cc6034c48f120b709e2729b110d33ad1113988818536571a9dc1d20a644d3681ce8b5b28f342f2b (by decide +kernel))) (s 137 (k 6 6 8 0x1b2c4335af1ef8359a0705a8c05174b12785a10173b88564a5a6a96030a655828de41b194084924c06a334cd9e4d580d0ae8addfcb5ac8b (by decide +kernel)) (s 125 (k 6 5 10 0x2ad400ef7cf1e034f3a0660ee28b918582579d10be4a280d4b (by decide +kernel)) (s 131 (k 6 7 12 0x10b2b7cb6cf9753a7ee338587cb6dbd5b660765b8de4ba8127322c976c9c661fa103659bb02268acde79d59259bcf166deef190cf1446a9433f4a91120d93435c516b36f25591785c0fc62a8551f35451acc88009c3a306dafe19e0d17cb366e374f3a6576cb8f3e9136e84e66a9cb3c499168f5e8c75c2f324345f659bad3995763 (by decide +kernel)) (k 6 8 14 0x333ca7481cf136e912ba2ced4a6a580c570e2b870a69344987ba917c10cc06d948f1679ca8ed86734c3c0cf2744df708912273b1a5315151238d068f39b09387121d58dab69b0769a5424d974e24626db6058c18b322dd79325e062def314b9fb57d91cc1f0b150a674c4ed2146cf883a53e4b574a44740b58be160322749c26af3b67cf3cfe8b287c2d0592ac0783a2e52d59956225a6cde45a7381b6679fd5ed16e596ad28ac8598c14bf1d291f848de9489d8d145bd9fe79a6ce962a448a1a917847545828de6b47e8926a580deb (by decide +kernel)))))) (s 69 (k 6 8 13 0x635283b4d9b5d508d4db67d562ac36b22e5567d11a44f59d9c799a414d9b7c3354a0db3b55515e1aa11a11b3d5eb324a10390cb5acdcc6f9e6340bc261cb1c0b5bd5956b598df045c169b16b4ac56a914efa78e76b351119d2fabb38a8253ba533a6a96ae3342835c65c00cab1e6d9ebc12cbd58f34ad59cae3736f2b2331b73bfcb531ecff91a3660d559722298239b1d9e24c46dcebcc31825311ae0b36635eb8ab31859ceb59afcf6b4226d8210d7163b3c4991319b0dea68b711ac4d8702d70cd139919bc00c82db2dd4661e338cc57c6e0c13b2dd6c3107e5281c02466e7546f199b35af93436c603f3673ad8e0981a75c0c115acdaa5535db927035c01e0433b2e86fde036b12340f9694cd9e0c8b (by decide +kernel)) (k 6 8 14 0x48d25b00ef502a74e92694e66951b2c03a6f4fc6d93a79f32b3469192369cad25b671ce850e9bd323d8f31db8711ad5c970d0f391b9caa18cab5660b6ce3dc570fe722df3b41411ad5c676ffadf20dc2955b31f3b414fa11b67d56895bd99e136a64af96665953c0f3273559d5635b656f66ef92281a332cacd63f8d883394623a0379ced719dbdc667c6c584da9b8df61256b46663e2d551203601d7e359ac5cc50d11d4b58ae94b722e758f166f9c32032bd6f62f8be5bc444672bc768ed96645cc197194659d368d4ab53eaef215c38c5d25b81de299a5bbb37601de2b1e6acd2b (by decide +kernel))))) (s 65 (k 6 8 14 0xec8208ffec6a5f64ea08c0367cf7e2795a8d1dac01679e166186d8d59ca9d41ef7bed3be06a7a240f95daf7752b55db859d00d8b3e6db4140f4db23305b7eb9f2c7b5a6d3185ec16d2ac060a24681de47d52d3a73cc181813169b6792ae20a69034481607cadf3196c8779ee04b5d961b4c719b3e570dac4db2194aec7c6779866b5f8e15b6b8c1682d0e627fead6fcaf8b6cf52ae960ad44b609a73b06a95e03034b739e6b37f2d5d82cd6e73cc99b6566d8c76c9096a4ddac76a73b18160b87d8354e61edce7987305ebd96a9a9b2b3286cb60789324e1d73cede83539d8ef245d890ce798d72a0a05c06cc1db2e5b65bbb31c6d966e9ce79c56acd0b (by decide +kernel)) (s 103 (k 6 8 12 0x1691535564f325dae52bc1c02e5d6c3159cf3b2d5237b8d61a57c5afc59aacc12e39e76325a1b904e974e4af57635667cdc6ae46969c8dd6cf7b3fe43bc881b934f16091a7e72279ad395ebe4e093a6b367bc5f63566e34e93de863346a436d9bd533de2b73ced0e63b67bc5e1c1aead59b8d0143e2604c943bb6ddbc683bd9f8b0ccf78cd9e46532ae52a049d3048d7567cd59825495e73d4ca74e79b2c133903a1bd3956ef153ddfbc66028c06b179a8cb6dd3dc63367bf56391ad6be2db69d71cf560bb9620d7159a708a9b2e5873567e3 (by decide +kernel)) (k 6 7 12 0xab87c65528c9ef0aa70e704ec6f9b55a1bc39dcd62ed5be555ab6db9dc6bc1f174aa9626db4098de1c3aff32a1dd4785b94e7561edb77bd80582eaeeb56e6951f1361b4b04c4ceb91ad7b5ecc15ab56737a68aa3569793cc09f64d6b57995e73dcc6f952b52666ac402413b730033e66903ef73bebfb0582e1f67dad737a76905b2c09e2d778cb931ecb31bd743 (by decide +kernel)))))))))) (s 84 (s 89 (s 115 (s 108 (k 6 8 12 0x1172fb3f164f61d568dfa450c31c0e0b06a31302c73418960b85634ecd76e0da25523f9705aab90a8d9b2f523b469d980db996dc2f21268b494c7a9c3b93d0c35ac11a6af2b2a036e70b5545247951c2e045c0259d2a9d6092c964a8af9c2e560361f0cb6de4c65b5b8635837189e8d5295c76f5e14c36e61c92d46e18f876b5c849339532dbe4c1b8594ef95d96b5fa9ad5eb9f3c49f640496632a164cf95c1331b8d51b9558d683 (by decide +kernel)) (s 120 (k 6 8 12 0x1eb85c10af416dbffe9f5be5e1cdf397a21c1a60e5fc039633494d63c100f464db4ce5512cb9ed9cd1725a2ad3af0fd49b65763acd535255ff1a65f3c0c1d58d49fae8f526de56034273996617555bc87b9f3aad8c3994d6a1a56fd141b12e9b486aa1ded746c301fae1755f3c9324c39e811a96aba932b04934b0d99f730ee694265b48f8df3719a72bc5a6a34e1d1ba63254d599a56fe10e8f2b119160b602ad66f00c79ccb7c90da6be487e5eb84750e2d701a6e46a7d374ec311a6d05a0f98ed6d20461e8d36985ac161bf0c06bb7ceeb0455bb5d2ed628f983e1980e032db4f8cf69900d1780d369ac486649f562193962286c779266361856a3 (by decide +kernel)) (s 130 (k 6 7 14 0xad24e5fa78d61c9da5344bb8e544785ced29a84b435a9fabe794e335c2070684645d4dc38917859b22915859cacce59defe7d06f4af31271923d08a9c13c40981cfe4917aa24a4cb69d6ac734439f8e32acd89aa5786923d86b5e3a78d775d0d03c9070920b831270d52023b8720982f57b77573bae135e6b582a374b1ad4b (by decide +kernel)) (k 6 8 13 0x6d65a2f5204d0b54abc9c8b2da84a4df205d46a1645959285f6992c6fb4b1d79c384c1e1344c6f766a342f62e1c92709526557765a55efbe511684ca67b951291972b02704c69c260f097662aa791566c6f2c957826a348b2f922aeb596701d70ec6592ae5993a90cb24d87e4b25ae6573358bd86108f96ede39e24cde691f270e61b494cf5260a84f02650ba92852f94ac22f2f876abc84c52cf23d666e709dcdf3f1b99273c56d8c09b8d93c16997955cf7222c116d4c16d0d0a22eb8c35acc7a992eedd985b44992d5e49c3986d3385f2796508a996d650a31e5704e12494215cac48598aa9c66e508db8758a8820dc2a6358ed03d82cc1ca998cbd6b251bfc9b89943cf6895735ef41a136712f2c49f0f0b (by decide +kernel))))) (s 121 (s 75 (k 6 7 12 0xa6890b8dc251aef25c54977f66a9b3cc4531a34ede4a1c63d36c518070abb2c0b35b035b879b2e29fe4b992ede4adccc71590d53796198d58ee6751de46b0b221db19daf54428c880bf2cd24ddb2a3348ad1e889ce14af0af4bc9a89208961cb393e72a3bac29aa639099aa26874cd1169e347c689c94e488864d51857885e4ca02331aeda2e4a25e167b4aa8957c9072c783 (by decide +kernel)) (s 63 (s 67 (k 6 7 13 0x9ba9c13e922f55d6e315a24d82d1c9348c176f43c39a244fa58936f0925e327c70497f9c01ce2b3cf7029da4a6b0daf04b7553aaa6c95596753599c6539b58501706eae766eab67cb309ddeed57f2c3aaeccc660937d6688f4846e13cac0b (by decide +kernel)) (s 82 (k 6 7 12 0x31c4498fb371c319f3d55cf2243321891728ae5b0ecb94ad794d0f0779617921e0a9b5dc89e5cadf3a83294c76897f3d2bc2f123d64b5cc6a1704df2e71ad4e0d072a8937faacb43ceb472343265c65bbd9216639670c244e16e797e971cb274bb0c0be592cf6e971c97192c302d92c703d28a342eb2635298e70bb0e8f45853 (by decide +kernel)) (k 6 8 13 0x3730b5477bd5a20312dc0847950964c72dcb2e702e16c6dc23a4cb22d479441b5c9640bf4e57a90a40cf6d0a2844f9487a10f690c0b91a7365a3d3baaa1593cdabb64e632bc262350b2f85aa3bae550f434c769c0aa438afd20588f4b55ae722ff30c856b1c56a0cd4869ccb305e5bf375dbcc4a4910f36d1e490784f86c5fa5d9365f02f02edd080eb2cc174063cb55a615477607c910c470ad344ed92c261485a802840a6b938aeebfac77b043252f6c5aebb493e046c7242c4b (by decide +kernel)))) (s 69 (s 83 (k 6 6 9 0x18c5e27f5ae789eebeb8cb813d6429a7374a71cf74cb84f73b36e8af71a73082365c20d0a93889c2271c6e98abae8763 (by decide +kernel)) (s 67 (k 6 7 12 0x1090af8d91570b090a78583049e58609bbd149bf77b0e4b4481675c8ece172217073e0a205bbe477f84cabc4125c86681182c326d9ad971a08aaff2e2591523048d77c88ecf6e6d073449bf19ead29548d91c69cb3f002a205ed624d0b (by decide +kernel)) (k 6 8 15 0x251207088037e9860344e9c6668d57c98501aa48b83eecb955ee5cc6e49fe767f54d4605c1d9df0359bfe669659878cd52c01479ff34db85a2cb2264bbd5ba12de6fd2b88a8089c8c97b1925d6555a28968a0350723874117c06cc769b288b5d93056655126abf82c82570976f9a27f90502e29b294cd9a931ced733a00af84aa470dd927686e501d28a6aa95d3985359a0a7093679115599c8655ced03ba6eb63a6dd0ca8311a6dc24e68588d4794aa837d30d07848cde4b96687e526b342bd9331e0d36e10ed627291384f5341c2a375f5e8ceba1b6437367060e1f8a9675c728b (by decide +kernel)))) (k 6 8 18 0x85886152608784690af84a5bcf97552b75dee3fac65598da2400be173febb10aa59d7cbf4e7c27270afe13fcec7836ccde27814291d32a52dfcbde69985b1a17b5b0ac380434ca8cab85b382a7996676183255203ceb5a689ce127efaafee4bbe4c77d5fa2af393463951a29d4f950add42ffca8ccfa5d562a94a7f5996897389314d4061ceaa33b5d8d0bb482e0d6a8bc76f73e38dc966b4adb38452e8bee6abb4cd05e9cc76aebfac8b9caaadea4c4a154ea49370ba9c76816239dacc94ccd53a2152dda9802044cc70c8f4bc62f13d57aa001282eb3ce97aa9023facf2c2098425b96eb54bc4dfbc152ccb4a554a69fe996f77fd6e5ad311a79c1f5b1d1642a48623470b73c46b2926aa2395695d0db3476cd1f0745df3 (by decide +kernel))))) (s 109 (s 120 (k 6 8 16 0x68eac64e90046df1a5c6df388d3209f16326da16b945ce6bb594a05df4156d9963457295df3c5dcfd624085704b8ec6a4e52470e622356655b2d9bdce47c563977c584d603c52ee8721142355c1e73e517e6c6ac0e6a5e282e17520518dd536601f1c5a241c2ccc68232ef8b2500d04755e2bfcdaf938d48346612d44f9e0c398e596b9c87897705bf5475620c478a1cc7241ce1455a39f306039ad8b35f3a1f65f556ba1293c59688f1439b16cb45ea88566a3 (by decide +kernel)) (k 6 8 13 0x1b905ab4f9267829dfe74ae86aa345c43d1f92a16b62d52745def244aa5aec60d9ec28b0552ea159f25f203056f61ea6ce85eb20341e8e32c7a8c235b27a9c569adb3b8d064ae735418566acdc4b0b3cb1c96835d38b2d92df3d82e66a748311e8c14146bacd17c3944e305446b06ed745b458f259ad3ee1cc146fd4b8d49d53ecfa49b6d90a1ae9a8c6c4745b464ba2352bd8a88e36c61cdb9fa689ca9519da62cf9fa6b34384c2446c5fd7452aa5d59cd7f970e3689b2d523edba62cd6dd2b312fd3335cedcf6b4b5190e2b (by decide +kernel))) (s 107 (s 122 (k 6 8 13 0x84c8d3e2352b45e400f9929938530b719640a1387221666b6069ed82635bcd9648b9a245953c46816812d0465961c277bbb72bc8a09f2e1735d0f1952135d6ddee2de69dbc24a8d352f9ac865594d63cabb364b1e06b1e46a38490d76e1604e54945b97761e0df6c81a8215745eb82da1a2d2ab273591615a2d34b246ba8c09e0466acac1a5d2a3027822b0e75b586dde03094be8cb20e13d305b9564db2d9f6765d475b62f91b8f928f8e72948ac3bbd4b2b0564b01182dde3b4af11e5f15c8f95f6b170b72bf135d0e73740a15c5b94d927539a4d759960b79a28d196edc5db2305dee59def158526bc64f90e9b26a3f1a3649057c4db22e6c935c8bad96c8a3cac2b47289be447b52b92ed3759aa958d389bbdf2ac61cceb (by decide +kernel)) (s 120 (k 6 8 14 0xd3398ae81311365d339563a2eb94e6e33da472bd89cfccd7693195466a430ad66e5e67239edb3fca137c166b5e80dae0afbe311ae564765b60b1465cc93658361991e6b018264bb24c6aa47c3856ea595117c8ed85b7cf95672db67a0f8b2c8c63b47698e6b21b8cd714b9aab164cdd5c90fa0fe8c46c9da4593f172fa198cb3b414d5519771667b55499c568b2c669edd380d1dad73559a88a03b2e6b61b2da8b32db2986566da9099bd8729b67e9949162cd54f6d8fcbdae52492a2164aaaa5c96c98498d92c49262cf06aa275552d2936ab374d843f76a1f60abcaf161bacd927379eda3d831b1765873 (by decide +kernel)) (s 116 (k 6 7 10 0x146a52471a0a6b7a3649bd8e0a0aa3112795076b1e8b0297393e6b21c56c91afcb0d93f34284506d84572395a0c272eec3488e5b4c305bbf2ff1aa5de6b648282973b26a321c2681ed63fd5df2790d92e7b81192d067263af02b8aceb (by decide +kernel)) (s 118 (s 126 (k 6 8 12 0x79b04a25a32df199a64bc53db8cef324cf6ad0775104ecbc1a5decf0405adcd42a68f64655a7043cc9f55203963cacebc1b19aa89b25da7db8d3268fbca0dd8e49c26469efb66941a8b6b4e3355aaa382654f96fb7fcd170db97d1c47edda9fe5b8c36a8a31b9e72b8a6c301a84b9cbe47790e65b6efa2e84a311b196e725d06ea6ea966c66973d9379e57534a9c1335aac350e58740bad795d966365b609c38748872cb8c8892c76c9506da68ed8a62364fb2a0d98c06f2d92755ad87b44e85d5762b85704e6b (by decide +kernel)) (k 6 7 11 0x192d92ef4198996db282735292582ee7a22dd19ad39856d9b3f0688e6f71bb31da0b44ee599e84655b95f65c5982dca2af6345adddb365b9fb43525ad759648d79c4f859edb5b94f389f68b99ed22e2b48bf8e4ab3e35d8c970b89f6b2f82675dadacdf7353195d9779566d5932f2a6d99af9334c5e0164f4abbf2b94b8c99c94bcbb85675853 (by decide +kernel))) (k 6 7 12 0x3f247d07e4be0d027ab3787253d41415f051311b37d0d87e95aec36098d76b6cf04921d68cdfe4b90db64159ae1e958d01688ceb9ca5fe3574f11258d6ecf92228e4c75a0a63052e615b64451c987b42b0e3ad9a4e765a8d9bce9b2092e08fd9ba64bd1e093565b8c176bd513a641689ceb2e6499bd79badaef9ded9027aa27f2ca98d723 (by decide +kernel)))))) (s 127 (s 101 (k 6 7 12 0xd925053bfcff423d1ca47309dcf45408ae7936c4fe34526fe568b9fe78cb9f95a1e5586df387752d173e89476ab347b2161dd8b44f31019e6be7b267b5289cc72a2329474a8fc615f253925dd9e4823251bc90316b368196562322c0b (by decide +kernel)) (k 6 8 16 0x1a9ca02ec358fa324cd72dc168b0b80ba329b2434ed67b53bc9701b25d284b8cfb1d961cd14283919f3d73a9ad5ea697319a5cf182e9d8bb661b53b87792e82875348b9acb699ff4d3da515cb29b6586d3a2a316eabc72b540bc71870d74795b1379a779ed12304b4a99d2e539b8fdbaaee6f9e56d65ce16e5ec4e7da51ad372fde2d3eb97305a6372cf6f822e6b9660b4b9a7308a270a9ae5325cb244d198b2c768ed31a2b1e7594d0bfeba29d79594dc1abc6a493b245f6735b8e2b349772cbb26b5c91582a72dc6b42e5247c1cb2acdacd6d1d140c7c108bb4977a3fd3d523ed397880aa1c0cc6a3ab85b150cb6916ac1ae59da52ff38ab165b769f48195d1cb6cd116ac21d13 (by decide +kernel))) (s 125 (k 6 8 14 0x396579275b176936ec7d16fb74077567135196e099a02d8bd50e0d6a8706ace1bbc46838c5be7af0e11f06ace89e4d55a1e7784f9137fa96fb2c57dbadfa2b992c130ce1f44048260990d8634e341799e3ae1291d8bb662a04b95cdb18b5ce5679cbf15274405638aceb5a6a913ad173c972cc7937cf5563c6d827d8d18cd5ef6ce4895882694cd5f35565eab91126f8218f46abadb1a5355b2e474a00c298edb3f92defb716a73594d8af444d00ccb3873fcd9c3ba20346c302d0b (by decide +kernel)) (s 131 (k 6 8 15 0x56d1125f7d845be79592dd9ca62a8b1a71bc94d30e1696d82765fe6132df72549251fb323ea919fc996ee5ce54ec5d6d49b1423f1d96bb6c3f67ea8572a7c9e4b945725b733190c146a554fca5573c46140196db194d4382d9261fd7a3054fdcfd66aa5ec945c0657f9b1e3edc4655d0f5368bcde692a7e5ccd7231aa4d52ccd522f1bc978c9692df19ad9046c33a266ccac121f911e5f631665b6ce334865f67167e5658170aa50eeccf6a5112b10e15e07e955ae7cb0956765888cab7872f42c885992b303bf9605c73 (by decide +kernel)) (k 6 7 10 0x25b53587876cb37605cd19266e8eaa97a1259b3766bb536f9c06c786398e5aba092309ad12a517c501e296d22493e9b12c61ccf69b760bc8ac0b99ae71acbc3688d103d103d99d8cd2192e39625a2046bd36eb1083fac46b1c14423e373dc7b78e20c07a3 (by decide +kernel))))))))) (s 97 (s 126 (s 75 (s 143 (k 6 7 12 0x4a3366f2a1263aeab34d5d558635d5ca46f0acf9acdebfcf344bedda9be54f65fcd53d9e796cdd79c69d4dbbce935aaa8da9cf325b34db54635aa9d14f99da5390e58c31e7b97a09265334cef9b648a569d3f1a66ab8178da45e31a6591241b1cd472344f229af3215d409657c3 (by decide +kernel)) (s 83 (k 6 6 8 0x76ca9531da471a0a9adb6a05ad769e5f6f5625bed32da6c1e6b85953af85032054e464a15d5486aa247ae858ed7af67d7a0135e7c3 (by decide +kernel)) (s 103 (k 6 6 8 0x7b46b82ac8759591f5625ca5bb866cb3db67a8d923126b1acf9caad71211aa7b1a5caf57293a63cf325c1218749d079c73 (by decide +kernel)) (k 6 8 16 0x11a5b66a46334ce4387196616d30b51c518cd6ef65ac23cd6e4cb696d4ad7698e4fc0f24b05bb239e0ed3367aa81053dc8736b9499e470b6522345f663e186428a36eb3487705bac2909aadf3fe60bf032c66a3fc91d08b49ac46cb7664adb27e4cb51e370cad1c8ab6cbf1cd610bec79e65abb01a55b77bb36dab7f0b59eee4d471ceb992eb0cf0a25d4ddbc8f2b42bc0e470b7878a17c6ce21460b07c646d77596db391d407311b674e0add66923ad7d582c8838d0567cfd44f9785785abdf8ea38e604e52544bc94c6242a40aba5f4fd33c4b91e267e1e2d90e4e486236f904ca93b5a9cb36da1c6a106db006b51b4d213588d5e7191a92f393a6574a21d53821e62a75f14e6375d57eac1640d4ab526b0acf982f0b5538ed63a9c0b7271cd8b (by decide +kernel))))) (s 103 (s 69 (k 6 7 11 0xcb1752e7425736447344afb3f1f060ad490691ad8bbcd59ac971b179e675d936d6034191a60be314866b3cce9cd78a776ef8853648cd9660441c6691af2435c133e66a4ba4eafb51a39f4b253a7b9139ae966a74ea6a1c69d59510c76c17a9a8302d6b (by decide +kernel)) (k 6 8 14 0x5dbf58814811da66ac84f64c8f865b900cbb238629be972a40b234f540b7189659c2e4b4ab448d047235c7c5a2b4479971b74fb23ed33c2ffa8daf426edf3f52065e6d3a2ac464588d39b7df66954731a6276db6c1ee63140b5e971b4e969b68d1053e9079b8f8b526bb4affbd12a5c46c7306b311cadc3b2d1bd96e0e79cb0e9da7ef9499e75fe969c2e702f13ce29cce9be5ce9c0ac699178a743c3561b824906b5f17e3553a1e3ed1ee638b7da25ca6c834748167cd8bc554f98cf12cf0f1e06434ecbf1b873e5f712d920b706a70e1d7990ef2a337c60db2e76e73cc66d576e23579d039de7c6aba7d57b255f6413bef9971a8c863ce569e546cb56878e395a3dcf8b56581763 (by decide +kernel))) (s 131 (k 6 8 14 0x44e8470a43f7b6447e3840bb65b3dcfc6d9504a435a695a2d7bc879c14ebf9cf9c96ab5d82344ee299f90a56699b97f1d73e488dbbf4846fd6a4c95cba0f19570c2f5813c1c596d3e56438a1c9aadc1dde5982aec39b644351c648eddc28a4c5367f8d56a9755be3b7d956ab6f7e8b5cbfd3e6bdee5ecbf1d732db0f8b2f1f17c19a54ec8f981325c56bf8c7be0ec64bf474113dd022dbee8b4a9d93d645c0d40d4252a3117365c16db4d3addabc11d6eb7e9b63b2c868367ba08e63b48ed941bd604cd3644bac9e6db639b658f5376f70437aeb982d67c9639e0f2b (by decide +kernel)) (s 138 (s 69 (k 6 7 10 0x1892cf17b99dc9e0d239ad419a54e35a2d61bd64b2a4cce8eb632758d38cf9aade3e3b8a549d77b03b4e986950ea4ad29cd49b6d803405c56e7150eb8267cf59e0dc1b45b239a5062bf4a0c3ccb1ea06b7bccb (by decide +kernel)) (k 6 8 15 0xd923f15a70b4abb9331b473523ad31e669dbe57bb8967cdb2e734f734cd8d6755dda166f5a64fbd08cd8f888ab37dd33c4836f99569972ea92a7acf804e3391a3875ee48b526cb45235e081998e67348ee484bd77ce36b978cbd604d8bc570b5c8f2236d4d73ad37260b438816e1ec6451962deb75a1c1aee4248e74c48f9ff31a6abadd5686693395168e4f17dbc58f335aa4aef405705cd1aec6f5f6ddbce96761a95c4d12ef689ec59f3c5d3ddcf9e2c3545b8d667bd645d533c900a4be33279f335be25f134536cf59f166bc447726291e7955ed8e4b4a64a36e780a4f172453b9e33e78e2b0ff235bd76334eab9e46690aee645b6d28fe0807ddb68d39305d5921adeb14cf239b178bed618d14d1bd8316f7828d3de45996a3 (by decide +kernel))) (s 145 (k 6 7 11 0x94a3e438f5503e86c365b90842beb38b2da602bd0f7325f542981e408b91ee6cea3549ecd76fe3dcbb7cbc559290c25c9978f7395d737dbdb78b44f72d72976c8aed2f14665d8e80132dbf4a9f1bb72f5199767a18399be28225a6953844b5278b241a37354cf60e8a31512da0a50a4f3355d478ccb22deb (by decide +kernel)) (s 152 (k 6 8 13 0x35b94bb478e455a05c2bc6d3af8b6c8d3d75dd49b0d3ab489d2a4b951db35817c11975a15cf0ebcacf9e2e2d972a04ca98b6453cf73aed2c4a41e6f4e4b1ca957b205a4b3cceb35d502e32e7bbe52271a05703919172aa713db69b7f592f14dc558f3c5275cd69e2cf7c5618d49f99638967cdb22a14eb384140a3a317436da23586347df06817c0d961a0ec8d6f5da508147276346b3e14c71a85a340be470761b8357084053e1a6580d02d41faa9ecb7ac8bee72b67c3bdeab6bba97b0cb430a6ab6466686d346fb3a9debc2ee6f9debcadc2aee2b8faa82a54c0996d1283c939182d901705b8392028d28deb22ccb (by decide +kernel)) (k 6 8 13 0x1ea27f86dac04f4aaeea4c169cd62ed9ad79513cf9eaa24e98a89ee90057cce167495d0c53006a11a427843b580f336b7731b2d1bca9e6d705cc8699638d1f70a65b60503afd49648ab65b42f9b2d5a78f07630569a35828163b486c97485f0364a1c87239540c34aae68de45bb2deb22f114e1ff921d7352f6c5aff93a11f16784386e43dbe06fc3e6d1be564bc2d86e02da37ddeed6b1655adc1d7381b87a9ae7daae76590debb1c29ad051a8e15013ea7895e0491a2709eb3db8583a1c288d2af2ce121b0dc5b2deb22ccb (by decide +kernel)))))))) (s 120 (s 131 (s 69 (k 6 7 10 0x27287b56a739daf63cb2582e1dfb30b546d4f9456a1341813a5bc09439d7315b2beea7e02b442f10655daa9c01a440738ceb72a13a0d0b0c9f785a85b2653d585315be9eac19c309882fe6973dae155066aa7ce14aea6dee26efb72a76b65a1eb4dc66b67f02da6b05ecb42c8f15643 (by decide +kernel)) (k 6 8 14 0xa5b25895f8ad34ae32f7c912e9e951952e56d9e05c874ce568ee86cf7acab01a3de339decb42ec6236d54642d43b90c1d95e8930846de3a8c09f291fc06d958c76af0ab42f8b75302c99a041647324a365dd5c6836a109ac8bc71fbc952b1125a2d062104d92ff257e204ca9e2a42443c79d8e36d729b92c94770268c2434b8dabc71a171994a0ce690d4be5da80f4142055f168b5ef448110f2a66a879ae1111cc8b526ea3362b866ab953cb21b242bee54b6b39a547191d69a2db553b538da1dfcb867590af3952d069571b4cfa3fe6ef4222a59558f8809e26a24c9845c6d359ad0b41f8e368f03bf674b850b89384484788ed5a80df846d86e1cd471902e54921e4d7e469fa8f0cb21ab3 (by decide +kernel))) (s 86 (k 6 7 11 0x1a426b171b48b09ac7f904d21babab160dc8b32d96b2df2ce826eb74266b29d6e41d1a1960be482f983322d79ba973c9d87b50984d3e1241b946cc886693af1400b24f20671c22c59bad0ee2961f92063c8a13dbe482eb65bccdc679f3f6b2dac7d8655ae1edd6e6762d55888badac79538260ce0b (by decide +kernel)) (s 106 (k 6 8 13 0x7da238f4bd1365d16df7f4956642349a5421fa4ca499167b4fbded8262d58979cde3d0b957bc977af972f3e6e3b2dc68f792e746b4e6ab3519cd56ea74acd6b4da676a21554689926a4f8f39ac744e5f24cea8673559a97ea6729a2741ded5113446559171cca6a9d5608a745abc22c09d775a8c0eb29a979d210b6cd2f735d62b0c859916c9a8c8928faf352e49c0d123ec16788e6a92c685d0de3c8a66f9f63a1b7de02515f6149967d7cfb1f8d4bc453634224e95e69be7e08b32e86a9f6394f980d93acdb38d0f9a1795ccdb526fddec334d6469dde43dcd906beedbad46acf6b (by decide +kernel)) (s 76 (k 6 8 11 0x373b956696136abcd117e92206e25dd41b91e237571da5131dd0b35aac8db04e0bd2e5984d83f4f55f483361a660bbb706e24c071b74f09bcc00d41260aed8e65912f55c580cd8653580cd63dcbab7d2cd6a5fa444e34daadf4f55d3e0983382d46ea21abc2d5ee8b4f9b0ca6c9dabb045b1b579b1d95a9813518cd34e9e547c9262ddd98cd94c318755c165324cfb8905992b4d9ad799160abc3ad36a9cd6ab34b8ef0463c1703 (by decide +kernel)) (s 66 (k 6 7 11 0x87a6c1f801ed799a8d16cd29d16a1382e6e8952f4c77d2e5247e940d0724f72492e64788d3a2281c6d9af3c8ff4c6d9a22e49a0c47836d508072923f820c499652ab25465ba8f12f2a82d92241e751500d923c52c06d9fc8485c49a242e00c06d9fc8485cf9b0dee6e372e663aa645c35c8312f1e3250fcbcf9b24580350b12ff28745bb4fd20c1a645cd643 (by decide +kernel)) (k 6 8 14 0x1c6f5ee37cb082485ac789ff413488e6a93f0a5e52b187ca79cbce90b566972cdd6d6c3795e9eaca68b158845cfca86dab1eac2e7ccd47e95296fe941e1729bc7ab14e84445cc4761d2e41ff933b2ddbcb9d53dc86559cb3fca9617bda47dbcb988d927985ac5e9371b77b2d1e317d5b2d1483380a5b25284ea4aaf59595603a180d04c6c3b20049826786e241ad8298126139c88d21a842766ab8ed42c49e20c01f56e923c4e537cf5192e521fb95af54f6b4ca11c69111d4699018532e7c3 (by decide +kernel))))))) (s 108 (s 121 (k 6 8 14 0x593810835b2733815bb732556eddd186e5cb2de16e340377dc9655988da9c0cd3e32a1be1c96ce6343d73875c98caf6499e8fc495d53ccf7226f708f78bb5f284b95a3c6498d2b566e348b71ae36cb0ce95a653ab7b3ccb554bf2b5ac86034b981928cb331a217c1dc681f0f1ad79b8d13c8899c3cb9ae71d3f695998dc6e1f83aa63b4c91395ad6c3349ad9723f8bc7334ebb0cac069b368eb9733498eb347acf160355bc973d596f9583566c3448bbca48951f31ae506ab04bc1d53bcf9e44a9b546e59659b3ea8cb4512ad86a568a5557e94a22795ad683 (by decide +kernel)) (s 122 (k 6 7 12 0x1657b8b006e4032d2211b532c90cb2833da275ee8a0e2e0689c8b71a3ce39f2c0dd2fe047ca74c32b3dad9300379ae741a5eac35dacb3b92ad78e79a08e4743bcaf70416a76ce52d3652235e6992247c6ac166c30558d5ce8798cd61a5e16ab34fee20e06810ea06df08b4db34aa6ac256aec17988e4615ca72af23cd93396e7519068ca4f9b0d6b (by decide +kernel)) (s 118 (k 6 8 14 0x55ae3479b2df4897c509161350e691e635b8e52608a5209737265b52f3e1d703629290ca25c79598d96c2444bc8aa995391d0e7274ebff20c00e374b3a19759fca9371b8deabca1cb8742ca935619755cad34e97568957cb2a4d5865c23bf52ee31265953ec6e4466bc59ac5710c941d46cb267925c70b9ea36a4c1f654dc5aac88e4e1221536e7e3ccb25c659649d159996a387ce9782f920e2e13a11735a374812f2a649d10ff4a259bd6665c2e36c874fab24a1e0bf2879f0b9f4d126e3cad6b (by decide +kernel)) (k 6 7 13 0xe36550b4cf8560b30bcfb9661039925eac84465982743059afd2aca06541f95a27d2aef9535e0d723b50bc79f6580deab059644a0b85e24ed6823246e281add9966826656917359edd3ed6a8c5ce55b8139cb1e25a245957c035a0ef26b67953cb2da24e66b8f047cd759cad0eb5833 (by decide +kernel))))) (s 75 (k 6 8 14 0x3d24089d4819743d3a799c78d9bcf964424d26e902dcd809015478335a978f2875b5d78e3cf2ce6b0dd71786838e7d5c6d3ca9fcf8eed9f1740b6a88ec0e9c6d20d5fa36b0d4783e197339a735b9baf90f239fa8f3061cce692c73f51553b1695fa60bfa5d935f0f4dab171ce36924ce826be183d2f150b8f208b0ad16bb784c84b2224c710892ec80c5ee48b2a70b54e5cf3c81250892bcc8be1f64abc8d4685e7ce36a9f1ba03e02e978db5cf1a8e1e0c6b (by decide +kernel)) (s 103 (k 6 8 11 0xebd7b869a7b7ab05a47b8e6b4c93324e01acf6cde279110f943395889cc973ac9289d64cf326b6f9a5c9f1b66869bac726846158ad948d735b7cd3e4b0ac6b766c99af6ec97489ec7e51531ae468344a368d7f39166934a8c6f5a71b48bc241cfe722c4982d23ebb96489d85ae5cc06f1226c6836c29341a27b1663e498b2e89e2dd44f752aec78b6cfe89b1f178e66a1c06a1e399a4abcaf07c3 (by decide +kernel)) (s 68 (k 6 8 13 0x75c3ce6cf3f220ca8385ae7f3ed31ad37bca935ae9973c052fc58302692b1fe30763aa64b0733cbb9641be02e613757541b8d79f0d06dae97396e70b5ab80ef37403cbb5c2e7356b946db8c351a0be4f797311864a6e1106b1696e34192416f0c8b8e67b4fbdac7774b8e9695e6ddd32440c5e0f8bcdb85c421c8b29a73785f7c1d8c39c270f452ff620ed5c00dae69196495e6e6e6af32e78386c3609d85491ad3b543c4d5ae83869991f171b4a929c1e5e535891df043952454d8b0667b5ce7cd9492f58a5078a89ef0184164beb84fd4cfbe7a8175262340bcc8b474a05f09255f003333d920b7064a67c2709af3e1d8c6b (by decide +kernel)) (s 61 (k 6 8 13 0x4a0b4d7eab2235271372b5a70b72f3a082aaca295e4f16fb9d74abaca887994a7a1e61743c455465ddb399c3956928c6b75a3cd13830992c3146b51bdf8a340b5eb0b5e7c3c5538de0cec65373305d1f3399aa600870e45a8add6e639495712c19fac902f1c6b0b39be7b01a5192873323580d33c71a53af3258ee1c252ae359320b7ad8b2da24438edc3b80ee5c1a7ac546a460b5d606fb5f689d4293f1c3cc83769b0395bac24005c9449e5c91c723cdbe0eb889551bd6bcc92248c8d3d6f3454c72382c8b (by decide +kernel)) (s 82 (k 6 8 12 0x132d92aa3fa817f5fa2ad69a5689e52b8c9cdead2f2af8b9c9571f89d71e16da6f9b8c4b5cf01aa61d61feab5e815695a9344d1e56444d2ae1ad34bfd507a957c5f8e7295ea55d2d149567497d0eb31b70593067190a44b8c68f9e56194bf0f5a20548f78274785a73641065f2d038d46857359ac973531a5e740e6135e933233aeb414a0c6b4c8f217ae124795b628d69924c6aab4c1f0d8b (by decide +kernel)) (k 6 8 12 0x35b1b4692b15b6334c647ba576991591e6e3e2d95ce5447c34dd68958adb1b28f1947834e339b1cd8b3a68358b89079274bed395c6b8307963620ae86dd12a5e1cc29954eea434bdc64c8e65629c3d69244b238b5c8ac8f16cb833cae1277928d72b8092759f30658c59aae57d7c7ebe27ce417365a7564cb7eb9531ac572f2c9570676965b95c8e09c4de3f29d69806ec5ba85ec79171cd9636e5f80198af80be4f3e6eb4946bb18b31496d919cd69b2309ad364645cd6590e708893933a1b736c365c1a7bd4e451cd79eb3 (by decide +kernel)))))))))) (s 101 (s 57 (s 88 (k 6 8 12 0x6a43bf2d1ee351436abef9419d3a1a82d9216bd108e7bc25294f5971de64f4a3a681954b9ed93ad3a215a188f47999eee5d72453decbb581232cd05ee75b2ca589812d9a04a6592ca965932d7bc380e92994db9a5ddc989f191ae232b42df6d716bd162d108a1d53e1c2bc93c203d3b2a1c16451e03e1d476d7552bee446c5d79c8ea3a3922f650cc72a0b99652b885e6b96e7c319a8d0ceb81853 (by decide +kernel)) (s 103 (k 6 8 15 0x72439c974dd096e3ca8499d46cb41f94b0d6b9edd2e65cad9a5af259e56b8d33a6cb54acca119eda3b8d5251947432c40f129b25a8334468056d03da237261ce1c377b9f932047c9a1e8d165ba4389e87a71c9e402b7618272f4563ab311b2d520f8614f5596aaef53d6d3a6c34ccd50dabce9a0c36e521eaf11a2c5cf681199fd07302e16d9e09472818010604d6f468e7582c0469d012d2675b6e806e599f299f2b7eaeb100186b4f8608805868f97c75ae8ad13331cb3 (by decide +kernel)) (s 83 (k 6 6 9 0x373b90ef3c93b8d96e17b2f303865f0c99c663397946d6f3ce5edb594b3f95b8ccb8cf73dccf78bef6a1c0f0e6a5b6d85b68d3cadd2828b854b842b4a743 (by decide +kernel)) (k 6 8 14 0xab4181c55b47928adb90ddfa55de8032598319b6392ab3c9acf7749160e62b75c574314b91c6f0c180f1d69a20a047bd1e1c5743c1a96e36a8938a3ff6181d69c2df2e3c55b371b14e4c96b003de8d6b1f9ba2fb587e58386b4e4b900c51b6d4127a6d458bc003d0688121d6ba1c3a9a3c94f71a71a604715b93904b2c066ecc550e0947420c56a013b0d122fa701b93450ff43984466319a804f03a3c2adc92349b5b9e48313926f354c9f2f79a281355ba306c3a180f87095ae8e5f83f1cd47d480b079ad16095f2b86002e8c0655b150e4614d1e639e0c05cf060961368b158cc041dcf52218f46eb32e163e8f101494d15022a283966038649141deeaf29401c300540bf58ac46a5d0ceb (by decide +kernel))))) (s 137 (s 75 (k 6 8 12 0x9586673394d0f9250d4c66e0f29673dc66bb71db05c5f3de168f24835ad143937849b8575b6b68cebac2917972988eb6ea8ced460583311a87b52561dd72484790488feb94c9289e60097445e89fbed5069621401633b726c92612d722b5489dabd47586821615780c299281eeaa0417785a61104e4ce724dc2b967e59e6aa48c806a9900bdd82c76a3ac549754f36c5ea7a801c5ce685500caf07c3 (by decide +kernel)) (s 69 (k 6 7 15 0x6daeded67bc5f0b9702eab4cc295f4bc2db6a0d3d46933c25ac15001ee5db267a970dd235a7334ebb2e968b9952bcfc0e64f34105aad7678392ec5202d12bd162e4f394aef94a2a40623e1853a1b6ddc8b7fcad7c38c8803db6c172322d123d41ad1222e582fbe8605833 (by decide +kernel)) (s 63 (k 6 7 14 0x1ea0cdc93791ea93704e17c712d33eb210257d2e86cb743f4ff512c99a28018135d32c9e68a0c47755f160985d3e02d3454014b16f0608ef84962a83406e57aaf34b5b91a9aad61a0b591e2f0e73f5c784f1e0614c730016ab25bf581743 (by decide +kernel)) (k 6 8 13 0x9a87d93d20c72db245dcf90878304b6c887cb901804c97062b4f2e5f7f25cf11c568582e7ad7d1560369bfab96b40c52f8b15b0b840ce4116ca14e502d720cdccb13bb658506d2e2f42e3287bd0cffac46d05daf442c26b2e88be5885b962392e100cbc098a365e185c33c8bd0b04a9521c8bd0bfad52a953b2cf10156ecfd744274ffaaa8ad0b11c678304157c66728354e1d7204d9324d8605aad908b01068d5e03f987e1d16d4be2d96e6f0fd78be5020662592cb27ba1428b36cb9c9274c38a39223e1dacf7d0d915118538c8802e4645a93 (by decide +kernel))))) (s 65 (s 88 (k 6 7 11 0x39bc107a8973b6cbe2401b2403a0f87aa539192d67d8e3c754192c944d03d17c319b341b546534a895e098b9cd1e745022171a9325d54a68046572381faa0b4fab9ce89cfd74b81e672ad4a3fa597d0d66b9f4b76a8f8b59a75ee69d6b0cb4b1145cf3b563d1a3c59a973dd0881eb341ba91cdf33a6393aee32b4e68c1fb86433502f74a7a5c8f732752ecb4cf8895eb12e2b (by decide +kernel)) (k 6 8 13 0x1aa00393c06226fba900eb5f8e05e584d52849cd414362d56b1eef6550158ad52418700b3da872da0492e241a35f294b513cd521ce2b82c128b0c03973c8a88eaf05d382d5603e1bae9f07a3adf0903d570d068c9f090aa2c72d5e0a020e2da6b520e57e841430583d1f0b4d43b0d1d0c07230a62a0b93440f0670b44f071c85eab44605c8dd6ad212a043978ae79ce65ba51537781e4cd532046190a00d06ecd56ddf3c53c502447c7faa0129e71e4cc95b6a530a00b4c1514461482165d180c2baedabf330304c8ccf54f730175d0d068a4d904a54cd06b960c3ce94660273eef4365d3e8e94d8b01bf5c2445e2700b5f93c9ea6b34d9c865d3a09600e86a4ceb (by decide +kernel))) (s 121 (s 69 (k 6 6 9 0x851272446e96006f70a87a3f79166cc93089c29c8d33c922c164e14c99c279e2c00ab8d4188c2b8221460942eab4c82c8c430dae4f240e4d9478924697994095c4b8af0b (by decide +kernel)) (s 75 (k 6 7 13 0x282a0d18349a8192b4fcbe59633096ab02d52018f002982d054e0e56d9e5a2054c13f2f9354058ac35585311a076640044688c382350755ddec9768e9e8fd70ed2f763097593f4e308bb962bf51951c788d5023aac0156a92206af51aed415785332ecbc5e4df7e49564ceb6c964a9c0e7a5064a23aad12e7d5e15c066cd529dc979999f8bcde4bf493156c9775ee42b80c4b (by decide +kernel)) (s 63 (k 6 7 13 0x1737a8b5dc917b662f11a85236ccb029034e6eb2394982ab7d9f0a6ce41564b60487a7c5b2dc7d4997b88a96f4e8b1553e4bd2f72ca0af4f890b524a7d66a4c55aa3aa366a9dcd4a1e3d690c9ee6a08af0b4a70b219377a8c06b909342c4b (by decide +kernel)) (k 6 8 17 0x1690a1d754809023056ba96e7c9fc900f5cc81022a50b72e96a97c901c94ae64a952c00defa9acdfa00a5e91a1576af52fe8ab07cfe48002609d6e59b344abea29815e47c583579aa778529a5e16395dad96e73961828dfcd9c582a82be46030a719010814508e19200b4d974fc2d4ba2c126057054639ee45f8583645a612974b48bd921aac272d0b12fd2a3095205c357853b4a85af850aa06703877a66437bea78ae9c541a9fe9ca60b14e584fa04128588cabaaf08d9f26fb95e15e47c7b288deeeb4e799228570188fea4b04455f0c2c30385304104a01182091195755a97394aea517e1745ee689c084eff445f2ddf5525cc250a00f5295e13dc4a69f44a515e1625a93 (by decide +kernel))))) (s 145 (s 75 (k 6 6 12 0xa5c93c6da2752ee803b755aa331b470a6450a0c42f940f2c851b6a8d6b5da804f090185113c4228296db546f5e53 (by decide +kernel)) (k 6 8 16 0x6514b9e1b68ef4e4b045257c2833ea3281ef118ceeabe495e33f91f16084d52c26a8eaf65b6e827985b65e9d168bf419fb9f236461b5eb060966361499fdf0049d21447089dfea87c97a72322d95ebb65b2814b0063569f5828039f5e9d21501e23448a54f41e53aae16e120819240fe4e8c1d95e8a298e9e9c8f8b155bd13a053934369a058cf92f4e4645b0d53b2db7413cc2d068149cab7a516f990bb70847f5448e5392cb2e4060a41994c4b5264a4ba38bf17efa39b00b54c66791588d5a464afe2c8a071902d6ba5a095e23bb21241a6cd06e0e51a0ad9747a6794debe5fbcb24cc0f0670857a392c52cdc1fd1c29d33850a116c98284944457a34573e8e05a162368e57a10e568db4998822de9c8f2b (by decide +kernel))) (k 6 8 13 0xd900db569d084e54f760858f7f4df32a7bfa746b9e49167b50b02e120b07a1800a7234c937764029a840583331ae5d5285912a4021e0c567092b978be79aed50ab7eb51b298ae79c000b4db68ed5bd07081ee4c1955f171935a15b9cae59cf77c8975dacc71aa4c302ef6c529e8ae462c39fd67b4280311a84679b0128753d49c207ab35db79f17faedeaecfcae76d9e6794696ec5d5743dda6784d72fd20c6da134737a046e7a9325021e03342b392f73cddef23ed3013c7a936272625813 (by decide +kernel))))))) (s 109 (s 126 (s 91 (s 57 (k 6 7 15 0x5aa5fa902e55bdd6af214c56c16843bd7bd686b68bc6092bfad87e973977761aef3948ad7165b276b5ae56abca8b2abc17a9767799a73a5009953f4de768099139e68d674ff5c245f4b0aff3466cdf8bb6ca971a0cd9ac8b644d3dc6895be32214b051a1ab73b191029b598df359c2f53a91a6e79eeecd99d4dc1adcd6f764ac16aa57b9d0b22eb9d4b3e6cb4eb (by decide +kernel)) (k 6 8 12 0xe6d16d1d7b5a3dc6aa57a8d4ae6f92ac91dc6a5e2c7672b72a0ba2d3996d7c951469d392ef2edcf6c1745b0da5a9591319bc1ea48d5d87545b333da83446a575962c06ed2b3ca9ae48c7a59ed11f99f82d7e5cbd8b29b6d23f9752f562e8bfcd3276a07014d88d54b4afebe5cbf32c4879ed73ed296f4c0bfe58f31be549d86b5ce346b5ce6382ce92b3e629639f0f6b1e7b4ab31c4d4ad46e9ea5134ab4a92d13459ed33d660b3a0e763 (by decide +kernel))) (s 88 (k 6 7 12 0xa5aa493f2d375aea5278d9655b6b8fc795b2cf333dc426efa5c96f94bfceaa0378695134068d10b326da145ad29e3d2f8b39bc7913c567cab5a7f866e0b54ba537279d16e375285ce8dcc52193aea1598d64a8414c4b (by decide +kernel)) (s 98 (k 6 8 13 0x329464be882f9561231e18f052745fade78e9cd5486cacc4192d1ac9508f2a5b0fc76395eab3ca8572a85ab3e5a2fb8d526191e5644ab33f1eafa8d7a5e26716fb33853725abc0e7a9dbcf6dde14fd4791461a44fd5798d6c3b1be7ce2cd4f77e1a7392d9696f9ec82ce6761165549c97eb27fad8e8b05a51f59be742c2b12f524b40967f18b731a605b9ed523debcf5982db9c3c85a24e731a67ce44d0b3dbf7e95374cf1cc2933cb1292c6a5867e98f2199e731399bd2b56669fcc94e5399598f06b772399c46ed30d99e35af8b (by decide +kernel)) (s 100 (k 6 7 13 0x1791a01b65f552e5d724bc89e4cdc62b4d74b1244f1f246b20d4cfa5b26c6b4dc69f334f15172b779909604d46397a0b1069333ac94b8ddc66cf71aef33457f9e8992dc9efe73e6cc304c71bb335a353dfe96bb9e0b (by decide +kernel)) (k 6 8 14 0x8b5418552388a0daaa0f16a67b4f6897a555d13f4aef5182d2ccd452e65442361aaa1c66a538491cd685674e76c4df1b6d3a765160a602988c1733670abe6a36e60a143ab39d7bce511ce8477b7482751a2dd3e5705f6f67f38d268cbbaf6b5525a63598a5a0e96d654b9e7c7fa40b9f785edaa3319ad652ae7988dbe08df1b2b30abb50262d07636552f9415d94ab629ca8c2b59aca15b5759bf483649119244aa67b647353ceeb11b4c9beb27dc8fe36ceece6bd244fc720469532d62e8b44d9d96b3333c6a311b8c168b557349118f25dac9f45a5f6d5235a15faa160be76db6a0461a93050a3b109b9fa7cf95b32c6693ace998d650ad0896f9ec6e3d4d9dc69130a22db3b8d2273ddd980d9ef60eb1182d12f5b1a8c6b (by decide +kernel)))))) (s 108 (s 142 (k 6 8 13 0x42be7ebf2634a85f1671285cad69be7ef129a7ce5755dd75922f8ab4f4e8711b259325d1f850812d427065782d53f4e5c7aed245e68035796922fa32e695d67cf5469b95e9fd669f2f70b9d174301a0dbbeaf2ee01470b950aa3bbe0b8f85b39777cf9d9205d9cf6ded56663bad556f0282e864cc101aace8330d93c4a4603406e7716716b5e9e578ffce771671eb5bd60352f25b3a9e024be1a13 (by decide +kernel)) (k 6 8 12 0x1ca496e257852ab5df29781e866ceb2076a51d686395a2cf28a5e46ff5848d755b3a7836abfe535c06935a9d572a178095926d44270ab94200cdbc298e1496ceb4acd0d6a12946ccc10eab2e6f942131a6d52109895b25084c026b9acad6077c91eabb2e1681e3c41ab5a0d5a41169f3432ad8eda0c0a56b7b733678852d79c814e6729580dc6eae564ce86639105a2a5f4784a2fd2d301a9781e866ce5297e9fc7d644fa75a7230cb8d4e0060d6b93611cb9ea7382cd4a560c5af32b469f06c2e7a4f911f0eabf5aafc9700969b24cf700366b4bac80eb245f566b11d0cc683 (by decide +kernel))) (s 91 (k 6 8 13 0x32debce69566b68b71a012b3da7c3191d560bc175947cea59e416a976ac59f3060f53ed4fbb166306629149578dad56cca2c1660f364b2459e12a0b3e67b4087dcf6c1e55cad23c1316637180df39dfc9e53e7293190f6bf4fa459ea4782c7a7c24699f09102dece55ee54b5260b1f958e2c058e2c7a7898cb9aacd7cbc3cacd25df9200c78b25860a034a62c12839600331bd304152f86c5ea7940982f299c1409973aafa9429ac87c9660853c39ea6688e4b54f5ae4b728abf513d16c301c667680e32d460230a2be52c5824b439a9694d46c115e4cfc783 (by decide +kernel)) (k 6 7 13 0x1a92efc30f6a5c53f1e4ce1266325cde3926005057d102b508e9cf8fc3f0d13452425872e755aa9ed62b2dce4ba345cee631d1ecf1dac16e772531e0cb982d40bd2be29a9d341cd639ccb1cd295d4bc18e547aaade56d8f5538336a9b25a8a3c1ed62a9703cadb199dc643e1ad3 (by decide +kernel))))) (s 121 (s 95 (s 120 (k 6 8 13 0x166b8dc3ed31eebe642a7a50d4932cefba9e43e2c72e7c01586dc5c789e6cb73c16b8f8b0a4ac73be4a7edea905b55d4b5ad18392d92d5d8e0a45ddea5e52dd292b64324c76712cdb8772aaeef5dae569aae24c7aac1ed1d3a8e9560ccb3c5abcc553d2d26970d685fc4637190ccb1caa97086e34a8cf23b15a74e64e5d963b4c1708e75694ad12c44732dc619bef2dd8fa248932dcd2acaa6546b5462c8e39bee39f05f2d4b32f0603 (by decide +kernel)) (s 126 (s 61 (k 6 7 12 0x56d13d58eac5a0df19a9e7c0d2f781d9f45bd717baed3a386e65346b02785aed71b3cd82a576897344594d164f794cb06b9596ec352f06999bc498a35e364c8f15b8d44a685aa4e955ca6a533af3335c069d1a9e1f3325a355bf8cb9e6d125da74a2d76ce65bdd6293a7a371954fc6c3c5cdac5b5b949e6349bb7c8f9508eb88c3829d7aae35d5643 (by decide +kernel)) (k 6 8 15 0x5b4b53bb16734eb8df820757399552d49ce68bf494dc2f87fa7e9a0db0d4291ded4a666570b52d49d0da1a24d8b61b8790ea5676361bd4adf9be28d6166a0b47710d0bbaf143f1c5cecb75df352d29c5ded12481ccd615aa91c9436a972388fc7d96db8b0f6b5523b73cccf7c1e381482cd79dcc3691fafa1a4df6dae5b17797a316934a07a30431aaa769a25e782f9a9725dadbccf79aef3e342767a6af735229e6dccd217881cd67d7be17031a026aaa7de55990f96a6de579a533ad2b (by decide +kernel))) (s 61 (k 6 8 14 0x6644712a68afbf801d664e633225e2deff6689c09d8f3347d334801959834c34813047363c1df359b99115c81bcd1ae54ebe0dc78f0b6509e897992efb78d38b1ea698acdc6d168d1e59ec809a0dabf072a55faa55b19d77109d2e99df334ab2d85c350dd53437126eb982ede356404d93b7b8a666b87fcd1bfca28033cf1783f190cd37c9daacf329dc93cc9041c799d21afc685a653354accd71c1e2e724df8c8ba1a75f92fb44b12f75bad31a06a548a06231cf9e2471c244a1224634cdde74713cc8619f3be6d945ea54b06194e382180d8b (by decide +kernel)) (k 6 8 12 0x6db670c9d2eb0b6ca5305051bf0b75bbf0842544977b2977606be590ef9f16a5b2d9fc31617052563e0cd29cfab19ac56775f3b15d6e342cd416a1f2ae08783d9c8dbe117451bfdb354df7b18130cb77258ae35aa6fbe8c1b0c06d94aed91083440d6a58176cd0ebcb9cae39cab7454b1afcb9c973533dc6b56e6aa590f52c76e1a8939551aaf5e34e0492aa3f2cd68eddae37b2b8cab2180d2b2545478f36e2a3c7437c1862f1beec461151e328dad64a03051bdb86926c3782e5b16f9238245dcf1a62e8b52e4b (by decide +kernel))))) (s 103 (s 77 (k 6 7 12 0x4a5292a40dbb099a0cf1e801b140340f62e0982506eb79f19049ad4f55866be39bf9779f3fb7a0c478acc684e1a1addc16f5eadc68c305c52e6a30cf3701b7cc94075eacca68d31272cf0697316ef5034c1494cb56614a1a817ba538af0b048de692ee1b7c19e74c87434b84703eeb3503c06135cbceac9bd9834ca34df7ca71a0eab (by decide +kernel)) (k 6 8 12 0x4357e64eb920347993a41b0d599947c6eac00fd2607c2055cf53802d668843c5755956a9c057d9e563255e12b34da94c5618907315d0c79a2417330c4e7088c165b8979dbc911f8dcb9da8f8c0ecc2ae86b5b66842ade8ed7e44012d7636673b51a1fd60a9c10235c584e6172ac048818b9af9d38c5f0b2272359b755348e9de2f0a0250091c623aac8b651259cd7c647e1f2a478ab3261cb8ca011ad4f0bbad1a51630431ae2e86b9e2771e21566e9cac8baaccb (by decide +kernel))) (s 91 (s 69 (s 68 (k 6 6 9 0x116ea0f7903c371cb86e18c860a55f6e01dc38dd2d07c93a382384dc561829d60302d53a4ab55c8e3941e1113acd77c3e06393ae2b (by decide +kernel)) (k 6 8 14 0xc5c58ac881207c846ab554aaa2213c0c2982c3765a3c8ba0e173a2d6af01008e1d2cc615f33a91e6d3ccc8f0bccd0d7188ccc3139c2b9e274e2253bb8ec645a53148f21156074f460f33544ee0463d4acd3af15e168dd1e6062d5741e96c926f0e96630a6ace5446054a77b382d9e358cd010dd51f1e178a27c5abcc10c0b85862c1008819a80df2119274b4398c29ad62a8ac3c3b9f453963d0e959252ba771540234daf7e0619562a8216e6a91165bca72dc62d53836198e1d01bab88a97b95131799d18335b8036b1f800b318ed7bd6876e0c76f9cc70cb3550af6581c0165590d66d1e948f9dcf05a95acd4bf4fa2c29e1673416c2e0d890a3cdcb39a3b65845c0b4695acdf5b84d8fc2a2c1689e1db547bd1c18539db87aa016559d603 (by decide +kernel))) (s 85 (k 6 7 11 0x62aae08ae968a701562b45ab395025ae5656e1c0b018cd8587e4dc95ac7c3816073ac544e2a804fdcf52acd170f037418c4f61cf44b1516792a44a9389ba722e618b4ac0614ff2741b40fe7c18acaa0c4e29c0c72afb72f2c580c299cd30143a87cf838ad4b (by decide +kernel)) (k 6 8 14 0x840ec93af8c14a0d599a5368f731ecdc6c207564b31a4d552cb02d54e6de768c6acce6cad31cadb1a97159aa57ee0e58b5215e3943989ac8b5daf7b12b01d3d817eb1633be7a991549b6cfd4d57c6703bca0c520305a632ae569708ba1f958e5c6a15f2b50600c735853058e0a5caeda92ab8a80b3db98aea407359a52b9e559a24e8c7a9093f448be301cb31cab2f86b29525f0e9a73cdb63bdbbc7531baf77227e3d2d48f38af0b04a0862a0f54c16cd41ea9298e515e847e752d068f289147944c5c2a936caedc661200596fa32268a8b2cdebf180ceb (by decide +kernel)))) (k 6 5 10 0x1d57bb013e00cd5ee6353d54096b84526186ea0580c170ea7aed4014eab (by decide +kernel))))) (s 85 (s 115 (k 6 8 14 0x5640e1dd32c7040bd1aed7ae5b5795901a93072ba2d0b96d1aaac36a90b6813e53e62e57e5626e5f8e184b3ef340bd1a574365a85c5254c550bd065b5454f1e737cbe6ab6542ed34fbd0f29bcc56196eb5fada2ca981314aa65965c873d731355394db2277c9d35ce1297e372d587cfb395e8b626a9ce2a589896f963df2079d05287caf364ebce185a82402c0684d2b9aed579835796762019282853d19ad96056090962d685e724796fd41caac36e5565c9a6891d9dd60b9eac8ca6d01e56a5a38a034a62c668835a97dac3772c0614e8663 (by decide +kernel)) (s 119 (k 6 8 12 0xb4e285f99e34a95b5b62fc1b1c155be73adac78becb31da70657adb95f02b3c50ef55ccf18b3b4e5e952b35e3856b1c62b32f1401598c4688dc27395037853ab15158ac294dccb7c9d6562cd699a60f054b2b3bc4681d4aa9696269588d71aa401db850abc43857e0eb377e941e1b4f282c2568aedb19560345102d4b3afc62b179e40a29d98ab0bbc164bc1c0b3ac3686dcac0e7b5d8071ac2988d04d8cac46d9d59f287703e2bc783166494115e7c3b25b9b7b8dbcab036e57ecf0643460e14cc743 (by decide +kernel)) (s 107 (s 137 (k 6 7 14 0x16682bb217cb3056488ce87b40747c50acf6d9e0b68e8452c187302c46f66a8b41b50b56373f4c14f7827f90a507e46e348eb9b0db6dc66db6c9d963b4eb86d0a51cb046b97e56b11b41f82e53954752d58436a6b953d5847422edb2cca97642959b7342cf6d9fb505da91d0829b0e32e3739cf7b53db3cecb29b9ce5b42a9da814f32b61e0e2bb520e7e08bc10a785a3 (by decide +kernel)) (s 145 (k 6 7 10 0x1d9f4d0cbb8717385a36cd93b725456e79ceb72e0056d9839085b84ecc6bc5183d0c54a309d2f756127f1ad7a1a30a6334b88944bd3a2f142be6e082d9023e561d0c16ab05649a17ccb8d2ef24f061cc0b (by decide +kernel)) (s 133 (k 6 7 12 0xb996e4a84bc8af41a745b72a5f745a389dcb526b9c42994d8af4656bb40ebb6af52cd227b04c1e84a4c12179a907a2c5e85e56c4d76ddea3c10482569a96c4fb32c29bfdd8bc1f15a93b5528bd6be284f2b7a77b42bae62b83d168e89966033ca8d641e8e9c2b80e33d5414bcad2b29a17e3ccc55e7555715e815e5d1c5e8b9f052ce87e3 (by decide +kernel)) (k 6 8 15 0x1c68242995b8d11a87e57ca14cbec7a2362fcad0b626f4d2bd2d5eca79d35863fdb20e63b56bccc5ee7e550c9476ed0172c0a56d81c1329b048594ac6c8531ac09b4d9e73119272d5af643a685d6d5aead36a17c20afd384d9acdfa649873f18281fcde78a9548d32387249c66593c8104e5679a311ac76a7a413a1cf63a1f95ab339c2967da997d301383b2c36817b66c4e3325e2846b1704803aee7a93d4e96560952e8788710a4497863281782684f09e9e36c464688d7e95afd93a6c3c62fead958e34bb70bd1a8d96fcc9596e8788d91a130ac7fb8b64e550b54db30e7c985805788e33014ba1f8fb384b91fde365d1841bb6da2aa43ae8421d337da14046b5cf8cab4ae6b (by decide +kernel))))) (s 103 (k 6 8 13 0xe35b6b571bd9d3e559659b04876a283a772ceb6dab4a98be86db5cf5261b5146f6acc798901365c58bd944b467582e9c39bb6269d39eff4251585079bd3f1b40944396c5d6b8cd9ef7c8bf0f0a9cd155205bcd966e5ad7aba1cf650be7844d73a7c19d7134ebcf79da20e8e7e8c15589c7ce80e39605aa4298f3f1a67e88be7a19b1728ae7acd474e14d69f8e470b95f2f36f641b74e89c392d72c0b251bdb20198e5cb3f1ad62cf32dcc0ca27c53a779e628dcb71a896ef7cc94966acb05b836e3964371b7cccd9edc9cf8a1b97a395b15343c5ce8c29c4df3e9d1e6056e7a215a7a71bbed56d72d6b96663 (by decide +kernel)) (k 6 7 12 0x54c083d68011e78db41aee433a6276a2b808eb5da9dec4f2b7cee74a0f00b4a4db6a2cb701b16f4d521b74b83f2faee4711a235cb0ae818f735dc8f6c61b279e68c6a56c80b8a91c6b39ad7e3 (by decide +kernel)))))) (s 77 (k 6 8 14 0x18c5f35c799d53a20faee47c429606be3d468127bc1331aac457af6302f23348264a5de99d78bd3c5b31e7aab5c1e678409eeea400eb3e6cb66f54c5e8a14bdd801795b26580902c14268c09ca65204d974f5b54f20150805c5795bd394cb7028a09a34150ac751a3655e317c115e562cd9327412dc095384e9c3f992cc0a2b74d910be8fc6a973ab166e561494e52b18016a9205340b8becfb9567a009bad02765cf17e83e6561932262b37a78854a853ecc906bee569ea9d3c28ac36e8fc63cf10a75d184d41358ad62e1b6f847ab26b93cb335726af79aa75b41946439486d51b0e569ab106d56665b8d9ae471598d0b (by decide +kernel)) (k 6 8 12 0x1c699d881691d56bb91f07c5be6cf79a620991e7963dcb1196c1ef4ceb555ef05235af6b6791ce996804e59f000b34e2a565da678b4df36a9cecf6e1f31a0278b08a029199cc946c03b20948f9bd36db6ac3b521a258a32a581663a1b8d04d5e47d079739d279ad38ca77b3f0229174a1d1d53bd5715d0ed30b6af9e12ec06ab7abecb35abc280a05d8db6e2c00b3e6c4dc692d9e1a9f390b4f1c00b673e66568034e87cc09c57437a7d95be338484566f903db6d511c6b32ddf3bb0e2b5a7e342cd202b8db6336581307940b3adb27454a405d875959a9d20fb502ee66bd587aa8160362e32218f34ef7458bb4e5715a967cd2b (by decide +kernel))))))))) (s 108 (s 75 (s 101 (s 82 (k 6 8 14 0x1cd55ba5c8b9375563d57c32da6055a96b3dbe09bed20d43a56aac743f06960be272c7aae48ab85af55afb47b770ab61d17c305be2a9139db89dae8b488bce7cb63f0f4743d4e03db8bb4cc77bd7275b95a0e13db14d3ba3348f6e0ce9e854a8d17f25422ed5b9312c55abb5301db241af8ebb46fe3c06a3a6e4d4b1e068d52e71ad08311a6d25ba72260b0dfcb45b0dd56e9755be32264cd36c061c7aae94c6c02e37256956061f0d93e73622b0f8ec4d7686d810c6e6c140b392deb (by decide +kernel)) (k 6 8 15 0x3335dd09eadb8276f3392daa45f27d51d37da09aa4977451f0fd52b92f1e59aadbaf24a7f526775f97636494fea27b972664b556bd64dd39aaf1dc8a7466c35db7593648e982f1e4fba84badbad9993374a373ae4ce3d56359e52bf27c19117c768975cf969cee9d37789eb37eb92c9996498ab044de4b3a6d5e25ceb96669e2544dae1345d32b5559d341fa4db93762a0aa81d6a05ae1e3e28f2e9f57391ae44c5a855b6f907d38ab8187a43c96744d56da98d8137c9b095a7a61cb3fac537b65bbab8c165be974381856bb5d68913e381913a5f69d3153ae3ce8bc96ab6127475726ab4d989709b239f95c719a45c668937266385123976193315553a18d3ae35b08bdd2748635725cabecc381f0dd3c7e2f1657c741d5623 (by decide +kernel))) (s 109 (s 82 (k 6 8 14 0x3d62680de1a5ecadc662833b96aba764f0dce25a65c89b8a58b8f45c9664f134be42661b42ba205bc5a1391be3d4b804e17d4b9e317ed886490118f86b316b2ae12aaf4ec4662929bb46302d92f7f8e14bb81731136eb86294669153c644c4b64d2c173b5878b519e94a9d2dcbd984b7399b16b7af2c16abfb447d1ac75a5541e8da88998d89ac322e634c605a5629e0ddc520b5d9d2f05e7cb5692f7ae0c3cac16185b5692b767ac30b9b33a2e86a375609e3a902cb982b5e636df7a96a44863cae6b5d13 (by decide +kernel)) (s 97 (k 6 7 11 0xd76f3529a55ce9b5f85badebdd681752774ec6972284950d43cdce6435ce47bad58d02539c11882bc71c4bbdd3856489312fa9d2902a74a85d86ede434c88cc78913a1bad85a92690c6bac9d3aa46a370aba62ba6c34483c761d14715c28290cb9d17996bd736fb59a746bc154ed90cb8e299a9730a8620875cd6b (by decide +kernel)) (s 89 (k 6 8 13 0x3660f75a58aeebf52e6ea5c26f4a4dcc8a4dd4b882a37ead44ddb9824b94904dd6a4f828c56d250293a512e82a37496e7f59b3a49e5af2674974a3371f656685e64e9359f4e38df20dda8f3e71227326763ec8cdb56ac998cd26ea5ed62954c86eb54d51a664c66937c781936e7f594d6bc92dc23ad789bc893826496e21f87a59e4f25cacdaf3b28cd2d4663e48c69cf81a60902ea4e88cbc4d89b77897a4a79e74ff5a133ce94e4c807c28c6ea9f0dfa23c5ed4c902d49fab5373d4f1e12d5810d3267eb77fa97313d46c3d4b5ff4a34b824fa3c977466c9de02786f7e26eba7026a4e768cd8a49be0b9dd745993e4c5fd98a419de8bf2a4893719a97383afa973baf4815aa2f7cf5745e351b33 (by decide +kernel)) (s 91 (k 6 8 14 0x956a45f77a120a925cf816db1ef0227795ad2f8523a015a5cfd48ba932da47a51265c64a0ea368b7abfa9136e6259b3fcade2b416d56eef82426f7023d6ea05d7ba8d39cf0dbaf6b4ad16f176a2d1d345e29c26e95fd6c985de609bbd088214b9f5319b67c2459da9732f0137ae16ef4268d42f1e77b541492e684026336285ce191312d8669c210296ae81d5c6ea8c705cc4f3262905a276ad09b3345d54f32e037aa0f01abdc06893bac99badde80464b76fa4dd66609371d2a1312cd6b5e85e122453cc992ddbe9449b8dd44f05b88934ae94f2c34e1564ce103d13258ad2bc4988ec619de2d0f3b7e886e896b8c49a104b7583c9be2509bab8d2bfafb34a85e0b5507e59ed61a85e32277983c06a0c49e9663 (by decide +kernel)) (k 6 8 12 0xc4be507459974ddf678accb0a89a8aa5d99aad8e958e7905d388d498974527a137499dcf55f591a567921c5c4b7499ef227b97d3e4c134cf0cf2f447ebc7b37ce45f8627a9325b4c25b7789fc3a2e4b326094bccb9301274eb345779ed552a293a23a7178ad6a19e889749b0e0a76dd1d199f8c13c14fea45b2ef056ba72e42debe88c894c8b5d49c560b13508b9f0eeb45bce52913bc56c96e21fc3661d312f0b (by decide +kernel)))))) (s 121 (s 89 (k 6 8 14 0x1895555ead4745d8f15abfbbb6538e3d4dd78ba5d1f928735abe0617876c9176cf56d9a1b177cecb25ebe06b1f4808d7141a5d57432ad57a8d98cb229d7749a337ab8ac1ea5187946367aaf9a8d8b1e64ad5e2b1629d179da17932cf4959ae3aad76a0abf4ba1e57ab3355519d1e890fd664d16fde4cdd2c5d4a30cd8fabae04964ba9a1a2d26ea24b8493146164a458bbdedfad2419ad4eee33262b5b345ba6574999096183351dd749d225ae3508cc4b (by decide +kernel)) (s 91 (s 77 (k 6 8 14 0x1ad8351a725f0a19a0f6c5395aa94e6570385cbd4986f84828b922e60a336299739607e4b9fe649d8cf6a1e392034ee6d965fb4e19f291f2f6a20d936479a3ecb6799a62a31fcbfc785913bdeed316d531da5369b91786bb117a6f65d73cacc7ca44a215a024b3cb874cb3ce4cc16e77d003323d31513a385e24cc1602015416bf31fd304cfa384ce64f2bc182df3ecf1624d165becaf84a3016de5879553548b32af79b25a6cb30149b2c16c500322f3bc81e92d4e125ccc669c281e0db38dde034604deb (by decide +kernel)) (k 6 8 18 0x55aa6a5e9bd228c7e69a5d188b9cde84b5840c3ec5b345e2c8bad3d0a70f14d8ecbbe6a901001b3c1b3e8b7ac54059eb5cad31956978af1fe7c1b65ce4a96b072b82dcae8926697e5ba72b9ae1e6a34c00655d56f58ad121b2d6fc9be2c812cd92d6103132131b96bbf3e8d15069644d2b25af364754cb87a0d08b8305a5580e9715877b6e82b35c2e070dde4cd2e8b9c8bfd2faef82720520d4980a9c81b658301d565598f2b74f51a58e6099a94ad13a94ad318355f0655a37431d52fe64bfc53672017b974fb44703a2e4b (by decide +kernel))) (s 97 (s 77 (k 6 7 12 0x212672231e03409c0dc1e270f00f37f845b29ab26b3edc416bb22604d86e1f45ea5460de9aed714b4e9966f7f036a998db24435cb2a4cb335d4e13bbe313858ae6a74000ad41a519738004c966be0f69aa6441f335dcb9ea6afaeff49114c66a70e8d981de7336bb2e70362991331999af0d5ea5e0f2b (by decide +kernel)) (k 6 8 13 0xd963e045032d962d2f31d278f22e97d964ac4534e8a7b6116caa1eb91e6323ead25f8b45e2a9e89eb917659978a073380d0c9ae1e02299e70f8af4dc5504559f833a6c4e8b049ae1e0229a5795864bb865a8b36bcc047865106e8e8bce29a30362e7b54b0745c978b66062adcef34524c5a30495867590c88a2e48c8880db9b13ccc308e085437967a992326a80db99b325d3dd6a9304c8dce5914c94e927d64e803351ae6a74cc9b53a4eeda2d49d392d53adca6a572b6d945e17158f3 (by decide +kernel))) (k 6 8 14 0x18b70ef407fae498ca6e9ceb82c36a2095aa4505cc4b05648ad95a0361a012faa0681d8e80475592917b215b15e2879aa996cb95e259bb2e000ca9dc8f71e566a01462586d938247bd8d2680c331493b2d8ccb04e6c8f2b5dbd7d9117bef94979502433031e7e345aa72573e47db64ee7f8d86c9d19e0cbc480ddaf952364b3136c0d828fab12f0b74b9c96a8eaf6be67a9c39739ebec8c5f72a0c9ab9625a4d8acee09c3f69f10f34ad3335d5704d7c53047bda73923d99802a639a6e5f11969371221398911d58968cd745c167f4bab2263b4af47af12f062b99122a13b53956a4563cf2baad0b (by decide +kernel))))) (s 125 (k 6 8 13 0xeb48f6702e65f126f1435258a99f05e461f2b8c13b38ed2ae2d133f0fd52ae4795ad3c6ceeb78bba6f36094b344ac81376cde4c9e8f730402e0991d689f55a5762714c499f57b531ae069d71db0592fb733b53238d55e3b62bb706ad89799354db7c2e2b42d76c046ed4016ddd78bd776cb1723bc98de9adceb992cd7a7ef5511d76e765f26a9d344191a6733a7b9ea51b532541b34aae098ad07efb365bbd73d4b7746f87d66e13b5d34d4688cc4556a9c2ce8d4ed9c578a93739825bbd7349b87b2cd4d6b358cd7a8e9f97040ca11ab5aed6b235da9d5f49501574f5689abe16b368fc3ce980252582704a74e2b6cb801a97cf1257533a714c8635d13 (by decide +kernel)) (s 89 (k 6 8 13 0x1f38c9f47977ece371acf6d0c76ad604c769295e6cda9d7bada2ec109f26aa862ce1217a25c709b04cdf38798d0ac56c97d5be6e6be45985684e0692d71e2804be9f5455ce72b3cfdf25d0cc64af9c0e3d592e142709ead469e70fb2f95812868a6dfeb45faf39826b4c36866344e9ee10e6a87eaeab2a78bd93243a5b884a1eebb9a25e0bb5e43102c998281e6a83d198e134903f5283de709318baa50e35e0ca9d268e4a044ce17462cc4b0ce3048f6d17c9bbccbe0998e15a842b35238d66a4c12870f0aeac19953868bd2ccd41a4d21ad70a88bfab048561933d8266356592f506413d577953d18671bbe2b0af9247952054c99c970936e2b5461e158a9e4bead1204d3c293312c599f3 (by decide +kernel)) (s 85 (k 6 8 15 0xcaca259f33255ccf253a757b902e27b6656f56644595791c56e942e21d5d4681995791aed7af1420554213ab523e615ca908a23ecb324702609721f2eee404630b1302635833958a958a2a723a2cb217baff2c0cd12f55b2d9c0213050b857992e5d09ebc000a1e4213d1833ecb5eeb346248c802a08659908ac12a58b2c42615c317c223d19f315a8a90ae1615cad2a49f46858ad6bde6f579a1370a066f5839c1206ec9ca6672c021c0dc3b56f5d0cc65b48f8bd54a81b589a170a4df26de65884c2b4611064f467cde69051a35aac06214d8adaf54801ae86f58b3 (by decide +kernel)) (s 97 (s 131 (k 6 6 10 0x272fb3c1254dd607872da04d73d350234105aec58632b47a82a822597a7089ea9996b91195d960a176cc204f1bca0c484588d86d0ca9833 (by decide +kernel)) (k 6 8 14 0x550e04040f45b03256af072e615c255c944965ea91fb5a2872db042db80cfb2c66d9ec351d5715b0d04f700854c8e35b6545a7e0809082ec4104c2becdad026d9acbb2ab19aec51daa1e8f0ace6d9f2ca98d6a35d507873da6761a54d2b79a04756e3575e872a745d0c19928d39c2a81656865c2d3e256a5687c627958ae3431a12cb340b3078ac59c8d53c2a4e46c2d42cde9093ab13ff245845912da3d14665ee54f4df2b3da5933f2a2b0af73954331c2c095b2cc8f068f33d8b3db83f9a5658b09b34027435cd57da9aad90044832cc974260cebbb87a6d13d28e803d54afaa8451f64284645cb31ae169eda2f07f4deb3446424c594d5225e2579bab151c00274985b847433ed9c2c0960575371ffd48322e2b2a723 (by decide +kernel))) (k 6 6 11 0x97a6b71abc1762093d0a95daa0cfc2de6933255daa0cfc2f472343c32f4ce5511469b270f8e533bd930ef4ef3bc2a689eaf8f5066c9e0f2b066c96a03d93e5bd743 (by decide +kernel))))))))) (s 69 (s 97 (s 131 (k 6 8 15 0xb6c242d3634b94da07e1f65ab04e843f2c26a50405e24e978217f511a8d72073a12a2033a70d7303aad5264e3f11174dad36a5701a84e5492441a21c53100301ac42a43a1046d764e9dbefc9eab2dd3e29b5a8fca1f1d581dbec46885f47ba213c6a854809f06c5f81bc2ce9a2638874e2ad2a21e6509e35da29a268e8508308576c4603f1de40fd93e1d1ab6c81c6a2bc10e9c38ad51000f809d30513c1381b260367c62bc5a2e5c06d93a6439a68a1f8fd94e1f04bb56eb50f4742433411c0e2906ed32d7ae038ae8376a2b99a9407a183b42321b8d57535515d004298f0305094019c173371aad1abc33c0c9f1639a3880ae120b5f6b3502e7dccfe98668a0c73478a1aa1c465580c0b (by decide +kernel)) (s 115 (k 6 8 12 0x564481321acd54bd89511c28d44d82734258359da70404c5856937a975c1b0d985d286ea00facd8b318cd9ae54936cfba66a25e0f86a370ba9eaa47fd2cfbaa81e55a6d2ae624eaa05a56cac91ffa77eaf6fb2be06b882c1896cb97f2bc08c455ef2012820c70c976e3012083e63fd62c185743648ede114ca6cde4a04cf9caa0028551aa3b4db654356bc5c8d43782ca9dab25983b786ec01c37ecc9e744a756c9764500ea3c18ed84bbc235c1009a8d1be1612832e605f89cac367f0f0774e8b (by decide +kernel)) (s 107 (k 6 8 15 0x1a993f1221466b17dd70af54e86a552f3511c8c060b540dc382d64cd3eacebc9eeb4c8b6a97329a7e1476a0b8732f6b8ad5231912a58881a9581e874b9982c4945666b80d93b5d164bb4c94bc400dc64305b27a9ed68f3a7a98adaeb220154b1be66cf9a737c25ce8bfcc295887180e94e97b406b91182c5e0a5cf33d434da8260993e43ad51c2c26bac893c67f946f59dad27d534d72b99a623da7bb6e943c64a22c6d06c01ded4ea2106e30ae06c96a11d5586d4c96a7a586d5d59a4cb7144a7c48178bc46d70aa97721c223a1b342e30c14080b0d973582973a2d928a0dc60385ce2192618e030ac0b (by decide +kernel)) (s 91 (k 6 8 14 0x1d578602f70035245cc01c0b550390cd68314e8f49b7fb3ce0efa69206b770abaf03b1b25f08042c718b2e60b8781e29f5374d1f9dc14ee5dd3681e29aed5e755c2840a0005b13e5d2840e959ad4381c2b0a8b1c908a096d94077c2b1774c89a2278e53bf9c729ddc615ced2bc4e03c1e35df062dc5a9ceb2c585739622ac5a8dd1355d76f130763e76c539a75963d369560580cc7c387181a94eeb10392177da718055a011a2d13f70129de29e5eeb874fba82f0b12fd526897d5d16a57109370b41046262a430f8625e22b2832a7a9f022d241ce95d6709b0d4191375ad4cbf95ec4c3489b17b5862f33180e1696d8276b0413d6847989bad62e8bb3152a688207b1e098998cabace907203552be2baca2b4e06bcc124a7701ac5a53a2c5658204985723 (by decide +kernel)) (k 6 7 15 0x6b0554023bf1266e92bd43afccd727a5b9fb935a62ac4727e4564787f0e399815baf1b6122b54e8fc3d022dacd078a2d36266246e48db1b78be1fd35260b502e087c7b97b53bd4bb64efa3e5b8d6f36bba4d49ac4d0bccc1f098b8e723063ba4dc3d0b06080b409c20e72e08f0d3e2f8644e162f85b1a44c2b722a44f9da179aed774f8b8763 (by decide +kernel)))))) (s 89 (s 115 (k 6 8 14 0x856600a382a1375ad7bb014afa381625c305f42d28d4161b4502dd4084f5e699b5f6751135e5941d0cf995384c2a121629d970ab9f3e4926817f5dad93ec6c35cf2db28a6ccca6f530097c3f5d12b836efafd8def6a8acd97376203e72b2b6299a71b90405cd874976fa9d4f8f52e32ee8366639f292d1b7ffe1a366981e09a805af33acb3c9519664bf5c2e12058a51cea0088f6038ae599289ba0980375b385684fc68ede186d12ea209896335b8a34c9d2c1694d5faf2db24c13c2a1d2fac49d249827fd425c600302f12840ac7ebc51ff86d02e5b5c88bda60392e8663 (by decide +kernel)) (s 121 (s 91 (k 6 8 15 0x50d92c00763b645539b8c181349bf6b8ab8c0a103d57c91a2092fa9f0d03b1fcf74f92103b8e8b848aab45c250dee6c7038170b081d5e1c1c964bb9ca712baa469ed70709d29cdc69b58ba71801c0bb2c176ba301619e5f498ab0708dc8bc485695f57c88c35aac698e6cfaa49ba5ec80761816c920dc6abc814af73c275749b35c89e06181c9925d8d36dbffcbce6ea69acd71a312b9a8d349b494e6bde14dba006c302c4b64a776157828cc16afda6592cf91666baada78cd26f9126e9e241494e69824229aa95c7234d39b8f17385f8a25f67eb81b65146380c0bb9a59c660a07c6793ec8280c0b0669c9663 (by decide +kernel)) (k 6 6 13 0x548d003bc8ba93f84bffc99e936b982044b5475534e5916ada4064444f598648fb2c9599d7b812c1220aa3304b9c5b866c934eab35d5c231c0605d8d0f (by decide +kernel))) (s 107 (k 6 8 14 0x207f93e66a1410ace654d54bf3bcd74394aac2953cee65dad53cd02f3809cef35b0e4b06142b4efab470cc9f35b0e16cd020798ccbb2c866b9df7254c14a95ffa1f2d92de6ad02c2860993ca9c266bb2d060e9d081325c0d9ac6b4c81d0eb943cb381ca0712255a7b9dac8704e550fa009ea92ed62f93e126b9ce8704068e0598dab4ced624c93348e199a45789bad3f8e4b51c0d23d9d29002b17daf641a32eb2e3e515d35c76c172792af20b13b524c381d775c54d82d07a301f261963688ed44ce1303193eb245c8fa4cc809218e3a4ebb7758aa1f4b04ec8a3da679967e7f3bce1bd82194dd3d881ae4c97483f1aed81a5c21917a4b26cb90e6b50e30aceb (by decide +kernel)) (k 6 7 14 0x1b64f95b18242ace75ae40fd14aa7667550ae74efb5ec8e9da25b26e58968b8a4463d1c0b0186d4505a838201e142ba1c0c551b8e4060beb60615ed7e42806e9c0605d8c5406b7f15c75a24cc80e5822a0347142b04ec63ce140ecc2db14c50325f3e3094079e6b6182ae58a066b40765ad6858ed04cf22c540a86b7c73 (by decide +kernel))))) (s 101 (s 91 (k 6 8 13 0x2cd73c223840f5a13f16cbc74af09108ed7d225e9ee0440f0b5dbf5eb0ade3922fc3f511f8e063340f824ee79f1baacd4a6e3840f707941a3607e311c8c2b0503c96bde3592d9cc175a31b56a9e48174b8348bb5218bde29f8f86490be0f3cb0c0f49be74afc391933b51088d6f782d22ec76ae1d1c2942c5be06f931e6d862ae908fab358be0d27e3226b362945a4d71081705d27242c1606b3619f8d2b49b64e1f2308dea9146ff188f87ebe763c1201562f2b14c2d0184a7eae78382de3b0d008e4603 (by decide +kernel)) (k 6 8 14 0x296442277513b9687a88553be50e0788f8b49af48344603aac140816ac15ae1fa91791f1e4cc160836913467374e85a67c5648bf1e2922f4580dab408b6bb79209c786bd040e54163cd79cf8dcb7a1ced713c8bf166b17c07be8be180d1600de18ad15b55b40094074d101dcd92ec044540fc983a7302c04f0e69fa5ab8883a041b15b8f72b5c14a517e305a0cc5e0f05c8f0b478899848f1130541710433b302be3c2e462b20eb91fc16ed634159388d1e3d94400c99f0c8b (by decide +kernel))) (s 121 (s 91 (s 137 (k 6 8 14 0x528ad65119ae1211399079b4aa484e06af3ae68a285cc89cc860c4b4528e929a94d9447b4ef29dd0bd2993263288f07a57e04a7e31cb172ee8a0c0b4c95277c521b8c2b1513f67b22cfb2bcfb9b5294970e0d5a46665df2d44cc55a8556bafc2304a902504004c04e62ce120b5b538c8b2cc336bce7c9e972cf971cf8c89de5a8c3c8b29444d1982d7f44755a3232ca2dc5c47ed32cf9392e1324f2ec7b1724d718b4bc6689734f0911034a4e52bc539a6c929a036a8a4cb351a06d46c1b136181603 (by decide +kernel)) (s 131 (k 6 7 10 0x24d44090fe5cacd1b9aed5e649a225f86d2222fe32c92fcb245fc7f5c0d2c9131da59227e32ca33b1b0eb2072619056f9c46ccc168f86e158495d14abce6a15ce7cee30b4acb363c23047034db0705d38bbc0bc2e69b5e6dbeedfb8cf15cf03cd361a20a208b61bc5a0eab (by decide +kernel)) (s 143 (k 6 8 15 0x35e928894e25710458ed9a154ac9e2128392afc6e07205ba7ce036bbfe7709cc06c53a4a778a01625af30688a84aefe2cf4d8864beb2c89f450e939201d76c73443946bb7e5a66bbe87b50d74cf110846942263fd03c2d7b1392fc60f9e0c9734e924c13e924cfad3245cd24580c0b61b652bcb1b315a4d23d2bc0daed240390db315cb2cb59b144aed98ae93245ce58bce15a977cad9da9ce48b9cb11f38100d86082c3440e439241d578358b1203088f4a6a915fcd711822093657f3c9703 (by decide +kernel)) (s 161 (k 6 8 17 0x934148b6c94d810ce94682a94f39d162b87a005c660b8df3f7e9660d314a108cb2bc8094fce391cb1f1b9176329a84594a765a4d6159b0f862012c89c0d4af03528440c5459d24008054af2de0273866d9b095cb32c4ee40699734466d9304a76b6696485b4d6af2c5e714f12ee83aacb300a6f972ce375efe36ccd34a6b3488598cd4ae0229c8cb24b81a522ec721961c5ebb1f93a54ae2e2c7bc173c5bb5117e392ca6c3729a3340714cb839e49938446c92670967470c01b0c0b (by decide +kernel)) (k 6 8 15 0x366c683532004a1731cda40777f8a6b3516e9c5f7f3ea441406bdc58d494b1acd03a0c2926ca53110322c54034db4916332107fa4db8425a6d4db24c85a62980e6b95acc1ce317982881db15ceb8600fcb4dbe4c2a93992e9dc59a4d863005ae3484603354aed91a4b395702006bceabe494daaec4095a2c454ac0725bd7abf4534774960b6ca122179e8cae03040fcaee93bf2bf8c723ba47459ac281fa9d9423b6d32f0efd194d3bf4f8581daa54f229f26d64b7de9f480e85f8fd33901c8d2b451da3411a742c16cfcae599b29c6167d1694fb3076ae9200469e936565f610ceb2341185af322c56a203b4dc6aa32a57bbf90c8f69340f85299e5c0d3a2e1f488c68cac2b361e821894f4b49a84db3492ee9dc18a6e4ee6c335e625913 (by decide +kernel)))))) (k 6 7 11 0xaa0b135b86301d29ad6a2f33399334806ef54f7be58f240b1c56a82e68a0eabe2dc9d644b8f04aba2302cd5eee3ea12d151d391391917f91ee540375b80df1a56799afe206acd0678fab12c18af14e9eadc626408c8bc2d162f0344f6345b67719cd47afc1d9c881913ad7c5ee7aab2e3840f159a60980f3507347188c8baad0b (by decide +kernel))) (s 109 (s 91 (k 6 8 13 0x22f7f1f0b6773e8a97cef4b495933fbd16e1c9b81f8bd755a35913c96ccc1406c2d8c09a2d9c59b9e0b552ec11a8db3d801655e1d6b46950281e20098281e224859bd65340f6a1da87d182d90edb9db2459bd68b0dfd244fcee16b4ac074a854b50acb01b0abcceb54b240b14c5216973c6e0bdf65913c7fcc06d2f53850382d463a1704d5e3ce7ca7942f158f05af2949ba1080d35482af00b29a24c4604c14a6f97548a24e26b1c15e60a5cc0b16625c3dddab16a83c9bfd63362f2177a2d7a1344820e92a7d2500b36a719ab6696bf64ce14c99249b99152434175c1625bae003e14898ad71dc1175e3356be14476319a8315090b6c8809382feb0ae94800df1a3a59a68a2fa18444bd15cf92e0b450f04c2d4b8036b330f060b07af302c0663 (by decide +kernel)) (k 6 7 15 0xd97cdde214e0b6084fa5aa5e6cc91aa6352f59d531f872e72675af0b4429cfe4ad74b997065c5e0b898d6bb1ed6b4c16967fc8bc3c8861be7ceb4c9416a42f0b05b7791e8fc5bbd8f8a43b57ac998a56baaf8bf482d45b94c16b976ac34968b38aec6b4d95cf073b9134afc6c1079ca6522cdeba5b07e712fecb2bd302745f254b853d030525cd10b62bb198e4b (by decide +kernel))) (s 85 (s 115 (k 6 7 9 0x14dac80f4e65fc6a13074e5c950084e8b2da359c0262a5564a9f8e86592ae5b7cf9cfb27df7bb29530265b5e973a93267cd2b9ac10608999a40fa010ad0982b5036a0d0905d96aa4fdf05f578a0abce080f0ce8663 (by decide +kernel)) (s 103 (k 6 7 11 0x256562b44fb824fbc802735c2a3178cd02ef34fba5615c0ceb7572228be4e2cce68d066e84e7362b51f8dd27440278beabccf9e4e591279e4f2cd16e3208e69d78e07858a89c16b9e94270af9489158be0f0778b1cb84ef4ac0743 (by decide +kernel)) (s 107 (k 6 8 13 0xb9aa3cd018a7c4d06b99b6464054fa190f46e0d6045b1704b080d40272361b29aa5a10da952a9afdc2db2c8e358f3057519aa5d530009b3f06fde028705d25845e088e85a80a019a001cf0dd813a4e207a1917230cd52081d1c2a102bc54f014341d25081549267089c66c113301436acc65354fe55e51c06eb5ab648ab53158a53d79b5256335c81da9937785579b5633026b94be93a75e6c34077923b57e4d1536a96f304e9e02f315e9adcb19d1ab45cce8f279cd1456ef6bc6a02734e93405579ae7cb1ba06afc60b4123475f422d0e0804fb35942435580cc88aa91ace9a2dad325510da899f2400d451a4999d1a9b1382ceb (by decide +kernel)) (k 6 7 12 0x4abcd91fd705ae5dae9c6ac76945b38b3041b3a53978e96ef25f35836783634a4553e9499a53978cef6268937b3d54069a37bcd1a866f358e77e8c062ced7041cd24dc544601ab31d0deb (by decide +kernel))))) (k 6 8 14 0x3271b8d7d08b73f4adb3a2a804c571bc3340b3b5c3f42064c51eb016dfef9cbbdf8d36e15ae8c5983329b005bd1d6986dc3c16d539f15f5e0b70f05abdf03274664c2b09a0b59bf16b4466a0556e3054769c149dd2200b01b3481b94c09c2967f49162e07e8d2bb5659670b5140e7aae16c8e065351587800b1677b468bb4462b87a02270d975da34f07e3a1a166a438b8d702f6a874ad126433d234d078e8eb44713a73501a568a1c99e33267ce532921d1e1826887cf0816e2924cfa12fa056e0f4a0beae9307a53140f01c330666345b5ba4af017e17544b457c0aade95e16f9ebccaabe2d0f34a287a8c54d72ba370a7511a17b582dd583dc4af8ec60b6ceb5e17291a1543d88535a9e9c17b182dabd6be2d698f3 (by decide +kernel)))))))) (s 63 (s 89 (s 121 (s 67 (k 6 6 10 0x70d63e913086de2bd0479913049073edf3352803466bb50889a1ac722c060b018fe10db93392e72842653f78951a728755aaf5198641b0543d2980c0b (by decide +kernel)) (k 6 8 15 0x2129cc4a93823e8be289a6ded9c7a248f4abde958784d93644a15e3446645a8cd48fa3f0fda3546e47fa759a8e070b0bb59ad9156ed2eb55a438b51d169659dcee4936058e4823384a579352f9c927dce0593751294d19f1689dbef295cae0a39162dc2113d26ab4788119a2f571bf982aec2ddc9366cf16994384c8b92c7691d56a3e8a60ab6c302d4b55aab5f26cbe685dad2bd488b51d0d8532f13dcc24d18d92c769b7be743725160359b47c50aeb49a2b5e99662984c07491c80ee9462b688640064e4a2d548e8066a03278ac772e62bbac74180c0bdc8ad32273a4d24b98031b2ce020c2709b73147bae4b0503a8d21654e6492d930108641a6c9ea4041ad5cd998608129a33facc6e25cb0ca511b811b785a2113e2c4b (by decide +kernel))) (s 109 (k 6 8 12 0x1240cbfdf39abc8f39d1f484f8b3ce9c08cbe278b4e84e1508e312e52d7b26efe4f26ebd23190f6b5573aacd016aae702ae60b4c3d7e2e4a33ba72f92334b9e742ed9e26eb4eab17a17c9d2ba8bf8b36679fbc162f423248fcb58f15dd7e3354235e6cd6b51aa970e95555d925a5356aac7059af1d1b6c6197302e8ec903e8b55dbef3e7a27095c2dc6ad6b6498db64163b4d88394d16d2ad1d0f258ed49b8cc48d805b0f4603 (by decide +kernel)) (s 125 (k 6 6 12 0x3a62fb6fe487a370db6389694477a0d73d141ed9e17d95bd56384cdab3c89e4b55c5a571adf6ad7e6c767ca497f3e4dd76f50e38266343d554eb4c860b48137b5d1ad21e03 (by decide +kernel)) (s 107 (k 6 8 15 0xb92bc9347dbd40032d73bce11a8579ab4836a7cf96d41a42ff34307ef857af0a65ed70a67a8ed9953c76f250005c289f44ff2344a2ba6689744f1250005a179cc54829db247daff2e783c351d61b500b01db39ac540b19a6fb6f8840799ea7da8ae169408c64cf141098f46bb4c94fb9be00e1bcb57921654d6b4c9571ac173a5f8b70b6b85cf2cc93156cd1c2e7a2ff9a1c0c66a1f08ad6180c0b9aecb99a27ca517e92b0183608fe4b900d924c439af115c51f5da8705f2d1dd62a6b3443c2fc78a33dac14651056c503a3b278eb7c3c6865a8ceb (by decide +kernel)) (k 6 7 11 0x1c96ae6dc168cd51af379be70392c572cc7207a38166931a25e27eb79a44825c9176231d0603d1e244816a8f0f8498d5ee5c03c4d03b0d47a385dbe87030546e54e8901d96837eb72a3bca1cdba2d970a5580ca9aa54fb58aed61a0fae15000e6b5ad524436ff5b4635abe1e6370f4670751cafe506d4b5c73 (by decide +kernel)))))) (s 97 (s 82 (s 121 (k 6 6 11 0xd0651f234c152268ba1aab11e68edc1956f3769e289ccf25c2f342ade9916891cd50c8ea4b7245b13ecc911e44da68fe1e76cd669109267079989adc13c6ceb25554b663cf8b (by decide +kernel)) (k 6 8 14 0x4cc9e55c1ba2247cc798b5009ed94035f90fb501f322d94187c1e0d6e32db0b13938a9acd2584046047cda69575e2521bd2e08a28c19b4db6e4993db0f98f3853ef0b3795146a8c19973aee95796f889cf9c30c504b35833b5ad5edba571e635d169b66a0855cc49daab347c124e6b379f381ca828d3576b791acb8ecd36d1f24d3416e0e6b41833253e19dc9a922827a922054bcf9cd605b4d6e6668f4a63cc2bb4c0d83909ad2fc7130311cad33a6d23b09ac0b65ac4acf9051d6fb6f695e648313cad43c90e816c974035342ad2b2a62b35caf31c8e123e898be0c586f659887fba8d410cca9833a54bcc6072743 (by decide +kernel))) (s 79 (k 6 6 11 0x344fd513d3335ead085ce14a5e65ab2a7235cb93a4c900d32e25d2917092be92d789783e186748aa48891aae54af4afc723d47894aed5c723ce9c73b5958ae36f2c1057258f3 (by decide +kernel)) (s 83 (k 6 8 14 0x66972dbc1c08d4d2651591cb6cd40cb6a1fcad805d5315b3c546b8115382e546b9576ad72bb60f0adebeac7236b1713dd5333cae35da6804a4e1589d265659eac179a40d79c317d08e1afd0140d8185694cd70f8da343a6d595344c835e58e9c64d1e6b8c86fb42a69032da33589a53ec8ae16d5f646ba511967aa35d1c2e06bce9280292bd2bb31cdb33a735c8ef30785f0d1ecb870764e804bcf16e0b642ba8138858668362754cd4d70b3a61cd4c6d5cd66a152735acfcab13e9b8ddc20c0aa9c2dc6a501a6add6b3f79d626d404bce55723415c1654c19dff5ebee68fea6448da0a4a5cccb627cb7063980036d7b8c91d240b25bfcbb4c70ac4ef76f4e536cd79ced427299394ca769db1c63b60f25f739ddeb98d47294afa5f1488ddec98d0e9b57c3 (by decide +kernel)) (s 85 (k 6 6 11 0x9446e57904fb54e210b1ef222b1543d4e2a87a9711c73c506fc37db07479528440d132cd0b5da848233a67060cc2b44e69cd09dbd0a8a5cb6fd2d9c8f16560f2a60ce8b (by decide +kernel)) (k 6 8 15 0xac2af12865a204cb40bb9af1966f4a775d1f89f71e1cd1aec749b2f135ce9cd76f773a38467134abb92ebb109571bc198960994c70e9854e4a9ce64bb62b8757a99674d96954a8f30aec77b4eba834992922b3c897a49d2470256432ed3a6615c738097036dbe27cc06db20f29966ca5c961f30632f096efb60665af394a89aea436112547bdb393831298e6ef150ae76dd35780a304947dc7c34ab69257211483d60674dab55b77e95264e0c0adf68f75dba56c919f01874e0ba2f0b9ce575db0008ab5e5660e2abcd4b5593e283382f528c72e89be03394d33c4a5e9a565b66869a17157ae97b8dab9cce6471ddd52b65da4de7545da4c15689061534a743 (by decide +kernel)))))) (s 101 (k 6 8 14 0x32b910855cf43d4fe9a632b962392c36d29535bc7255e46e4a1aad31a77b2d162912f0b457a6c9df034120544ed5c96cb073551e9e99904ce144a3707aaf8ba581ab0795a27d1c8e86a95a2357b93657a89af477a0d91c0f0bd5fbe002a0d12b42f81c8e8773b4ad06b5ef40ae7fd715b20db27f8c898ad90f342ee6910d9074cd11178f0f919a82d02d2bb64a6cde8b54c2b81c9e86c4c56c9c88b3271513b5725fe456fd74b3941c011ce5af8015d0cc6936e8b827a0d64b2a5e74c4b354a3511715a6506e9683dcd7795b23920db44f425e278b351045c0f53070bd36cb76e41c2fdaf1cada3e0e1780d93ed7a5fd50d732b5098b89c958fe391d28d28f4b25fd6cbc5a5ba53bba6eb653678020ad9237c8c2c4b267c3 (by decide +kernel)) (s 109 (k 6 8 13 0x7a952aab2d5c30b34891ae9e158c569e74d2f05a25e160a67e73ce6ab7d9cc7b5ad37ca5f55c5dae9e2800f26b92020fa2e547b96d9afc7137ea2fa2ec8578f39f6416a9fab044217d1de44f06e85c2b31a6626f558ef2f780c1eaa2327c392d92b7edfd9e3d1b1a5b5b33d4be58eccce7e7bcf9d6fe192d2aeb495fd759e2aaf144ad74ab7e73f3e258fbc2bc14b9ad70c96e9cd4e886d58b9ffbd51998cd7eadcd6b4ac07d913f6416f568b872d136324ed2a125e55ff1e9615f661988908bff59ac288ec6ea87d2f6bc54f93e133589f1ed6334d486c1008ff20595f7923b029ba3f994dd10cdcba542fb529d2f47e61b8169580cc743 (by decide +kernel)) (s 85 (s 121 (k 6 8 15 0x81a8b6f989bd60038a40e6cdd68add3c104ba1b635e74a001ce6636c89f0fd653752c4ca6bd663706036c89ff579ce3900cc664d3681e290192c765b0bcef28cd3056a10bce068b6dc4f9cbcc1f798aef752cd2d5b4dfaf6dc55cb5e7d4cd3237ba93522d8862f362645f2d63ef703bed5e6d54be7fa05b54b669c0695f251407459130db0744d5749be73639603c1d289f95398aa020dc19a51f5268ec06336035fcbdc4615ee403ce669fab5b342bc0754cc743 (by decide +kernel)) (k 6 7 12 0xb6c2dce6d993a5e8a25e3627cb702e50979e76260cc162fa7aa5a3d7abe292808ffae5abe144b4ce71173934c0695f658bb52270e658b0a130afb3a301f8c19aa488b4f3a17358a82daae57ceb4c79ea8f16bb2b5411a66b80c3681f940213d1e2e24ab8961592df3d57d02d8615e54c483ba3f9dac3372c0743066bb5284f5da3f94e21cff1c0aa5a4ad041688dcba1a1663 (by decide +kernel))) (k 6 8 16 0xabe7afaac122fe74bcc8cb024680e97cfa3409e6c3380032bdb3221a5355e785c1fa9cd645b660e8b4b85c8a50bf0a07e3d541b85b5fa58ad1a20526afadf69569cc093d5365c3d99d95f705b5db8ad9547da4b976df3f3e168350675bedf3e1f3580c8982db5a55f24040b2d6b95a03544ffe7019dea855eaf8d5d2fea720357980e6b31d0f86f374f4dc0e978f0d274b4dd357ad1b30b629c6d90ad958b997d1bcdd04cd2bcce8aa9491026b13c2fc64ac5e52e7a57f1ad0d48bd8aac79a2ad2a9d478e786dd1994a64e15e1729b2d340da24c79f962f34e7ba6c7232666342e19c9d3650223fb931305a4ae780cc73922ef348989aedf93cc829730134cd8f35cf0da194a644fc785f0c4b (by decide +kernel))))))) (s 78 (s 57 (s 101 (k 6 7 14 0x2d3011ba9749aa5ccb458187b0058075b968e1ed9daee42274df1221cb12ce69cd13ddb715363cdb674ccaba979d2d2598aba959d1198815ead498ae1ebb466e1f033ac40af5ea42186e5c96878ae1eeae5c4ba5a3364fe434c149d651821cb521504b53c2f214b0c6979c96b4df6b9257c3c54170b01c9e8b19a33646b524bb5768d6e9b651793b5342d1ba6d2671dd24c91856008b (by decide +kernel)) (s 89 (k 6 8 14 0x4dbc7cac94af176c5a789bac5c60347ff6c8ad681387bd7ba5aa2ed24b58684268aa5d68d9c259b80d52eb46ce2be2dc998d2ee07ca5ab752e18949138ac96b9f6c9bc575b91fccb15bd52b14df6c56a4c79a6d1bc0866b560370f9665365959bbc09865cd1c4d322e61e6357b971f6c9e943461e8e0675faddcc2d63de6832d0c71590c141f2c6a29ad685e4d638673bcdec793c1344c868b27f5e196c97343c4b1668b01b243b662b569aba593c596c24906a064686342ccbd5839a9917723ee66a0785ea91e19e217dd065c85759a3393dd25b7599965370f2164f46759f385766345baa4d03b0f925dec9810f46a346b5da5933c531db14426b5833 (by decide +kernel)) (s 95 (k 6 7 12 0x4cea4b25455c6b36cd7235a955be8f1e744e5414690bf48b36a44f92a3cd0f1632d6afab6543f1f202136ea43d487986dba13b03e3d0b3d1c96c9ee297658ee585c5d7f250f2dbd5f4d5c9e793a616a4e2bc6290f71d2d1609c3f891a2f3242aac6b5b93 (by decide +kernel)) (s 97 (k 6 8 12 0x19399cc9535ef159f7aca172b578f743e962f3e6735c87370b5aec619d24271ca897e65a90bd274ea3265362aab003cc32016be2c5419d9150251b031994d86615cd6934cf1cf65c665231ae97d6994a4a924c6b96d33ce9c8e2bec9d2183bf9be957925c8dc39960956ea2af86093af2b0cd6b22c123c2cf0c126587c8f331484960d6e4c6af7db27c2d29ba5a6ba7a8e9917291a8ac2dab4594e6c5309f64ab866cb8584d205c72603051a86f2a74eaf44c5007291e6254f0b04b935ae8b (by decide +kernel)) (k 6 7 11 0x1328a8b65917a49d665490cd56978f3e3eb260023746555d2d748872faf32c2c4b42f15b3c72274dd11fce5d670f0c99e00325cd15aeabe2dc9d283764b09a0b7a58acf9faaac8ece0ad7f162b62a4ed47ce76b9e1781c19a1345cf96ed5594ce06531b97158f116b17acb1cebacb9457134c8ef2e70342e4b (by decide +kernel)))))) (s 45 (s 89 (k 6 8 17 0xf90db34f7300b805aa5cf71fadbf5cea99a704ccf0a07fa73c898a8f7b66d4f720378e958f7c140b8a627d72fac4bcd9fab9e259cd31aa5dc9c9ad3548dfdcbc6d82025c99a815574d03feb73f8644c5785b3e4f6604d3e4f5f9348f7b4e268071e205ad65b5d3448e63c0740139389a87e2686fd655aa407d60f866cf8b8dae4a2f1823ad367148e11788d55e794639d9986da29a6d70261fafdf0b57c2f1febeada9c2d10c7ad13acd3d4b5f09e1ed361a131da60b6ea669ed3c4b51140605cad5f8d9e47806e38a72ba2122cb25fed890484f0d2681cabd166cfd456817eae7b8c1c00e02a7458960ce86a668899066e7bad32997180e12e7e9d140b708cf95140f4661994f5396e3b27e903e14888f60a6ba208436a8ac66a2cd381b17b5306d319a05f56659f3 (by decide +kernel)) (s 85 (k 6 7 14 0x6972ef46204d322d0c769caf342639108599660055132c89ee51ce3686689996136c70e36f1fcbd5dd23397859365a2401cb09a447c7a32c7b74a2a41a8c8134f88575fd659da839910823d56bd0919a2c73805297e913cf8e5b2d22a2e65aad3255abdc59a32670b1fa80c0b (by decide +kernel)) (k 6 8 14 0x373578387d5117070faa1e6f932f8609aa91b45d87cb07c9b323893d52f36e5ceaf31a47c201f16e4c1387827855f391ee0c54c5e7cccfda7e95ae7c5a71d8c1e3ad2d2d7a16678ebcc331555d670bb8018f3c008f73a42d2a721d26986769d67a8a80b39a01c6b5f1613412e7448ee7066b5d9e6a14f364fc582692d5d7b8ec9cd68b9d1aaf6c7a0d702ccb22e89b2c1f0f854a63ddeeb00464cacc9cdbd5616f91ef95e97a355c8d4bf0b01f16a9f5b6192530b65c201d170b64e45c7304ef3ef1ca4967ab2cc9dc71ca271b7865973d17066d9daf8b70fd186dc2e1f5ea9c4c1f6be1601b2954dc8991394732622d2ae794ad972bddfb4b1a2d85a3d33cd67eaf32396e342c4b (by decide +kernel)))) (s 85 (s 120 (k 6 7 14 0x7546f893a70b688472e71b5a9e2d420dbaddf8b17c71a9d66d26c5e24bbfd6c6a11b7914ab4ba1f38ae38d4dd51b84de015902e7f5f65af8bc4949111b6eb8bf268970ada9e4d0bcb9af375ebcc26639c6daadeac5471a99a616dd7165137a7a45945fab122e6c38daca741586518594aeaa2e15a2d46f1cda9a2d3a43e38c38182a372cb2519f0f2685603 (by decide +kernel)) (k 6 8 14 0x8db45c54599a44b871b696e92ae9c6da262b46a382cc269170f89b2d83c17053e48267e98380ec8931c4923d1e4d9035e4de18a89473027ebea4bb85b2330091cdc93a75621087cca691fc70651365a25aad55ad7a13f51e513b1d2967869963dd7a210c068b69479ad739a8b5199922d11d8a2769ba0522da8ed104e04e2b42c18e703ccf5e2108ead5f12e684a27ea0c2025ecd55d08cc07e9e09b683625871ce063db9a6cad5e9818f312e63563499d29f734b5ee4c552f42f26c2d1674a7ddc88404f69c56cb078e659d604d6ac58134062bf483789dd3e19b3 (by decide +kernel))) (s 101 (k 6 7 10 0xf4c2dd4ad761d13bbe16fad176102e9a3355e3aad07d80f7e06b435127a6075588d331441ae78af8e0913debf53afea2ce2604ccf1ceac7a97c8cd9da6d341b6a56646e381e16aaab74f092ba4dd6e2a6cd0fa5af493d1695aed36e2a59f7182d57a9c2c4603 (by decide +kernel)) (s 77 (k 6 6 13 0x1493bee87dcd4a3e07bae0cc26ba40b04c927063a486d4e39bcd23c91159a41b8d6aa0dd12535a869917c3a27336eb92d73ba5ebe1622c58dbad69b93 (by decide +kernel)) (k 6 8 14 0x5678e8d5e64636a92f5a6e4d568a9d78784d3e0f196e1e75b92c6ab56f048d5cfffbcd0f304abe2c92b7db1a9869548df20cc26924fbbcd5a0664bb9ac92271a73d5e33788c9fed1395e031e6c9a5326895f594a43301d29f7aca536b96691e1675d2b24066ab5b93a2cd62f1a048d1574b179f35af51dfcd7892a152034d1255b73b2d8389c6b816e903de999645d1365ae902f828f06e54c26f02ae53c7f4cde079f38bec7b347dc1859a2f37f0e299962a67c2b1f177ade886c43c1546b330661347fa17a32c85495991f33ac66b9e55a80179c0d82ed5e07b9ae18d0fd4e30736716b4c79b0d73c2af361b346481702d860817f381ad7a17052e71e75c2ad71f15d13c5c96b98e950f9c80e272ad7ad1cbedbc1868937cf061f262b04b9f166cdc9dd3 (by decide +kernel))))))) (s 72 (s 57 (s 85 (k 6 8 14 0x5c91f6ac6a1c2b5cc2d8e3a937e8e83dae13ee0cbae15a4df23efa74ca1e7c0aeeba65094b150ac04d3ada774e8643bae185b4443b2dc0cb7027389b75d11ab8afd4e69f0cb8513219d35db0b576a032a18b36a158e4ed411585216232cdd1158e757952e3b82900515b2f09d809a83cdba322f14561b9745bc9b2286306774d56c259fdbc26dd3c273b4b36254f4695d0c0629866b4be68aa0dd32a4f597365b37a1c525ce95e86b7d582af752eb5e81072eb97ae1e5bae94e9bed7acf9c56294caf3c147e2e199385c5c526dd31ab72f4b83878ac7a51a64b4161e8f14c6f5a8d4ab54a26df090bb52b8bd1debb1d2f1df6f1e399176bb93aba647b53248c66c11d1ab3e6ca178896eab643edba0f321ae668835685933 (by decide +kernel)) (s 89 (k 6 8 13 0x85b3e9715a8056e8d2b5db02c05fa114998d35da1793176c500806bb6cf4bc86b5a1f0b47301f6c51a982744a4c643b480d0b1e749202b50f3210a0dd24827315ae90adab94d135cb510c3ba66f42ccb45208b7b6efc220e89b58ad320d33acf9829783a4c682b4140735c0da3b1c0ee983dd217f9713a274a164cdabecb041a85d07092d6180f46fb4e6e93059a6e716d713418a7a5474ac86e4d32674c99dd5a8a99d20ef37931cd334985c99c49d29dc851e75aa40bd2469b70a9a0cb9c4d6e6acb3bcc5006aa876084d6b0542e0a03d1833 (by decide +kernel)) (s 97 (k 6 7 10 0x5659247a1a9780d4a5ad06b4dac7fb434b3e834bd56adec93aef925fb930cdbe5cb913c5cbc83ae8b018254396a8be82d3353a35e73529aad22e393aec803a2f141a2ce6ad32a5af8b5c8246b8b329a84c5f8e558ef78b8e57d968b4b9aa824f15ad153ecad3b26bd5a0fb34b79a2bea3a735c8d4aed79d7011cc8b (by decide +kernel)) (s 101 (k 6 6 9 0x13350f26e44795db002b74da98c9bb5679eefb7c5e0b2ce008e874b046096f94863e8e8e03 (by decide +kernel)) (k 6 8 15 0x266c8d365377231b921ebdc09ccaeaab43e15bd18a5aabd0be2c8976d663bf95ab1bd2c931a74b3798ca69debb7cb21a3d541de526e177ae6af8bb6b36a74680eb01fa5ebd24176f97a324957062120f94f287a968f9509a907c30c95111fce5acdba53cd60357c33574dd7791a41701ebc5a273c8d374c8d0b318973913f658fb5ee42b88000ddbc2802d794ef2cc138d27681c46d73970b7e6d01f16e5baa05e42bc32c96a16d5caa5e13a6677564e113dd6d70a131bac698973b5d5c6e982ff283b54265b54b94d9ac076bddd3285c294de1ad4d12dd180e29fa74b4ac1f2e0a08c6e6ba4dde34e96b20366745b93a1fa47b82505d51f8a161779e62f4023dadc9ad3 (by decide +kernel)))))) (s 45 (s 85 (k 6 8 18 0xb913c4e00990c5e09300b85b7481cad8a517317499bd5d8de531e4d3a665da516996691a193ba13379a34b143a221d8d4390d19f3c4c955fa480926d4b4826837b96a6c4e6f34e816749d0635542c18e6ea61122e2f0aa2723049138f5cbd2e945e2e57316372749ba266eb8560e8e12ef999aeaa1d0e4ba745ee652e4a2e860cd968adb1b2d9ad72c5de9aa4c88a6782937caf2cb1d0c59ee49b99168637ac26dd08a21929374f8fb1b994065c19d170837a258e668942bc6a0145ba7051f74e87c3 (by decide +kernel)) (s 89 (k 6 8 16 0x3d4c685e000faa450a466a4cf8b4a1aab78b8fef4b8ad0be7680c0baa1505d380d19d0e1759e903f587cd68087e465550ccb65b89e143c483312e92657413653434589ae4e680b01c2d04a16ab482ad1260cd56ad10956a971a03302c2b09a635cbd0c26b1f474ae5f851e948ff34164042d569b7300cc2bf506e17fad0c4b466e5aad749974206d2a448b6c06058650e45dc20d355a6356a820eebaac7239aaaef84ab400c141bf04268cf8b0418e609f30db475512e041583322dd347c1c7a4c106be84536e8364c365e0e18330549080a921306e4e8b (by decide +kernel)) (s 97 (k 6 7 11 0x11b40f21b7be50e154b50e03a3a56f95a6df637543f776aa38960364f9922fc355b4a942a91ad3351074011cf3357f1f068d5f29e53add6cd21664cd4063ccd4ebd2da155d5952d7c5e2d50833918b53ed91a25c8e2b35425add347ccf570fa50293b238e6b350293c7345a25e68081ba25562f820971c1ccd7230ac8b (by decide +kernel)) (k 6 8 13 0x1435974e23d48159f413305d3ad21e15c2b248bad20e86ad7134603a3f1c26cdfc1cf57aa499a1f0b5ef3c8d75dbe7e8d077314b570d9716ee915a234695a17e926fe34cba42d1e28b76a4241f0e8625ea4132fd44107cc1ec3f4b552953b55acd99abe507b5fa42bf5764ad63a082d1e3350e8ca99ad375ac0695d2ed2d3450fc7abd7265f16e4d1e3eaf267ab0458185f4baa05f0267a9d4b1e47a701d0d55af045bd1e4645c73 (by decide +kernel))))) (s 85 (k 6 8 17 0xacd666bf1b05e49a11418b3874035932c8663dcc10b08e8b507558abada39b0e80e836a3c8cea0faab56792ac065dacd34e80eb21dd3b58a1ef6b41f439d7342c326aa8a2ccb6c8ce9a95608e9a879ad3d581b859aa06d538223c5693616910fe2a72931c5f23d5c62b1e744d949be636fb242612b5ca5f7496e402b0520aa97ad047a3554bc4f0340a0556a93a715d6556abc4cfba64cd0b15b442b5ab05afa3cd3c53007cd60d1f46b939b4440c98ad325d38adc9d8d0a75b442a65b704d77270a4de82669340b9a0cebacf120d29a24c0b9a4d69340fb94aa1e8eb3475dab901d29081ad7906a64cee998c1982aed8023ccb568b00071cff6dd7b1a6dfc96348775c35788c269d3448fa2f3355554d981257430184dc5a1c20de8b327c3 (by decide +kernel)) (s 97 (k 6 8 14 0x3e66fd4a10eb72471104b5785ae382326841e7ea19bac455e55a282e8e98a251d243bbc12804755aad32625d651b864689465d2805d0de2e39bae8b65ae41e2ad3e25745a4ce6ad75da34dd3c735821e664f8bb4d9dd225a550c2bf54a32d4a3570b50ba52eb85a23349d02477607e921ac9a5c644cf267c56e6c38cc7636520ce074e32e74321ed6ab4aac6d1ccb853e5a50ee4a1a576943b928b01bad2af352794a502f74be5062300058e5ab655a1224a17d26b21aa8e44bb1a45d2698fa735f0c8b (by decide +kernel)) (k 6 8 14 0x294019c83a077a3ae8e65c704cf01bc5e6bd2670ac06f179a01a57475c99fc5b9385b0b755769941797a341292a62e5d2907acc6e97498f68d4e952f8743acaa9e579817ea4c2082ab55acf13a51a01312747726258ef66f1294db1e9d85554953c66b32c14bc1f2b1a30eb7c957c4ea8002cebfcced71cd010579b002e6b42c66c1c1334d5cc74ab4c79ea8b0c915295265d11538526e6349751e5dd07090d19d70a35c4b06609fee0c32c4fe6cf93bac82816e94a46745c4ceb0526b531e6240a035b981573a1eb22463a1cd7c38514fe2614d9ea499e26880695baea499e25098d385cf17e2d4d08ea4de16a4566cc2f8525e937cc39744ab47e2f349580f49b93ba74aa9262162b5c9a225b4635cb98267435cd668fa4d168f23a201c73 (by decide +kernel)))))) (s 57 (s 77 (s 109 (k 6 7 13 0x3d263569b240f21aa41f00836a33b240f20d46ce8739a3d8dd2dad568eedc4789b28eb4d06fa4c6e7fe48f3919e87454b4ceb4ff9956d722745ab4d7283569ff37513d1d68630646a4c5681fc3d2436af491d03518e8e8362ff4fa6a371798ee98d3f54ee134abf75a5e34f54388eaba53a21003ad1ea846b94bc1820c9b33 (by decide +kernel)) (k 6 8 14 0x1aa498674a63a3bde2a178ad01c9e39d2a0948521ceba3da641933e68a51cf7ae56a1a6895e344a433440e03529b520e9529298b446396a1a6631c99f16ef741b551e39f0d12094c71b8d341a5441c3c3048e934729ce53b4144320da255c2406998e1a39f3b4a1c6b1bbc044d0ac7fe55d2a02e0d0d3c74774c1994de127651e2263454077b2af387eae798cab7995ee7c2c98e6b474e63a6e920d999935a3a4ceaa47fe18e568347a68a30c3a2ac1418d1d28b3069c331b9743c488748f7c4ee5d56f34a3430ef4ae8a0cd6809aa84efa1aa46b1a774d0b (by decide +kernel))) (s 79 (k 6 7 12 0x42be4ab63b4e99980d66e77cd2163359b92d4ad0f1e6cb654c01b7c03cd609d6d942f870d8dfe76529825a48e16b270fba45624a5a3dd109b337265979b149acea5572b44da17a08497645e3eca9c9c1a4dde77d163bd22d6b874b292e00dd4121ad6e4df38be6eb0aba759e3cd4a6eb3264dd7200c79d13 (by decide +kernel)) (s 83 (k 6 8 13 0x45b65ab35f2d42b62e66859b64abdb7161967cca68d3f8cc5c98c96ae568c765ae6a976c500654c19bcdb6f2704ca8d304d46d982cf1b82615bc19d970901af2ca520bb68e8374db741159f3d541341c8d6d345baf37275c7325ea34b02bc7dc57232a6ca5b613e79b64743c4ebf56cb15b2a139ae8989f5e8a68d1014d31ea70b9ae8689fe8fb626d03bd655a126d62e3bacfc59ae89e4d32f879350f0d1dabc9b843901ae42b91ea957fa8542fa193013206be169b4d9144ae03e1c73 (by decide +kernel)) (s 89 (k 6 7 12 0x62e5d68d943ee516a1ed93590f72d5e38d8c8be36dd72839aceb3e7136598a53067b7c6d44e919f11e1d40d0b5c98066e9a3ae7799915054825f47dcd122b9ad46e36089c317d6487359d67cc2bb4a5f0a5ed5c3379700b72f4789a77b96297a97610b55a547c956e2bea6cf76e41924702d56d91510743848252a3f2c79a5dd0eccceb06603 (by decide +kernel)) (k 6 8 13 0xcced4a629af49b14b582412d5c10256bdafd62bc3711293a91a2b580ed505501c1c2e39d168972364aad2fb7b820aba3e89d6476bb72afb328b7268b2a53a3e3980cb6c9c8bef913d6c557ad9508e5f0d948fee51cc1727602b1dea526f3aa3e969d2565489a3d101bf4c56836ab234af874a55d2fd4a521c073931b31c9ccda54059b25b2096b5745c2c832e39ed74304c1df320871c1e3921839a48745c96d158727b5ad3 (by decide +kernel)))))) (s 51 (s 77 (k 6 8 15 0x4345dd380c5d7a2033ac8d172d423726b98e4337823ce89c26316d13a54a51fcbe1a268e0d13066b94be9224dc9d33c9bab75c977ab75c86aab5e2f26393a555b75b44324d8e0e4118a8841f6d2aff2f2c56944e7eb17af38015d0c53c2c6b9345b74a8dfad1d799668999355aabc3f5065d355abc3278b6f6956e4a260302eb30f163943952108ba35c2b22e8be30c1d1690f6b5a7aab5ca91685e45eae3e5ad782200270b7cfc61b85760eb85a82399643204cc6534d303061914cc70e8613478392dabdc8116b5d0513e0e43272385b1c29a740dee98375f87ea0b33726391e70e3ccbc6df221d56a011faa072146c0744e8ba4da893522402683a2f1c93ae6b203cc99304730cc726341478e08f86e94a8446e4dd3c7a4892898264ba7eb442da6574d060ceab (by decide +kernel)) (s 97 (k 6 8 15 0x65b47551ef9f1af11eb034886cb5d606910d07474ac26b2d3ac796315218be62bc2e8b8da554715212354baa85c805d1d2baca911ed294c731c723d37da57a5744b9087eb6c81a270bc710623a2c06cb572e4c78cb50a2f39b6332d96aad3a8169c2d6994d65b15a264e54d969d6e4a1a5615e24564eb4e8b52b45a9aed347a115305c9da6ebea74877be5e16d33eac72a5993ddb047200c79da409a59443b2ed1c88d1e8301c73e2c77b889d72220e04b921bed41159f315426300cfa18d422a15c57232a68362fd5450e05b65aba2d13a0e06eb6ab8b0c8336cba16433e68362f4053659a5018ae43d51cd47e4ba0f5579c0e47b964c5179f4ea763477bf4c89d8d31f0e6b450e09e3e17a98389c071cc8b (by decide +kernel)) (k 6 8 16 0x550bf4faa5480e8ea9e232f8e2a8dc720702cefdcc285f478532c59eae6db2ea90232c8b2a609b6e4775a678b28e83dbe1614850e550f33e2b0ae6b958bd92432205f091c2f466759f3d5eaa0640f642b068e6598f5207aa2a78f923702859bd1675833d5c4d1c07f9b195fa9039d6d370f54a0fabea95e0a56446304ce85cd7c325a600556aad31e774d7274ecc52268674b1b324552e573a90228d83311a955a1a56037274a4df33eb45a77c3e07f95cb56cbc7e668bc2f4baa2cae48bcb15a389d288cd7355d65b24ce2d145b98e045c8d56c86cf0e8b01c73 (by decide +kernel)))) (s 77 (k 6 8 14 0x315af63401f38e63b7ad764e9c09d68f330aae7cd664d96dd30db1dc36d890058f2ab42c522919c2cf5486a901a6812b29ae7bd430b134be1167238e70a2dee9d0e520a57c7917a6e7c0696ba8177a65523a1d251be57951e67cb1ca653adf8f9191744d5287d6687899aaa31bcdc155c77ef4a270d1c772e6a88a55b1a33119ae40baa05d22fbc145dd3066695522f8966ee5997e9b55a162b639aa51845dcf43c36d1033ba6394eeca43c49bf2176d07e4792c62916f41f9055c938579a23dae79112dc840a0dc8324331519eed0a87b62a0b138b21a0e87c3 (by decide +kernel)) (k 6 8 14 0xcbb7ca48f41c2bd3eaa13200d9180e8fc7d4ce48b92da2d2b03ae42fc6eacfb5ad3e27274b4dc7282460765da32e8eca97baeb3c3e0eca94cae5e113007c5d2e1f4b5e897c9d978603a2db29dc049c8b8e71b76fc4ef22eb52b5c83b956bd3a67b7be5768efe16bd3a6615d1d2b39b77f03e6df6379a2deabaad5793ae6b3e519880cf19b2d844bade0cecb99b55e4f1cd72204f62d06fd917fd5791a57db596ad09c77764e6b7580f3459bad971c4426c84ae6bb6645823c5cd85a60340947f59a32e0299a5759a3803203418c99921cd6b5ccd93917c5d13048119e7de147fecb5cbc408fb99743dbc548f51d6864b9d641c03961582418e733666ed67cc18458e51b8e5786c02f136ca1d9b2e27f5ac8a89bed1ee399ae1a3781f16a96cc71c85b476b335914d769573660cc0745dd3 (by decide +kernel)))))))))) (s 114 (s 75 (s 89 (s 121 (k 6 8 15 0xd6e9095deaba7bd02b8db5dd88ce242354d1d97ab54d1d9341f06e27d017def331a995a740ab5cb16a9a39cd36669a209cd6afa18becd35455a2bcd1af46e82e709505589689921262eb9b289ec48935124e516eb45f49d550ef3471ee60d9f9785ca68bc270926c778daa304b8c2b94c728bfd5d724d18eed971d51e447d7e5916c964ad34cb6676ed74361b268be941a89254b9e1744c95ce6aa75a663aa21aa9a6282fd2fab45a97abf7d108b159489289870f341f13e8bc2c563682f96a5144dad5c682ba26aa42ea8be1096a3c4389ce55c956159290e2f57bba859ae3c2d1685691c1052b1d5783 (by decide +kernel)) (s 115 (s 137 (k 6 7 10 0xca2cae7d784b1349b7decf2a3aa82bf2b92827736411feb9edb3b2856ea239282699c3d0ec4c99aa5b2a34545538c984a57f5f9415c92d6799245a15a9f1484afe3f95405775d5a27cf11c73 (by decide +kernel)) (k 6 8 13 0x3ad19a3481dbaa50f83c553cdbeadd50f54951324c0b54a0fab74a011d971cf55db9e44fc2ec1e4286ba645f75cd46f95907775b672668c73858085c5faece86f340b36e549cb9dad4d82e84e072b19515504d532189bb30ad9685ea370fb2ec2d655a668fa187e0f6cfc3d6b1a6cc9189e0c59c4d54caf5246c4fb327aa826b449eaf02aa86eb56bc3cd91aa64bcbdc2439d993c138cb28575b60b420d365b1bad93d1616636820f79c2c5d6a36aa42f5add362af0e79374f5e401afc72baa34c570b54a9e83a2f06d9f3d0597d4c97a9e4f561cbad959509c502b8468f83346a06c91a0e48c4645953 (by decide +kernel))) (k 6 8 12 0x2c957b9b35a66b8c467fa6f36bbcdf425254bbdc65b6e6b0c2b8196d1aff36775b6730435cae779d72461971a971359ab08acd468a039b29ad73c015d131e609c5c729c3b570ac69524782e61f314471a049570e765d8c56b574390c42f1ae4b15be36c82b33eafb723f9310a98cdc3f126f259258e15cd72305a179304ac32b9d9499e24de4b75ad423856a344f27aa72ff64c39956d9a2073062ccf9d6da10c367c1725c26b98059ea99d72d4d01cc79c73 (by decide +kernel)))) (s 97 (s 83 (k 6 8 18 0x34df28206f8ae97a35342625cdd4cbab0cc97c0d5e0735b644b957312799328c6d96f9da8c7ec8c40d94634015319738596f98cd81cd6158733267df2056d92e55e4715c24ca12179918ca6d9e75b611330150355b3d378960f862a45d89819694d3e7532266629b13d5368ee62057839af7215c2cbdcf949e05ed5e411271875f33e332d9463e158332a635e209c59ad07aa55c13658d72b0e28096e1624cf214a5cd60ce331435e409318afb1a6f97534ca9735c8db699ed365225ed3754a4d095b3e1b8dd556542f1a6ecd54b6a9dab8d302cb68de5b7ab3ae14833ca3399891a61525f018dfef8cf2d26a5013a0d3cec4dd529e5db3e1c73 (by decide +kernel)) (s 143 (k 6 7 11 0x422c2af6b44b5c8b72e64b0d1655c6b5505071cf95abc1f5387d4d018520e6bc652e71af942b058bd4f55ca4067cf06fd36d0065d9f8b78a6b5af29a2f328dfc296a8051c7325a14563d9a32f0f25259a32c078b56bcad62755897c319a497390e6f0520a7abe16a9c078361bf2b9db9b0c2f878d5e3370b6115e66af5093656f96740187325a003d70b60158f3 (by decide +kernel)) (s 88 (k 6 8 14 0x35a612f12866f62f6a81d8c7953a2c55d95c62f3794d92f47b1ec98a0a81ea7d2c495b8c9235953ecc57a5892f0acc7232483763fb241c737d66488b5d9a1e2a5cc66f93b26b0ad468b146d97792054c6b3e7734684f6da942467d95cef52db52b31b7367989644cf69174bc48160edcbc97313cd6d1724dd61bee579bab73dcaf72e6279ed4ae6a34dc5e745d73627591235b7dc4b2babb9a25e0eeadcccbac85751dd2e25dc663e1ba5f6b092e0b5ce0ea9f2a3d4df2e1b73eadf6b0b9b5932ea4e765ba5b9c563348bb0bcd738283f2f774e615bad96a0cc7f1f958fb6725db6af1b6b3329a24eb9bad9a86eddfcb8274a910ef3736a9af22b718f3 (by decide +kernel)) (k 6 8 13 0x35b9913dd9aa8f1d9053def6f51cdb19adae93ee753118c2b5184d21e275e9b92d1a11762c7bd6d42e7353bc110cebe38cd63df899cd8223d7312ce6ba6ef766ca3c42615d0ce6e9e69a65704be0994cc57999ca8c4f1accbcca1e3c0e6cb47815a64d685e82d50869e96c90e0d0d752ce6a1411d38e6e953c80246bc1c6909ded0bc428d39b05901a65b506c5d17259cd35a67914b589e8b5c79b8c68e69cdbae8e73639f5e1c35a878da634a0b02bd55035bb39cc6d0e0d28dd6870698b82ce6877f56e60cf55ae80e6f97ec2cdeab5e29b8d268d6439559b0c4bd269d30e6b3554b37a5b352b71aaaad96cb66b75846b757afc312dd6cf3ab3775f2e29c38e7d5d64ce15a1603 (by decide +kernel))))) (s 101 (s 137 (k 6 7 11 0x1e9dbc33e08926f5ea3e380c12a704b1e0946b1696199eea3e2cd6a2d06fc14615bad128a7529c0755a2c7a1d1685e23cb048fe1a0d3219a67b164922d44f324925060b50e0fd6a88d2fcbe1a164cc2691fe79cd82c669379c924584ad4c99cf340ecd0a4b (by decide +kernel)) (k 6 8 14 0x4a7364b955a9a2a3b7a1a13ed1e0257a0aa6aea953aa60eaf066c4fce2b46801cd6250e0fc48035a54f56cb06f57eaf10d04d0193315afb43259acb018ed0ae112055d7ab67b17437670a16958652f61b913e7925ea9330c81c2aab1db17e6587c7d5e2b7553680eab51e0c144fe249a4b58453af51a6519a2e7f8c06037544f78eab82d03e574331a244b4172fc64cd0b29a27b6d367978905a0b51b8825d993960f95b35a7c9f3db6997089ff4230a49be525e0064cc8be1fa6b28ddd849c1c75180d337ffc197bafb199e5392bcd815bb3a1eaded70070a067eb17e1c494b04f1000a51d56eb5b6852d699e3a1683429464cc56e5112b5bb76da4dd4685258b3 (by decide +kernel))) (s 85 (k 6 8 12 0x112840c65ea39e17a173e613754690b9f3f4be419ea8374da359f3f1e7305c205b5791725c1b9664e85cf99664fab2aedfcf859f342d89aa4fb8f3153ae002ae85509acd6efe1921455ca95e4dd46b9e5785684cf996d51a178ad0ac2cf9a162cd36d9faadce7bea956448424ff723de6ad3b36490c9be25c88fc252620ac9388d37c91d1922f24187969615a13066cb8793709a0911e712fcc72c2b42cc789d5eef25f13ddfcb22df3a91ae87c3 (by decide +kernel)) (s 125 (k 6 8 13 0x6575b67c70717234af91e566be7925eb5514b979771d565c53038a6b8bdea691e1982706aa35f47b1b9820b44f51b7af2f0bbcf939f1546073ce88aa2c5f294f9373eaf0b12f867cece5ec5de682a8d9e783dcee434adeb354ef4cccdd769f54d9d52b434cd416799d3cada6d06f618d6e7abf55435ec5974e9d9695a26a6e86eebcf2ae781d4afccd7206e30265188b45b73cac76c93c876ea5b9829dfc834ee02e39266be5d66d2bc2f8743 (by decide +kernel)) (s 121 (s 91 (k 6 8 15 0x355aefb45f0a4abc6629224d629b2c76b27798ed7ac89e5c8d1da44d0b7c95f8de69f2f5deacb219a6af7bd68af4a79be4f3683573c145b67ce97a16ea978edb4fbd60d515f45831db81b8b590f2b4417c93982a773562e2302cf399bdded32a99e28816ff99a1268ce16917c1e3d495f5c7dabdd14b9ef3c4f825bd7c1c3224f417249ea4f6893ae6c4c76acd2af5324955e7bcfcf7add7c21f2be7ef315a0fd732278987c848c2ab15b25db8c015eb2b46d16ce85ced7af554e836193a68f07859264939dadef4dc89fa48bde416d96c379c5301bb79731da6a44c4982815536d615541bfac190c4b (by decide +kernel)) (s 95 (s 77 (k 6 7 11 0x2cf9f8913a71cfd40705226e5e9ed685ca9ad66cb3eea9cc15d6cb8a607aa49a2931aacf0b982c3dac868b69bbdfb41fef9de99e437f7b76f1ab6665e6d59a5582c1cb3779d1f57235120cc2d9d1785fe405536dc3d66993001ee688275500aa7b4f73d5440b008bc49b38ee6d60ba28816956c140b0194dbda04034545319cd86a37a783 (by decide +kernel)) (k 6 8 12 0x6b5959489bdeca79edea99ee0b7cfa9be7e33b27ad555719ca86eb2e2980c86a96db5423b6db230ce93c64904d7345b4df4954c912633b1b6d6ee35bdfc76cf0b458a42893cb49a25d19e8db2c1e53cc36c6678e3aac1c1990c80e0679d211f7b9bd5b36bf19165944a26cb738d6e603835ee19fe591619b3efb865c15685cababac53b2c86036da2f908960ea4a2701992e091adc6332ad16bd5e67bf97359a62f9e197b97c966eacd6de4ab1238ecbc2d2b (by decide +kernel))) (k 6 6 10 0xda4459caf127b64760c680cf6f8c8b9271b95f6444634ac96f7753ecdf182d4e66951e06980d7516f834b9c318313eae53e31225ca6c32f77e189ded46edcccb12f0f (by decide +kernel)))) (k 6 4 8 0x15ad98bc36f561fa324fb1cfdac3c99c8d0f (by decide +kernel)))))))) (s 69 (s 101 (s 83 (k 6 7 10 0x8170413193304132f93758a88ee9ae573e733d06937e480a1d9604d103dd341a635ad1e4891d309a20070b83c84ff7ae57384c26dd664200774d06b6dc0b7a5119993e7ef11a203267c3 (by decide +kernel)) (k 6 8 13 0x3d726b1d07084098f75f1757dd10683007392671e2b586b102ba184da27b96da39fd3f8faaee8836e94401a9705a2d1e2d093e78f09a34a91241cf18b267c983d698f7cd57745493710db5c76352975be58ba1856b94bc40f1d695f4754f16b5c2aa15c66ebd96eb75a903301bb345bc0cb9bd5f47ad2733c26f5b5567983c3aaf8b4ca0d0a2660f56e44619a2ee983351b4d22e2483bab7058c3759e7d1b7f0b585f4731beab4c3fbcc689781ed6add0a8ac13d02351dd305b134d982d86e801b82d72ec82375b2e278849b6406e8a93e1d1345b0dddbd65822f9c47c3a180d0b (by decide +kernel))) (s 97 (s 115 (k 6 8 16 0x2d472edc5b8a7041615a2d5e77782e18a54f571f8918b359d3518a24c248148d695e522425beeece43d0b324928d70482c2b25edaea9cc2b16fe35efc094f14084a37c10a9c1745e16d9c1ead9a2cb98d365b22387ea35a8cf227a1140b7a0fa207f96c3d3a9ae78387f34dbe1e0a84d4940d72acb69b651670504c2bba72a979578265aa4ba617ca81742f75e54abc1745c96c34d695335a55cc057a9c3d0b557914f660f86c3610202e54f131a673345e0e6ba7eb2d5e6f4ec8a52d62022115325868b4ccd7831ac063b6c8ab5cc96ba44bb2e22c051569370b24d1ac970881730272b8355c0cdf0f7600e554f6b408ece5351dacdb33cb4a6eba91220d86c8dd20484d7992db3e23535e5badbe3d48020ac59d4df2239269fa04d0e358ed622afabe46382705933 (by decide +kernel)) (s 66 (k 6 7 13 0x3113cf215dd7a7eed701d653295b4c0fc5ea92d5789332574c1ea545e178e2a5c5faf29086784b34820e8b01bd7135138c3a2a0ad0ce16d93bfe9a93b491701bf4e99d1699304ce2f56eb8255caf5e0912f15a24a2f0ba9a43a1c8e26d80beb217d64e9e169989a9580d0b15b8cf09688d464aca34858578f2fb08f7cfd327158a1d7ca431a4ac43ada9d1529683019f3 (by decide +kernel)) (s 136 (k 6 8 13 0x1a9c3db2a35cd9ebcf535dc96ce4ccd345859270fa18b389b5dbcb9b38aefa2c3aa2ebbbe7e1f4301c24ebe100dbcca592ea64bf66b9eae77f976922fe5a9a6f25c26f8a30ae0b35b45e36878792ea68616bcd72d950f7e0da66403ba70f54d962ebe02256496e980e1a170b58bc2da6573d4ad00bb17f4953366f346fe23b88c6ad302f4b50bcceafd7c2e8f3ac89ea9d16df2f0fcc856add300ecdb214f35882f3ae0ba1c8ca6ee60b93cebdadadf3266148e30f93aed94d36705994ad4a0d4b019f3 (by decide +kernel)) (k 6 8 13 0x48245f887227badd3a1f0c10e366cf158245baf23203a1bd7434c80e0d0e2bd2159f3548a6c3747cc80f3d781cc524cc5367f4803e7b4c72f79f3071d464290b3662b610adef82c18a04b91569a1bd60993c482801f36c80d5a3dd3e1a736e68b49b97745b15a2df2020a73f1c150d0910392c575358b91d0f6ac487be64cc28f98ad5e0031b878042f12bc2600e2ca6f24069b7c928bcf2f74e87c3c18a70faaea65a75ccb89a87f12a6e963e1c262ac69df83aef35b25c8c1a62708bf0cf945daddf6a8caae1447c40b47f0e1b05c2476a259d365b4f0c074345a849465a34d727c34a178cfd239b1a5dd0b4e7e3b4a10178364e5dd73278270585703 (by decide +kernel))))) (s 89 (s 115 (s 121 (k 6 7 11 0x1326913ad6eb7564ac684f53acb1a90189617d9e488c4947734958f146cd82e7d4ceb3cfde535a6b1f19c1126ad59603f9a5dd79e504b2b1917835854d87399b3e4c0607592a57040ff678b6dfe45d9783852bece85ea6a7734d97830ce11c59c011663 (by decide +kernel)) (k 6 8 13 0x12572a34065354fd4d460ae4654c6699e63058aeab231da6c1615076c57318ed31a75952c6ecfe982f4d36eece030d91c242856850d384c1d9985d16ca17d1fb2178d325ab981fa4284bc2fb345f2658c59b2db491192670fa2d36acdc2e87235ce1f59f6a6ab714506e0654d97ebe291196632e6cba3599b0d81e1e6993c83b319c268f448784c0ed20446bbe45c8ca992d17c83b0598d6ca636405eeb63de6b900875cc0ea3aedebb48ca9a8df213c5032d911a1099c2602036f14420566382753598c11f3a1f8cf56a6e37c2ecb51b51f13a12c6a340ace27a107d5ebcf9e2d964454e12475115e1315c56853b3d573d4784234224dc2e2746cfda64598d6b (by decide +kernel))) (s 107 (k 6 8 13 0xb542f2a9ab7c343476f92c12a95aecb21ea91c8a8e848c96359668e595eec4e47f9dee47a9a808f010bfc8d1162b05c1351a072cc10cb54c281dd99159e0f966aec35b3dd97585743458209f97420b2eea23019e46bbadba11ba5cb951aeeb446e30af690bc41500d108af55db9150f5476813f224a8c843047674348b11c97359643bad165d5ce27da21d9e09967544e4341259a76f92dc92446030dbb4e02b9198c56ba58ec3526e930ec61df6b8c90dbf19bd464c92e33623283264a439242b85e09a8c46cb85e0bacd81cb65d09038e6b3491fe2bc81daecc39930d23582c1d068c060b41689cabba523ca84552e1bbd49412ddec229633da66c94f10a94a12a3f1b97b48ef776f3348657a22a2104377bb2634bac5456ef765d4b50e30aceb (by decide +kernel)) (s 103 (s 133 (k 6 8 12 0x2332be74439bb302fce9c2b16863b7c00f5542289fc6e7896c32c83f42252ecf12c545c14722b2c6bc6cccb2a567965460ba702f16c88ff1c0d169125365bdd15d92bf912fafa65cd89b270fd044dcb5c990ed64b96c4e688b91ccd7391774f9f06cacaa45cdb24df2571c564a44d1821cfe9b4d03d461d66d9652227c32592228cf96f38266ce6682d0e08c0f191502c36d0d109ce4615bad166d763 (by decide +kernel)) (k 6 8 12 0x25afc37ba88eb3c13c6cb05ce5928d13f8c0f35f67b2e9c2fc617eab0d20da17f8c46d90da23d253ed333454e9b5a86c0dbe761857f5c2bb016a574751bec6602df668c46038501b563166c9a382413633614db3dc7b287f4e32bdec7d7b3deac1fd88bf4dcf15706bb4d46c0f6367e9b9743627b9621660e35432a66a5ddd95c62f2a1b589952860b4a88b9ae461b42f59b03d22533d16e104713626a738572c2bfae33c344b86dc2714d940a86635d74e05cd1175a62d26a9f0bd4d660e449e5b8c4603854eee02f99b191180dd76bb1a2d951dff616c98359aea34f6bbad9322743d524ca0974793713901ac4c0b72f140fb1897c3 (by decide +kernel))) (k 6 7 14 0x1b2a5279a439824ce4334d091eaa705469a0478a17b0cd64e89c0c32186d03b1dd5b9f7b9ee046458234cde148f117b3c28972bd4d86081f55659a6062b7520373d3985c1aa59a94fa99b31585a201d538cebd5acdd623168bf62a869b28d70beb2034e608f6209c71e17c3 (by decide +kernel))))) (s 95 (k 6 7 12 0x3b2f4cb579caf9c76e6798a06b62f2342d86d9eb5be416edf5cdf269dbdcab99967c3186dd3d05cf9c57699bfb0d9ad669a069a03ff5c8bef799a5c8cfa15cdeb1672786d93f8a32a755939a99e09d0c2d798ed90c2a6e73464b5b58fc52016c7b587382dd6c250bbaf8b3da985cf3349a76b51c46992c86b58f3 (by decide +kernel)) (s 103 (s 85 (k 6 7 10 0x32d65be339be4f9bdcb254c09b2dd5a3e179dcb626c37c6f3562f427d95c86df1ae739ef322cb342568e97813226b902e47f66825654d7245c570bf804a133e6cbb7917d93ee97f6d013c23cf9e372d899d62ba3323b52b72a182d8398d4ad17cee5e16b78b3 (by decide +kernel)) (k 6 8 14 0x8a31cef35e6a381cfc27a30dbe70af0bd54bc6681e271a32dca01345414dec90ae5a5784c14d466fd772e465479a07e0c5986d62ee973c2f3e62a85d173dc0d0d34044e1fad1c9b26d91a6034f07e3a1d0db3dd0aa3389bc9b1d5b815c262375440762b234ac8d1cb048247b6978d1c7e3c52bcd76f1a117d98a22fe7839ad01a57c598d0a6ef794bc453744695df72fa81685644e552f1045c2a9b913ad9e97f93c396c4c4bc2c36c0fa5bf92b49585e8a27f3b9e1b56b959526de9591cbce2499ad972fceb5a5603ac8d0d300460d640fe372dd2cc71917791a80e215cb154dae31269b708c6af1bbc09cb8f09d8f5cf4469b4fc708ae1a7802d5718932268b39c2e8c36799a0f9138d36fd68b236469f8c158b8178312e87c3 (by decide +kernel))) (s 107 (k 6 7 12 0x2481c8facfb1cf6e566c38eb274d5f66dc5ad12e7bcb8de6ecd958bc163cc5514d9b84bc93a09274fc6664f627998480c09c1675a6657bbb0d21999ac6693759badc2b31ad6493bd1bb01a82f11a3a0da34b415a9725a1359addeb2e3e533c277a736efb923eaa9667e53adcb92eab (by decide +kernel)) (s 91 (s 121 (k 6 8 14 0x13263409d365b616b4198845c645b2d52a48b12c2cd6c2e709ae11b933107422f1689f60f355ca9cd5e49301be5c8d3245d66b13c1e3c2d29a3a713dd52b9a44aa9ebd489497ae31335d4f7129e3c1e162cf923df938301a97da6d1d65168b62d13736c9eb39ae1d6cb6e0d113c00b788466539da6c8699a2bef54599cb537dd39e283305a2301a379cd01ba3367e1c25785de7abe0248320012f712238344097be8c9b6134a3f8410e5ecd4bc41a62ba53aca314d79b8c8b01ea8d0e80ba30586ba89f4f8326df24072446e5e6405538c8b05362cdb1a315d859e6993c6bc66a94190dd67ba2d1e8c01d81c8d042578cd58b91e35d2aabc2d6b (by decide +kernel)) (k 6 7 10 0x394ab5026d90bec41c59da516cbd1bd407cb8162f4ecb627693503d9fc4d2b1e76a2b079dfe30db8966cb9af46d3f60b3ad898a8a9d62a84c59c96083e39485e4b7cb1665b56a73a9019d725833 (by decide +kernel))) (k 6 5 7 0x53c75eea46934e53e3ad7ca5cc2eb43346bd9dd3adf4b2661463 (by decide +kernel))))))))) (s 78 (s 89 (s 115 (k 6 8 14 0x225b588b447a56f98e25fca200e8c775ae1f5957c5a229912ae724cdcb7c99f87a8299e08b5d96f92a764f26e207c2b53eacd60be17051a1a7ebe7b0aeeb5331c53a1b2b45c6988ccb31b05f0b8d30a8b84b9f436c9f1db387a2c4b552a3a4f26342bfaf94691433ec94544de9ea4a8798e7abf7f1e55f565b4c05e84db215a5ab0dfeb6c80c32edc988b7e82f2e67cceb6c8df8b7df8625a93849d0ffe122a75a9374997aa35ed224ccc2e8b2da6136b06268da6465cd54b914dd2c5cb82c30ccc399e546c0acd85c2bc1ac5faf76e03d4a8d338d1cb11c73056a22d866c916ec1269554db4c51fae6d4cc7a92af85ad699108d16d1a2eece13208433f9a35cc69d05699a2d99858d7e3 (by decide +kernel)) (s 107 (k 6 8 13 0x18a1de521dc5689b0cb6cd21fcae52586d43e48d6c9a31486611966a6a85b176590e1264090da23b20773533c877ce09ca52fbbec8e7ebcd44b61aec1aee711964abb1732d551be423f6fab039afc69962e6abdc0f843b4a84735daedf1925aa485dd14671996c5c8e66b919124ce340ef33409e5a3150e7a56b24e8e6bc62361a85379a97312c59c27039fab0399a2c0bd29c719c2dae126b75a2b8c2dd2e7e07491e81857ab071aed9daccb15c21515b26c91631772f4623f18a8d0402210b94ed76ce8718ad9ac3fc764e528f8ccb62ceb (by decide +kernel)) (s 103 (k 6 8 13 0x13208924d03897240091139adcb0dbf4aee9171273f86aae7997352399baac721f5e0d856a7d43b52f8a61b6c82301ad66366818e664aa0a1790fae131c8a1b730035ac16177ab22ae08ba27c92ee54c06cceb526f379200eb15c2fadcef526081f679178e42647c90ce12480675ba70b896e5bad3bf800d4dad5c68eb8e66cf133dab1c87d6aa549a9201ad6c5c24498b992a914d60362806e9cb8e38e0297f2c970cd51a7851b5958991711b969b62b078a35c8f3640ceb1dae7cd47080d629064fb06a4b0c98b2e6859ad7e3 (by decide +kernel)) (k 6 7 10 0xf523c6de5478a4f8fcdb37badd563cd7031a951544b8d8be19171358e6b5abe9000e68356bd4aae1ceb92008ba25270a279abf27098d317c38e68358e1b60987704ad41087207ba0d2a0706b5c995a278bd780c06ca6b9896a4e7201ebb9d8be1ad3 (by decide +kernel))))) (s 101 (s 92 (k 6 7 11 0x6e79bdde004f45a1358ad7c7ccc16bdfcdccb75a2c86e0dc068b5e82ba2c92f78b7e6ef982f3cc668031be598dc1f0cc69d60f1cc6a57aa07924d98b34498c19bede6e8b4c033e1991a4f3526135f26ceb68175b60b62f8b (by decide +kernel)) (s 86 (k 6 7 10 0xb5d3f7e1762d16b9ec53ce729b58b1ac969ad220e66b686896453cccb05ae7c2f862c26b1e25c2c9ec792d93fd46869f8c8b4666b4d68d62952ec48cf137df5bcf335ba5f16592cfd1b34db3ccb2639cc1f3983e8b9b39e72679a46362d567847f8c2b (by decide +kernel)) (s 85 (k 6 8 14 0x1cb3c10db54f161d5d3d3e3cc8b279d6625ce45225ad1cb95f2f5936674abc7e9eb4acd137a75929b1447b0d1efc5f339e60f97362d71184d12d4994db62d51053e7f1d161faad0d76b6cd69f2ad0277bd723442d372d1838ad173ad690bf1e4df5c2e25be79b9246b82f3f55efb4cd9a27484b9ba5017b3e9d72fde59667a4c364ba90898754d7944df20a05cc6d73cb5e7c324b05ae6302c269904d02eab8a48979ad229842fc6eb58124533cd8573e51a0779e05353148d745ce6f3382d8b (by decide +kernel)) (k 6 8 12 0x624686bf9d12bde69969340f6db07bb3f182c97f203eabcabb782d8b0672a35fce9b536b53f24da35a53dcf862e6e21a6812158b69af5fc634d79f0eb255c7f6de223dd43ddac9cdf3caba2d865c453866834c6a4f53ebaa2944aba2dfadb229d170cfc603e4d104a46b166b7aa8b87183a5ebdb3d2c3bafc7c7f4a3046d6fb6896b538af4c4b8649ae6a479d17427c8b3c5ae3a9e8d5ea299258791c08c4b86a4df6d66b30de281cc92254423451aedb0f87e301ad3 (by decide +kernel))))) (s 85 (k 6 8 13 0x2aa6df3b178a1d6d9f3ad6734e6e8d69aa9f36c99c069d6b48f9e4faa84cf982df222dd1ad3f668f9d1694d02f165be3a937cc1292ad978ed6cbce2cc39ad7653a7cd65498b36531a17b586d43f1bed7c9a8d647f6d96ce3372d0bf1b3016d1732ed6269dfe34202d16f275a7a319a2c018cdae8a22dc029335b59f452e784fc76b40513e1da7cee7aabe7c69b7ce7cd09bad2e3ad14c3301a0d1670544c2b81a0d2dabdea8f360bb54ae2e4669c65575e0b3726b42b82deb2da5b6899658b964a9ca688d973d89f9c899d7d95ad0b45ba1ef91290259f40bd731994d89a51bf38b325be75acd6817475980d4b86b4c6b95ac5f80a548c555e0899d654b965ebc62930c5ca957310585745f94156b525af9e8dc689998d2da7505a6df2b56198e530dcc2aad7e30ad09833 (by decide +kernel)) (s 77 (k 6 8 12 0x3869676bd77f86e974bd6c545dab1e458306dbb1ee96291fac822dc68b7135b45973c503b1fc389aaae762f04d60ccd2cae722fd48f86f60a68b08616a4cd208e7699b305c6cb0de0b62c6bdc9372ee0b9e6b8a421f3058f73b0b573db71efccc8025b22a039ae4634536abf22c4a1aa97ccc735dfc2d869260297a2e21c759600357804e28359a48b0603e1ad33546fe742e00d4c7e786b4ed21b58b82d8186d31e8f14ef8acd6a2e7830681b74ecc1a75665e3e1e169b46fc6f9a28d11ba130dbe314ef8add3e7e1e164cd0b (by decide +kernel)) (s 97 (s 136 (k 6 8 15 0x2d4ef74996f7c4dcc996f7e176b82d4ef7af161b80f8b89a9442b1ebea9580d69ea9ad1a7536b32f12bda60b32c2c5229f184d2a657991a9d603a2d17a8a39d26e3cc867e394d96309baa5fc99b11d9a14c5b8d26d8602e44623531588649378765c33c694f3277d77ee6e330626d3bdcf6cf291d53ecf9c8ba4df3b13949979f065442e538c94924a9c8cd7cf7c32b3ca8f5af31da5479b2724854377aceb82c8b (by decide +kernel)) (s 115 (k 6 7 9 0x5533d137c827899f6a67b164cf72c5c345cf434e8e762fb2e749a35c2bf1cd7b944a24a9ba48e659332daaa8b60a068b5d985704eb38c2a14d9e65f0ec629f0646b60b9260f2e654d16b172a609ae8b (by decide +kernel)) (s 66 (k 6 8 11 0x4a70ff52a019cdb48f3870b52a6b74a377490c99f17eb340791b85b266a29869d5b71ffc0ce6f0c1f8c569cd82c2d96cde0362e8b25a3446ee921e2736098a62bf4f0f0b6da7358baaec62965e1e389aca63be6fb51304df695ef5c82a6f35efe165b6dd67aa5364c10b6a93c56278d0b8cd970a52f5717870dd1304c0675e2f9e8dc3814ca944211b2c2deaf3688c06090e6b25a158df06989ed6db872d679faf9641eb32c8b (by decide +kernel)) (k 6 7 11 0x2c96549e3c4a97c48d7f399647e3325b54038ac03b91afcaa5f19af322f86db46ba95acf7aac72c4e91fff8e0b0b35a74c35ab9d4d603a2f36ced4a0d2bb68890b831f1a7a47f16719c33f1964b304cb805c1057eb84e9f3a2dcafe7827bef993315af78f268d209b3e1f16c9b5b7de2bb53e5f76260a2076df77accb9a1c8032f3c0e1916591fd6ac5d1783 (by decide +kernel))))) (k 6 6 12 0x764130c569f1a5f87f160a385fabc60b1669c6f29526c41962f1e1f4375bed745d678c070354e1e936e989e97dc06e341be735b15e7c2de6b0d53da9a2a915e238a00c6b5a7c7 (by decide +kernel))))))) (s 89 (s 118 (k 6 7 11 0x316cec752e3b70882136362cd2eb7071720d245645973b739dac7e0f8744d566f35b65e971da05c262b99d6b5c9128d72d93b7aad96c5c8d2699ecf5bfc685acd32d22524df2002392e58499ec453dac36b85513a274dcfc6159f3b4c37262a553e71658c66c9f15cc6b5da7c637862668bf5c6205e4c319735495e642b5564057457ce09833 (by decide +kernel)) (s 63 (k 6 8 12 0x84ad7c5a268a28d2eba3ae6899d63dc1329a1a32947c683a39d67cda6e779bfca12042af340b66f61ad60b52827868fb5a6406d96b9f182406e8cd9f3305ba7459ac0675a170d1c8be88d1093a033e7097280ad8773e588c162e77b0f47693115fe7f3433c8872e6b42e470ce4d224e32ce13e672923e168d109ceddae4aebf4c9e124e8d150bf948cb3ccf09a4f06da477f65b422ada7e36e16c77fa5e58172423359bc088b97077926ef9e4980ba2bcd1e4b3ac07c3 (by decide +kernel)) (s 57 (k 6 8 13 0x64d3a1ef29a2f43268ad56d5df433acf99668bea9f391a8d3a86ea370baa6a877dd683442a1b98c1aedd89c73ecf371cbb2a3ec08f420562306c8765d65cc1ba52d540c08bd5426b583384ef0db272676952e6932c9940b986d62e7c16e3b415cf800b65b133af462b652769acb489a242a4b3ae2b74b909cb90ac4e12342481433043688f4675c73052249590ed611cd46956957644d16c96b002b2c76a938a4b166b5d6d000ade2cfc8b37344ee5966cb91b2ad30d96a653988b481dcb044373c0839ad0b (by decide +kernel)) (k 6 8 14 0x193413c7d173ac7b964f3279d67ce134704e94badb3789ee9a385684c135a27699aa1c6dbbe4b22f87abc7ada93779c72bd14eb0196d153ad805605aaf1faa0799735ea8b7057aeb592d6101926cceb8a92d0b553a03f684b9bf281f440374e92a9327545dd69340f24bb3420919429d615be6e90948e906c91204290b5c89776f09d775c960cc93aae95a01391be41ba0f578f924120ab6541b83e6e83493f254403d4f5e07066a5b2a0d85b832ae1a0d650ae8819a13d500cb5ce839485ee7ca78bd275b7f2a378b11f2e85a9af54ae52e580d4689e48c3482b02d1c2732819f25ae7552b5c996899021535b972342e36a297a1cf99a89c92edeebc2125db81057aa675bd065b68b066a3426b13a2440fc9ae39ae4645df3 (by decide +kernel))))) (s 85 (s 103 (k 6 7 12 0x19ebd2888b073eecbb796d819d6b4a2256136018ed2979b7a2188e6997a0174c8ad13de98b364805a47236913a2613616d76e16ade0c85b5dbf271b7f3a53ce282505c2d8e1b331df331a0c5a8eef409a14b48e51331b473bdf31cd2b04d11686362df2b93eeb4f9be6dced28916eb5f3785a754381831368a9d3d077ad0ac1317065b38e7e3 (by decide +kernel)) (k 6 8 16 0x9a2b44477e184d4384d8e30f990b0927e51b40f09b1cf1d53ee7a9a2e0dc26c0e1c73d60f1c9268f8b6f1dfcb01a0d824775ac1693710136eb8da0c09b1cf3917dccf359e3b168a134b368a4db23d2bc7cca202ddf1cc06c93ef02382cceb8da898ee0ccb31dfb9c2d8e0ac72eb16613569794dac5c19d0c26dd114730184d75adb4c62c8e6b5bb37cf1e88f932abcf9faadf47dad7229a2e658035a67a0b583321fa9b76ef45f53c2880cc26be43b80766451ce36f378da0c21a4e36f92b6817a5e4d01b16cb596a703bb77a266b7132e880ccf315dc23e39f8d4b153bfce8b478b4d868b116a93bdbb79dfe35a551f315af7b25ef4e6dde8996d0a24810c173a2e0cdb6c64269d775be419e14b55f0eb466b031ad6459cdf3cdbb4d6af658cd318779e733574f61b171ce0b (by decide +kernel))) (s 97 (s 82 (k 6 8 13 0x85a75d8f99bc78ef2906f08825f9538d8b09b2056873325994a6b8e5937da1de3855df3cdb9b499872d3c309bea75839ac72f348ff6de29bb239f8c8bcdbeb94fa9d54b73fae0cd6f83af8a1defba914b1e78a1c2ace6bb3971255a938e7c58e47bf085b0b58bc1ccd7196dc66b0668999aa4fb5d9e64ebf1c73a2ed2844149ce0ce58e6cb7af43d6bb2927d9589de439c28179ac8bbe7cb8b6cfe3b9fd6528306645c2d42fc7eb7decff5a3cf8e73ac784939addc18437632d3ae6b62d2b (by decide +kernel)) (k 6 8 12 0x18a97c4b9ee98b05bbcf2a5c778dbc236b16a7a5307c5da5ef0ac54b97712d93e7a1720e942ea4c2bb99950fb3a9c3d650f60199a45991ccbc4c840edd2984d90c785fabe4e932d8f0e6136419ec7a0f538a0cb19ad3ee0cb3c26f966590e0bc4aaa379ab2733642cdb2533c46ba3362c120b73698f01560352bb1a164cf9529678e4eb24f77523e6843994a1ea435d29e32494d820e649eeea47cd0af9e0d9307f0d028226f6a15df31c9572ee39c6e57f0fc7cb89370abe7994015e39ac19e3040e0512d65f2e175f2d79c1230415f7394eaa93f59af1a16790a4a6a4e385b50bed42fba100583391aa4ebc4bdabcd49d6d5291a8594db6e796a6c129f8f871cc8b (by decide +kernel))) (s 101 (k 6 8 13 0xf5824245bc3d6f9fad16f943d2b01b0d4519c332851cf8ffdc92b5223393ac291407e3dcc2d4671d0f12f72a4fd3f901a73afc775faa1e0b05daf1739e3ad4e60b0ad8ba19e79bf2b142b1dd9047575f176ac78575582d3251ab782d32e098b05aaa8dd0f62c4b2661b56fcae05c150803170fd7bbe1340d3c68341ba108c627db7782a33f1f0d69aab11240b06e743974f8f864cc8b (by decide +kernel)) (k 6 8 14 0x764162de8d42f09a8cfcf09d2cf23f648bb9ca4e949a9f077b16039cad0354f3a2b9eb7df3b2e72c40f8c88eb42e868949b657dca90b03ad3d4f803a12d732f878947c67784d09a8cc1688cc64dcb27cdf6edf3cf4fa62b31ded13e042dbfd377a33cf0741a84e322f86b4d16ef3bd17cf3587c645901e7ae21574820b167ad660b1629347d769a3e7e8cf283f19d7dce868d3ce779032f138dd2f8568c97af0a33b5a60f868addc06ba51446c4dcbada8a2381c2345a60c36e079b8219acd73c69a03afc685d0c4b (by decide +kernel))))))))) (s 78 (s 101 (s 142 (s 75 (k 6 6 12 0x1198c880667963d14463981bd733c88e592c29a9eaeac173a75620495225c37a16699ba0374cf0e888cd3305f26b16993a68b649ebe6709d235b44e9305c98aa2c0249625b93 (by decide +kernel)) (s 83 (k 6 7 12 0x39588578bc9a659eda262c9bd5a299664d06c964d32f9984d655e705934599ed42eeb19b25e16c968d1786ab9932eaaa795936abb160cd19da75bc1cf3f5c274fe3c9a0deabaf2098b0ad132b58bca06e2395b2716197e60ad3ae0cc4b (by decide +kernel)) (k 6 8 14 0x6e51815bcd58a7d3446242a77f9f4aebaac1725fa99e27b4d02f824baaeab27c16c594d826279e4fc9a2794dc1054492d8b7acf2e5eaf13e3267f4dd6f0c0ac3688f92642ae411b1774c16837a618d62eb6a9347cfa499e66e5c9685d25e82bd377a304fdaf9586c1ec5bcd43d55cbd52b9a9355ac7a90d9e2432a48cf1eaa334b72e4b5a68b4a3e59ba8cbddeab44615048a2de0969b5ee428422a4d45326658562df711833ba745aa586aa786614aa9c4d0da6464c9954bcf9325554442d93497ae128594d3af935583166ab7c956813c02a8dd4998d727d556931774c53e7e835a15f30f3490a7aeab82f8b (by decide +kernel)))) (s 154 (s 92 (k 6 7 11 0xcbd1ad1af0c61b04de832e784d62dc9997e9320da77bd79982033bac5227d12b1d6080bb262859f16eb0575f334dac79ad4a8270775a24ed2f59ad523921e25dc988cd69b7f48978272ed22c7ac2b (by decide +kernel)) (s 89 (k 6 7 10 0x460ea7837c4f50893c1ba8d8a7ab1fec8a25364fb76664d8a60ce498d39cb2d67c69b2a53d30311a4d49a0dc69993150ae19eaf1e8351566c544e73a9f1a26c62e466b74f2dbe24b32357ae6464d99b93 (by decide +kernel)) (k 6 8 16 0xc4f01591be746e15230e60b5e9ea8dde9d59e626bd394bbf8d19a5315ebc2fdaf0cc730dc4e59fe60e519be4d6a530acabf5916991b230acd6bd02f4660c1a744c8f55a59f20c9b5c81914d15cb30d083759bd9a14345e7d35781348ff1c8cf3b7896e91099bacc9d6f5ee47436f238bfad86d4d16635c8a07197ca14d7daf33f7f16cccc9fa52ab6c1eb404f80b373c923fc7b91088d339bd5c2d4ad2d4998d1efe92cfa92f362cd6bd76a0ce89e4d83c586dc36b975e625c845ac49aeab449ee6b2a4fef2ca178f26aad820f3622f18b39ac4a2fd5be56be961cd9984d5e04d42e268b3818a69b9b766264c9a6da26ace4b (by decide +kernel)))) (s 148 (k 6 7 13 0x2949af55dedb72b50ab37cb2791737720a6b9af316517a4f1e4485f5fa74b5646595641701aeb48b3ad56877ba62e89896e7ab958bd571a4d26e45758e76ef1015e315a25c934a68b4af30e4a2e995ee94c528b41bb904b2665cf5756e8335a5e98aef20daf3a2e2b50699cc994d85b77b3ae288364916d137afeb84d1731b364fbae16a6d267740af4b849668ba2e9f25dd66412e0b (by decide +kernel)) (s 160 (k 6 7 10 0x16358fd3fea19490e49195e68b345a4524e19a2dd3af381d9f4a85b43bbe6cb62ce6bd2438bce2b54d9f55f4c854901bc0c49d6da2ebcb1a541621f03f4b108067d65344097545cf92a799213f7f3379a6b579a4e5cd99d0566342faae0b (by decide +kernel)) (s 100 (k 6 6 10 0x9c8edb2d0ccd5564f0e735e2be4b317824e13f7d57a646e35cacbe27c9f542cca6b1ed34d9894132e663589645368bb1f04c58a941a44bcceb45bc95e41312e0b (by decide +kernel)) (k 6 8 17 0x136c2d20cbc2e745cc6977fada6c3055984c06765e241975d36af0556b8ae1363eb9c97936b8d3628bc466459d6c9f38d24bc31920cdcfb5d53ae8be2c4b9e834d9b1775c985b6290b4ef5e70c05a87973d5f398dbaf03e5fade6d97d79d7749a54acdc938222e4659624491ee4c4cd9f7dab1fb5a5e248fd226683688db9ed5acd69170956744e09b24c433d235ed215c93b5925a619ab34b9c93384f1f450944df322d5944c5994d8a925576e34521825f46dd749acc42e49d5762ba6b9c4bc93e1d962aecf4bcdaee47af30ef24e47937e952bc8ada6d97579c0ceb69acde19695e70769af35e6d7376492b36ab64baf2cb624e09a64e99ba650f8669b743d597d79c6714c596d7915ea48b1b8941e498905994d33b12c926d53cd0acebd5aa826a969b5182b16705993 (by decide +kernel))))))) (s 89 (s 115 (s 121 (k 6 6 8 0x335c590cb4e003b0d1120e4e509c934cd545754c5792e34d26c336a6496630c4fd75509caeceb7bee2fb8a00cf6a370025973 (by decide +kernel)) (k 6 8 15 0x49a89b9a630e69916e7454d1c66cff142bf8fb25f35545a54d1ab3c580aa2dc9d838a32d4db032a6d3509143187304db8b054a9a4d31f24489996da0fb0d1b737276678a615973d1bc9727834a9a12282bf4758902cd7b49534c8beed314c16685c02603d1a935571a55f5749cfb20edb4ff8cc61cc14ef73ed364ef8acd1da449126722c1ded3a372d15598fed36c24c7aa4ced2c70bd3264d86a658e7580f46a4d89da5db9505f1486e0acc726cb5d9d5e71a68dcd86f14cc6aba7877267abaa35e49c3132047269343b82f909ee6c530acc65cea6c9054a9bab02e08d559393b8a6c960008ff3b1312d1996934b6e07263dd8a79f4869ea8d7267c90bc6b92d6027127265cc7bb14f389197e48569980c047696481301e8e8b7524953d3c3311db15e0bc1bc9f2cb998d6b (by decide +kernel))) (s 107 (k 6 8 15 0x8cc0b50e7290dc6e99c956fa83b8654f0ee4da0146f94abfd5cbb5cae590f09c960bd40ac4267a169a8ab7e8c7dbd56e0cb9fa4d6a1e8ae462b67b5aad42c187304ba68bb161de06fb68ba28d10b25a41a9c9b8d19a4dea801962c19adea5ac32c7f626607a34593a6459ca745b34563dc9b538c06c9f02dc191b905709b250f7ce0fab19be99266b556fd2c9ed6d345bdb34ec964e131a703557260c39b2d9f6c751216e991a685bac52a5a9cdee4dc62355a1dd572bf4b5772f2058ab5d8890d972bb2dc6aae7a1222cc16b93c1c64162b0593e9d97c0d311c0c2b65f2202712152add3b7c022d558100499dab8c8b3c1c66cf8cc33050ee34e6f749274654d0b64a1ee7da94b57c1b9304396dcb6c306885826439e33b5b9362ccb (by decide +kernel)) (s 109 (k 6 8 13 0x1b9c0e3cfebd7fa81cb8238a0482729829179afc6e5824b8e7ff25277c578cd648d9a939cb9e0904e539af1fabd7058ace8d70024c99b312526b4d140e6dc66b3352ee75584e97d7e06cfd44e6caa462bebbe719c3824abf6991d588fa78a77fad760704735f8dcbe2d92071083445f2cb25bc7da40621c6c34e9869d5f24664d32a5f0745aad73d3c14f92acfd497246864de9ba43bfaf5e07aac27c5fa546d162306d7461971c38a0e57f40e245cd19b960b27a3ed7460b15f061a53569873fc973b660a0d8aeff20df639f07a4c9a93e06cd8b35106a4364b3773b178b16d1ad9be9345c8e3344ccfc7096bc28abf17f520d62f4b3532e8c1025ab3 (by decide +kernel)) (s 103 (k 6 8 14 0x3daf923de3c4cdee5ecd15c26c5d0d63f86f93a19a422b1cb9ec4945ce1a93058af21f2430552f8349b800f140a5c1db14feb86e5f578f1e00f6f84a3378059f466e3151552e95865c7d40cac1f59aca91c072c2bc57000b9c7238a83e58314c398640f220565c96980dfa49c8615c33dcf0150adabccd7c92d8054e28a4d88b6a97226e607aceb36983a931562f4b89a6507c15932ee514d6bc61cc699ad3dac41cc45a42bb4a974665b4cbb3ea3720faf73be1274c5c7f3266b3291b25d4c8c9b33f1fd6e4cbb25cf11897cb85f5749af745b0cc48635cfe7c166bc0b980d1623299b33439b32d3334c8c9da42bdc88e07e345a65070bfeb124ce1783a9e934c9d580d87a3 (by decide +kernel)) (k 6 8 12 0x71a1dca8b69d4a4b8438666a14adcc6f94db45a4daeec41de1861598f3b49071a4525c936494d93e5b354a1990dc6e9566d7c33db147b42b62f69a2e6b5329522d497236d81de13a35a467cbd5478658fa39a5a018268fc5d15ded935ad7162b2544b64a64674158f341b88beb67bdc36956094d6077993da125263b74f1223ab329b85e4f91a031db4903fd573a4db3466c5f67e814c0662bf1f7cd88062583e1ad3 (by decide +kernel)))))) (s 85 (s 122 (k 6 8 12 0x728cda2f9346b99375ad5cc8658375ac26aab1e95d781d68c983d7b1e68150f3ad69e8d9345d96d67d79da56be8eb259f2e6cd5e7e92cffa56bf56d4d99be416d773a5aef3568a897d1342c6994d307b4fbad114173144d4baca28d16ba221ef37af76011d2279269b64884cf98b30e66b4afd261a7dc18c495da9573a162d15e3422d16a2dc60d345b0cdeb1498c16a1ad1ee87b0ed92052c703c10a5799d6b4c2b (by decide +kernel)) (s 94 (k 6 7 11 0x55a743219a0dca6c32eb784f8eaaf4b4724570b71586aa3c35af5d13a1b645a3de0c557276309ac4673a1ad7bc1895fd61cc96c5091c69930e26ad7063d09007a38cbe732d5956c2689eeb44eb3629b55a70b56bfaf32d78b20986135a8d6ad60b529896b86d066f4c7d180fab (by decide +kernel)) (s 115 (k 6 6 10 0x1ead41c5520dc64cf89926196a7a58ed3ae08a24c1a5ccc60304ce3370bc1eaa5cccf19a4049d5ad60b77be4b992584164cc160d35098e5cdd6ad41615d13 (by decide +kernel)) (k 6 8 13 0x3ad61a7cde6ad216f90e5666f8cab0599f34267340e7ccee0b4e996cd6c4c537c6231aa8304dd66b0afd229ea01b1c4905a35a6cb74eb5078cd8acb84b59589e9d0f4273923b5793a81d1ad3f676ad7d9f51d61c5e6771a242cd16931efbefe378396e4ed314248592d0e14d15b67df3f233b4d0eed34998b33e684cc6e8023973af1ac46194d36e6342b8a31e6d7233e66ce4d9cba8d2c59a6fb8961b5780361f0d69e0d33e38f85e962fe0a4da68f7f38cdf3957cf9c8d05b65f2e0d86d3578495ae46b16b391b8452cc61cd16af765a630ee84c149b8cd8ac15f307996f5be412d4eef7cc1643057af4c57058afe5f4fd8432e6c95a7a2c98df69d353ab96d1e189a62c5277356b9178c92418925de97c8c7f5a4d6af24acd8a488ef69a04c522cd1681328c6bcecb66905ab4d0acb0e744f6b (by decide +kernel))))) (s 97 (s 80 (k 6 8 16 0x3da7dd56a9156b574a348a07324970cbef2180d2e3d30e8b7582a5e9b14c39b4d8cc17192e7e5a2d6a8261ba5ab92b7c534cf9643b1fabe5f315debb39e4e6a9739b94c69ab30e72344450924db3bd6659ed865804ab7726ab62f3a1a69362bcef5d1664e269e4ab0bb924690fd6d394d19877b50efe441c7ea0961e27cb2dad5c3bc5356c97ae43b58a3dfc228eb5274aa5895ad9243f1d8e46f6556bd32265b4b9877f5af446e41c6aced4b3ed54b15d2905aece89a56ae55f91a59b526e119e574b3569bbfd477644d26a4df2eef2e745ad3cdbe0a915a182a3c8844a338aed3c3526290612e74cd67455459576efb49523365217dc46e374c65ebc5310e98ad16907fc1a7197cdeb32c8b (by decide +kernel)) (s 94 (k 6 8 14 0x18ab74bd6824aa0dc8b35aeb47bbd79339a34dd6a1e3dfab34866d28cdc1891a2d2a1d3d6644587371a3ddabd28b1c22d32ecef596d312719a471e653458f5f165b5c182da4393a65d265bd645c56290cad3148aaf3f4e3314b532cc2471a3cd2b349de65b97be2b824d116159cd71b0c23ad312c4ef123212117898f869348fc754e1786f6019bad238f37adccdf3b7a9abbacd603726536d255de859c6497aa4c89ab15202922ccb55b178720b1a745d650f0271f8f158dd3344596d23ce6f167368bb0a4f73d35ced5e29837d9af47390d59aaa5eb4a2cad6b (by decide +kernel)) (s 122 (k 6 7 11 0x735ea2fb4d16b4d5d809f941334b434df28cdab84d1ae1344747b0f7274a787322e521356b19a1dc7b8320bb3341be9cadf255a9603056a6a5d68177641316c35d8d4cf6bd60375a2dcc04d3e41372f78b3318cd16877a0d04348d1a995319b35916eb40fa95e314108b3ac2b (by decide +kernel)) (s 115 (k 6 7 12 0x132ec64d1e43ddbabb9b3c5431b912b35e029054ac2bcac4b161896d0241361ae4cb9eadb0bbad4174580d13c775e065daad15745a3b86935d176ae99bc86e3dcd9ca84ba4d82c2b22e96536dbf3eabb15c87d969a55ea9ad0b049bcdaa0b2ab30c92d34cb3db045adf6f90b32e761d33950938fd65cf572f33ad705933 (by decide +kernel)) (k 6 8 13 0xab48bad2ad2a7e79245277917334423109b53b4c51a8bc8ac93545343b865483ba4d3bdabb27ea74d48cc8b927e955a4dfcb2e693518144930bce94999ad0beab7cb2d2e6ab4c1716adb60382d36d97e08925cf94837924d71a8459f2add66c8b39a99319535224bba9603218e695a9158cde600f22e6492eeb505b2d7c8d72ad59f22f956f0190fd9b0d12f14f982d96c9782b5f2cf6b11f783f999edb562cfb90c999ad24bd38600db6f811c9f525083ad3ee844049d64c41246ad70580ecb (by decide +kernel)))))) (s 95 (k 6 8 14 0x6aced0bec72350f46e29301dec7b5ca568cbf168a65f6f14b1e680662b682ddf236c5df9591fa742ed693d7b0e680675896eb4b817a28a7abceaac587714e8ecb45e5f38568b1895160d86d9f8357cf4a640936dfb0c3b7470482dd689365661b0c1737180d55ebe2f5e24d1baa5f3581cc982e51c6873c4b8e8b6b726ab8a5c3003a5b3b8d01a0d5675749c00762da9c506586e9d09e9ae0104980c1c64689303d96e349ae4abfebb225da9893bf4ec3019934af12e237ba43f6fc4d575e351e5c2b33266b5180bd5c8d3a71f2af18f8301897c3 (by decide +kernel)) (k 6 7 13 0x99dcc11692faa0da0a56eb41295d56aceb357f2401cd4be869032eabe2e92a40496a13aacacc88be1827328b6ebea3261e9c176fd38f3058fa729ac0e9f0ccb84d09ae3ccb1c860f8f5589685da8297316f99b3f17a92ee1936f45c335b67b251e1e0dcb759bf525cc19e289755838bc78a12cc9b93 (by decide +kernel))))))) (s 101 (s 83 (k 6 7 12 0xe9a2e1c3a667aba4ccd0a460d0cbd1362d169841891638ccb9a99c5865ce9896e9b1b51fb1ad4d39aa99712fea11af44c468b51fac99a2678258d33c96198a844744f269b03b8b35ac56b0da27894ae25ba42f99a34fadd225deed66a309692fc99f5c4d32e4c12dcb551a797d5d33ca309827e57c3 (by decide +kernel)) (k 6 8 14 0x76f1eabc4aa4cc19d8d09a63a1a2f802f743125aadd1c9ce42fa4d52ad0aea9c67ef9c856041a744e12c75488e12c76607354f1f19fbe879992e2b4a2a78f350e024ebfd40bad29431cd13154a0560979ac33af25c16a5e4d15b2454b2c9a3ce098cd13870c8c36e9e695705f9341f83cc64cc19da99c66b3363ccb9e499b939c972830370e05e64d50e2ad13eeb2662ce7307aad59a3266b68b85f5423548913341bb39cfd4e47944c59993caf73dac33ae94cf2ecfa452cc23708b57b9d372627d0e16d64cbfd679bdba743c122dd664c4b74ad289ed79945a23c53ae25d56e90bc38a91182d161d392d0b (by decide +kernel))) (s 109 (s 103 (k 6 7 10 0x142acf91a39660912b71a678ef4dae4814bc16ad37503a5e44ce6a5e0725a0712dc7235123ccf243120312c117fbab0039134af6ba1c8ddbe46f823c3cdc915c6d3ad19bf4bccb6910d981e4056959edf1739d681079b0d9ae44c06817da32c96d1dc625993 (by decide +kernel)) (s 128 (k 6 7 11 0x94c544d04b9ecf9ac12214b0aeb6c9799a1ca6cfd52392db2126e35afa99bc1944fe691c48ea0cdd458f5dd47895bab3330e3a180d57992973dc482bee993335a2024c6b98af264b4c51e0b82cc9a755d551024e6b81b448aeeb5cae43929338cd666e3ba6c5993 (by decide +kernel)) (k 6 8 14 0x31b536eb03a5e7b40e3cff2037786cce68315f7b913b2ff204c4b04480cac8938e5680d82735b598c1629c72afd475cbd540aa83cb1217228e303a64cbd899b4cf4cb6c502973f1f0351a5538e0b159a8d32926d0aa65ccc7b5ad33cc5e735d3049a2270b4b998a1b276f49a9376b0e729066d516ebec6a9a790edb2fc5335b479737180e899a967fe90688f2609738254b338566a6b47e00b67a38c6ea9ed7ab679a9f7d241bf5ed735dd339ac4246b14fd7eb6693770259b304d1374854378a24df2827156366b3199304a9f25c973d0c2f09a7348627d1ce9eab9e89a973d0dd5cfe17267e26c9a2f42a9b160335e1b74c99d8d3396d5c98e09ba6ebc5f63439b1664e0b (by decide +kernel)))) (s 97 (s 83 (k 6 8 11 0x2aad1168d3d506e2ce087ecf080641a64b4c900c7259af1c4ba4a00eec37f26c92715c9c124107b318adadd282067cdd289730bdd3d4e10be2d1a08d6b06654f13efc214a7b3058af48d721c901294f67b5c2d310c35ae493f649d578664da6a1d143b01a67de066be3b335cc60884147c2270add4ce82192641c7b4c54d64b993468f45c684cb6d1fd35c6431a60ce6b (by decide +kernel)) (s 103 (k 6 6 10 0x1a82dd3d281242ab1efc5ea8f04a4b4c8ed39a15a6526957d9965f0d32e79ad69a67820c07591efc02b55000f7255e405709a22f292e6b4f6b (by decide +kernel)) (k 6 8 16 0x354c83901a674b16dd7c703aa753b5c060cdd3c79af5932a24645664ec689c1209a6e3df8b3269b5026d64fb3f24ef73629ad301b8e32aa65438a39b4cd547975ce412a5fb9c6628cf04e97e4c13dcbad26b8f29698274fa6027eaeb5cb8ec6798bdc1716ba655489359e6bb9a917c895de998f3a18d3dac86cb479b78771cbb385a7366a87b7fe5c64309a34404046a59a4681dc7bb2d81d281d334394b0d41a375f153c449634e8b0669939b343421d1dd27c85a3421d1788002f21d680d9263cc39ed6f9bae9933d0d540b957b1a35d26ad33135c8f13e63b48ed5e4e923d3375ae9bdfcd10eb98f371a1339b2b4c607e3c64f9ea8f704fb8f2a9c1f2991ccbafeacb47954e68064371c2073ef0355dafaa34d269919f8664d469f2126394c36a34e8f92ca9fa8960cd8b (by decide +kernel)))) (s 89 (k 6 8 13 0xa354f620ee09dbe721590f10e1af373196d350bf1119a87054af0aec9cd72315a2715b637c957e684e470acb22794d930e62cf1619aae5039439e97c9f261c99ca5a880730f199becb159be4789145311c967cd15989b6cb45b195f668e57e012e126e7b4af4cd47d139597321c241cfaba411a96f913917caa41a6949ef97c8d3b2d12638a8fa2828e34d4825ce56fcad0998d10ef19404ccd29926e5dc38b45590ff21de10e08d4b652ef0c7c971062b4c8c911e8d86ade63426aab7c21cdd344b4cb43988c8b2a60cd130dd002ff705b2ec78b49d268a0cb899fa7198c92e7338f7b2125a647e4917c3 (by decide +kernel)) (s 85 (k 6 8 15 0xb66f84554b31dac1fb2d41c1532646f062cd520b5e6c8c4a10278aac8bc502f5790d3682d19ac5c4b5e7a92af2319b03426f37fbe36326f8be5a3a8ec909b91faaecdd4bb90eab44bd6550d334774a1f120149e4d2c468ef6f5e34b3ca78f9a6964cd0998c198ed64c919903c4cf6017e3240e7830713a64c14da8d83ccd4e6365e0e6b14c539f67ea9322b06635523d92679495e04338b1cb21bcd43f9d123d48c690cc62cc1d562ae961ad4fc866c8f06b53cbf80df39e2b100965c640bc139ae53348ac398c56e2873c8f8b34267cc551d1c562d0ea81abc1bd9666a9a6c52133ef65839af9469a152159f7166858cd8a09c8f05a6048c99ed3db7cf3260c991e87c3 (by decide +kernel)) (s 121 (k 6 8 13 0x665ca4681c8b3231b97d91170479a5799cced1969b406c308b718965939a43c488cbdcf10ed3611c0695839932c14aee312eabc6cf35a67dbe26a270156f7bd94570191d94c036cf1e286629cbb64d6459960aeac08b0396529865c1a81ea360ed1498d08625ad34ca24f68f74ac9264daa54539e5b8c4b3db493a097a342ce6cd42daa4a5e9d97297a71550c60d1f80159b631e6b549c063cacf68f78a09306a70c982db7dae968f71238cc02a926868aaa4326578312c8743 (by decide +kernel)) (k 6 7 14 0x23758774e73322b4819339d93c3bd3ecf57dee41d0c9d31a6650b9094993b2783cac26c2518ebc223c1bd74765c4afe2c48f9d97a09009cf1e8ae403458a4ac48c9eac555685aa91c2f7a54b132ba240685bad02e4701acc01b77fd30e46e86268b778d3ab699401af4c09a16f4259a8ee74b308bbd3a8eff2d9e64542b4501e560a177ad2ba18f3 (by decide +kernel))))))))))))))

end OMA.MixedProgression4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H4 :=
  OMA.MixedProgression4.closed_to_case OMA.MixedProgression4.closed_root
