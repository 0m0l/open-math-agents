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

namespace OMA.MixedProgression1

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

def initR : Nat := 0x100000000000000000000000000
def initB : Nat := 0x208208228248208208000000000000000000

def palCh0 : Nat := 0xd7d6d5d4d3d2d1d0cdcccbc8c6c2c0bcba8d87817b75716f696866635d57514b45221a181612110e0d0c0b0a09080706050403020100cfcec7c5c4c3beb81c17141310cac9201bbfb6b4241e0fc1bb1d1915b92625b0ae1fb52abdb7aab23027ac21b12c28ada8af312b23b32932a22da9a736ab9f372e38a0a493703d3c2fa3998b34723fa59e33a679396c6d9c776140a1989165643e3b9d6b9a35737d449260627886978c96424a904c7c4d3a7e679594846e595e85475453807f7a4858837441565c6a5a899b43465f5b494e8876504f8f558a8e5282
def palNc0 : Nat := 0xd6d5d4d2d0ceca8d87817b75716f696866635d57514b170a0908070604020100d1cdcbc8c2451a100e0ccfbebc1c05c6ba18161412d7d3c4222013110dccc7c003c51e0bc1b6b4261d24c3bf190fb8ae1b15c9bbaab925b22abd28302cb0ac32a8b721b31fb12eafa0312338b5362ba227ada42d9370293c9ea7a92f34a6373dab9f643e9c6c3f928b4072a398a59a4a998633623996448c5e3a4c35429da179906d3b787760947c6e735897655c467e6191487d6b568088954d547a846a50745a4e594147534367767f8a835f9b8f8589495b8e4f525582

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h135 h75 h141 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl
    · exact h104
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 75 ∨ i.val = 81 ∨ i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 ∨ i.val = 135 ∨ i.val = 141 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h75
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
    · exact h141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 69 (s 147 (s 114 (s 101 (s 131 (k 6 8 13 0x2285e55f8b97942bb2d15171b2ca695b1ec68ae78ca9e54d178acec31522625b2d6252b571992f5469ae6c734f8b2d2b5c9a44b2014e36b378265b2d1c5226aa75de841398971953f2ab96aa78916833bd4bd0494a65ad2cb619d6ea6cf490c7b9aa9e246ae8a082a1856993bd09c5a2cbc5ab01685765a2032ac0b45a1ad5d0d00c782b285be3f585be3666959a4805369afb52ff1b9d14039e49a290f54cb8516d01d165392d331b6cee1168a64980c569d792613f1ba81c8bc8f4b31b2d627ad6ac06b1e4305a6ce96af9235e6c20d340096bcd55abaad8d105ba580e46334068ff3392a00e5449a48a9765c57437f26dc87a63d2f33444a4b59be24275592e510fc6a3 (by decide +kernel)) (s 125 (k 6 8 12 0x2327c3214ee473bf192c2b63e6533a2cf2210c6fe5e2de597464f0e7cb241586d866c3f2d972f41ba7e29585729f3ff3e7d2ff38ef31867e5e25182b4ad876334a37200d97a248d3e70a76a4348727f965b71b48decd6f9e95b0c56f912dd3d4b04f8ecbb198df695e0c30af91e67e992fb46b8b2af06ff013a6438ada6e5e6922c8fe3f5d3e4f35a55e1bb5769f3d4bc557c93a4300fa78562daacd9a290f46a3 (by decide +kernel)) (s 119 (k 6 8 15 0x14951a6033e385080c2efcb1af02f97cfb0c301d65af3c9d7e196ef6be4a46a378b997e4819c16ea8de36bac15ded5ba9d605ad72a67e5f2f960f60d78176b7c410538afd3e7ea48be2f431476a336123ccf8f53979103351bc4451bc18070a490f33a82f95ab91506dabde8fe5ad619042b2b75f3ceb64b25923deeb3a02c8b8ac87490a8cca93331a2fa81dc904d5c6496f801c97195ef298da3581c8b21dd73352910418f525f966b6361e8f97958bd5b27a2de2697e74da94a5ba21f4d32dc46ace80bb593d16f1079a59d30c064b27f9c0b0b9485252d5ba9324b074bbc9053ceb8aecb (by decide +kernel)) (s 115 (k 6 8 14 0x6a59247426c1d4e840af3a03d6b84ce7736f8cbe2728f172bce8605fa71726ef3ccd83382e532a65b1e881f2961a6d2065b1eb5f281eab5406624f0b4c9406c13e54f5a6136a77cccfa831693ce383cd96abf99322ad730a65c78433a1add6ad3e2c06b5eead465d8e2bb2c5690aaef932df255d69b2d0d5e6b9a1abceeb6aab92afe60c20d4d14d84079c56734abc52d71b58288db041451ab456c33bad46b0dabd5a956a6ccab4cf861259d3a9b765a7460d5ad2308603919ab1f16f90287565ee8ab8b45d5b65d8727951091cad2bceb8f166834cf06b977e53576ac703a576365cbc29ca95e86c9392dd3b5775a2bd0d68330ae19d1b0e19b2a2a5688534cf8d25ac908713c64bb1d799ada3c3392cc6e3 (by decide +kernel)) (k 6 8 12 0x2e082233b34dac96672143e5a5abc28ab7cb912d6beeb54b313bf28d643019add5a4cb8bd085a0ccab65757a31640eb82c1690fdb64c70a39a74c8157f979abce0bb2d97c18e715d34270bd608550e7225c1942f99d6b5816836f2058a9568d9778bd002d113c67e889f4391f884bedcad13ac19c16889eb9e521816b5de481ad8668b85c6b44c609c2fa4bce910a1c8c06a3 (by decide +kernel)))))) (s 97 (s 127 (s 143 (k 6 7 12 0x69a4750d97abe7495034d9167d5f2d3043546db4cbaf7166d4de68b70215d190cf56131af3fbb5e8eead4d47497cb57b0588cc89d2469f2d451bd603e4dcd1bd5cc6fbc9528d5579b4802b603531672cd66952cd326a765ea3235056c1ed4eada635866981b41eaf058d7a983f531cd46f5f96391cf562bb73d78d7e36a9b5f4ff454a349a591ad43d763 (by decide +kernel)) (k 6 8 15 0x66cf41bd5adef37ea5822c24db2f460aa209b5c72391ae87039cd07ca32557b99605d4b588df5b3af7267a3c565aafd959e5929fafe6f5f09818150d6b94fdfa375a5914f3702e87893301cf32e70a1c7cd961269376854f53c01d8d8dad47a1fdecc58f97c9334cd96f4a3b1b0e73d7acd03cd9d7ff32c8debdc9bbd3536594f572cc068de6348b26ebdc5207c53d603048837937649570b46f7ac47095c99196ff8ebd40326fa9a482ff300bcdebb18327ad75f0932c6f04c60f5ee34cbb1af72cee7aa599646f11c0d1aaeb42cfd60881be1255d81bd8174382c33ccc9fdeefc8b70c8d6ab634cd853aa808bc6b2af69ca5690410de8e4ff07737eefb422c46f5ea72ae86036862a00a65906f25fe502d0d9d96190a532c2b03314aa65f50d68c52af56a37afcb (by decide +kernel))) (s 115 (k 6 8 15 0xca21a8a8841e834829269c15716aa0c11734abdcd1c8614ff3d4d3a972a9125a6d5eef5f9b2d46ab275590f5fe50b9651ea6bc82ecb1adf2438f478f92dcfa9e3ecb8bd69c292d82ea20fb510e72179952ca4b5ae32c993b80caf06f713cc29bed46665182392ea1be8fa91be479911ab559a2d06f3cdc7998cc9637cab8d79c16c92a02b7332b4e5255b8f8b01b287786fab43b8d7d7bed73defda80cd795b4cf1eef52365ebc53d7955d390591af52f4d4a1817e923de5ab03e53391afab01be779d7a2f91aa1816b5913 (by decide +kernel)) (s 121 (k 6 7 11 0x2c81d544eb97a9381d19b73048ad920ffc5823f3853e4f5485a2c9918df388e0b21866441e67bcddee0de0feafeb468e4782d2ae1bb65cf31c260eb58b075a166d94a68bd5058d78af507e2fdf0365a34e4554765bd7e960391a8df22bd7c2d2afef81ad0a5298a0c1a9180f1588ca55ca68757f78a4aa8e340382c0b (by decide +kernel)) (s 119 (k 6 8 14 0x158be52b5a2903159929e30c3347eef2301c65b6a04aec991b001c2433d4071aec3e1952e336fd64cf7e6e15b4fb9b240ba1daf771ff9adea737eee13519d55cc6b11c16f5c25556b95daec794c8de6cf72c90100a402f64ceef6db7b9b40c90638eec47160371aaa901eaa14e1385ca6841e5dd0a496b1cf7014c133e215aa7f40a5dfa60660b8bd7223c614c9580ae9ee2b61b8b0c13305e2c86032a69340f2a667f24c92d8755dacd54aced01e6881fe193d5f1382dd40e4dea6a9fc5828b71a82e2ba4b5f49321198d1a13e9efd2942a326cb04deada705f13c2ecb (by decide +kernel)) (k 6 7 12 0x5a0dd152bf17e982fc6d8906033e79561f1603469bab744ce09c1b4391a8c369b1c69fa95a7c586482571afd70b8f15a2dc6b11ee52be1e026ff58bc495dc469732adeb06d0c46fe449e16288c282ebbd64b98d6c9fa9181703 (by decide +kernel)))))) (s 121 (s 91 (s 131 (k 6 8 12 0x14bcb94158f005a7284fdc8f7aee43dc9d736765bcc829b02fa8da9364aad77361174badca94ad5d922382c4b55526bcee6d17a64aa88096d5129a16336ab8f354e900e460db06fecba81c575894eab1270eb734d66d08050cc6a9326c333cb170175c6b11ba8f77501e970344aa4c60ad40ac1682d866091085d79fa72955b13f48aa73abc56af31b6d6ef27d2c07e3c5d20480db2940480c8b1515e26bc85b0cc56183cfeb4da2916273cad96b2dea1920b26c8923eb9b064a533afab (by decide +kernel)) (s 143 (k 6 7 11 0x2136bda19668b458be94385a132c85081dfb9c5bd5cb3f249bd7fd7058cdb0f8dfb9a3dd6b1e43eb067cae554a91ee84431268b4df5345e97caa9e596557cb847afa53cef9a277f568a174381de42b9cd73c0b31b29a2c964b21a26aacbe5586dbc81793486c4f93c9c2669c2e14db854428e25ae4d86b787293610feb35a57aa7eb6cf55d3b9a9cd131e9603 (by decide +kernel)) (k 6 8 15 0x106824298cde3956f9870bdcc17296eec92ad6b5268b9e0903d1667c57a45d4068a0e8b05069328a80332af863b56f00292a49a0c727d7058d7d5aa8509495b9a1721f8f96fbb1fc739a7921fa4465156b5bafa4b980ce6a6d3bc29951e41bfd7c93382bcfc11f8b4eb1c8377af9590ed5384047058968356f825542601d795abb171e750de8e108f12e0b750193375039e56b1cf5e0de0bba6293cc135712d55e9f2f2f1e0fc2635bd7e900f92e52b16b5d6d4139b2dccdeae0ba181609c9d4799c1347ee618250b7aba18d79341393a8f3185331a43a1bdd7d4d5742c9d4798f17b355eafa2db6bd63590c16a80a74f1652eb4008c4974e199a5f6dd71665c2c964bb75cc6b2ac46977d52c7dd364bd688e608b825b942d2ae16f28fef96bb6ab84c6ba181703 (by decide +kernel)))) (s 103 (s 89 (k 6 8 14 0x1d506f0e16b573bd1aeea92eff91865ccae16fa9930a7dbd5a5709ae672b1e76358e9484ecb72306eb419ea85e99fa48bf4f970e509785a77a960c6a72923e46d9772b53f59d975ddaa032f9435aff259aeda35dcb3e7956c6b1da9452f538245f049f2fd5d763e40331cb378225396f9e10e453783708eabb743819646fe2fcbfdf87435284fb7ef4a7560ce0bd1b8b5cd1d2e8d1eb9a535cd77c5bd5c178ad790f2ef3791e7845cf934b2452d2b6003 (by decide +kernel)) (k 6 8 13 0x35b5c60773230c46aab134272c529b52b34f641903c5062d7958964a6b0500b3a6192f0adcb22253572dab34f06aeaa5ca1e2d32c24de6d04acd2aa0b6064322c4b0a75921a0f96434bb290561ced40597b2ea9e64d8983056813248cd6d9725a6b5ca8dc06ae64f07697a19701841ac192eaac7f3322cc68c9d2911fcc494d4c11fc944dd05dd0d126d0494458967590d0a4e4a78975c3f6d5e97084df2e2550c86f50725d98b822e72539916ab75c4f1a3bd93f5c664197f2fd4f2b4f4d2b4daab64c9304e581a7363ed6e0e13fc8864598cd506c2df26ae7294e0b1da6b59b1dad5a9565ea4253818ed4a5ac5307a513752a5521a4a60372fab (by decide +kernel))) (k 6 8 13 0x2b68f460e359e755b9a93b573a97d492d1689822e0614cb2e5c161ca6aa07995552729eafd5ba909e757aa81856eb47b8d563857aa67b97d5619642bb27c5aadadef4caf7ac37180066ca0cf5064f3eaeeb6bbb132c13d50154fe8eb81ea68f700df8ba6608f7ebed37c9c8f334e111803ea818d62b573d5ab4786ceab52ea0332d83375a00499a4b364f5699997991ee0356f5635c8cab (by decide +kernel)))) (s 125 (s 91 (s 115 (k 6 8 13 0x36648d99ad3301095585795ba64db0ca5cadd0c55f54f47f5a362ffa9a59a37f0167a98ef23a9ab555e394321b6b62ffa1ad122cc876436c9d7ea6c8df4ccc708cb1079d519aae03c5e033b8668983a26e86346595aeabc273264f323cfa8b2438e65923f16bcc8b5cd0d106cc8556a4040ee69a56bf16a4db237ea569dcdd22f3a8a5d0db9b943a10e39ea4a9c5f5655965335deaa4814f06c9256ab6da5df30bcf466378fdef1b497e2df8655b0fb3b4626b3af46c223cc29b65cf203def363ea8e6eb496a9872ab5d49fafadd7b0b4dcf85a74a61821f5754c06a91139920b4fabe2ecb (by decide +kernel)) (k 6 8 13 0x2f3e7ea252afa3bc977f3927abfa61b44e892ccf35cc57516679fd32e659e3ae62b8ff4e4699aefa0b35df0659c3fd32a6bcf9289cae2f449e6b8e5f5655d4d2dbebaccc9ee728a4c86f1cc397ab13e4f534beaecbb1b5deaa4867e485f29acd5cfab24e8bbffed92f5c5ae16f1fab6270b6498996cd698fab4b61a2a42da4791e36957c1f8d26b5eb431e701a331a634876eb40587fb355c19f257991703dcc9e6c86ed9005188685331b0e6b (by decide +kernel))) (s 95 (k 6 8 15 0x1d56be2debd6b7510e3a9bc73483745f24a6cc7192881feb0d6bda6934c12d13fe51895b9fc7835cf8b56beadd56f42196dcc97af34c325ba112b8da9361988cd209b0d9ad13a54f304eb10e0c2a70266c3d19a65bb1c4fe9f4e8d2b64cf78cad38b5eedb7c875baf53eae320b24cd5cb05aaccbb2ed3d7b9e940a65c36342fe2d8655a2a5f0dd802a377260bb404f9db9a661b9aaf31382c32af8b45ea01a159e57b98e3688e86d529ecbe5cb9a5b0ecbc2f14bed41867a0dd1a960f14a6cb7cdf75bd070fab42d73e7e5e8a97b0dd506dfe1af2c13e3319a756ef796eba403a563f0ee6f8c4614ed6d7425f6a97996a5d0df0c38dba709b94e36f1e09b2fc66345da2281fd79a2c33c51429b0c476aa7e91570560bdf8bf5d2b2c55957bb332ae1f5783 (by decide +kernel)) (k 6 7 12 0xb523b2519c92930681d124180f3e245aaf7fa79c4e30a773512d9a66a58501f5eac6b0c9b39be66af61e679bdad36ec3b26193673761c32c9b2482bb5d4f56a441b15a265d33cc80d3a665a9eac6be2cab0daeacc7206d81b8cb693307c836c0c6becd57d3db84029c5a2af72a40c199dc6d97638ede6e6792606759254988e6b (by decide +kernel)))) (s 133 (s 103 (s 89 (k 6 8 14 0x6b94c9ae78752855e4322ac3b59d26d97393fcf0beaeb2b3569f170b44b80d4ad0bccfdf59cace92bd6cbe33d5abe0ee6977ae28f09dcd567a88db8dd735e4339385f5759e2cd4b92dd0bc552bc905e4309ba5cc2fab01b85c59a9725ba1629baedf2416977c266bc76236f09ebc6b826eb44ba28df3f3cb915a96990a1e751647895e0c17af63ce6973c2f928358b87a9bb72b39ab4d2b42e535c2eff509d8f4ae2cab6495a1777db85992e6ab04ae7f5fad70ebcc8f0bbe670f5cc49aa82d52fcbcce1c4b92786a9c3a9695993acc9fca956887a5603 (by decide +kernel)) (k 6 8 13 0xacaf08baf2c86d23c4bee62b87a0d52629038365853acd1c2f3c89722b3d424a4d53640af30a8614fb9e331c85352791bdf563588d916c0fd4056c7f4cf1579a270969f439126008b55a9ac50543b2d460a9cf2014ef59af5e0f5237621652bc66ab558b20169c2d53c934a22f075936e750b55bc2d62e029991ea39ac36b1f5b687d1122e149be9ce0b442ba56259a4eac772af3b263f8f549e6878dec9e6b1fe55c4a22f09aaa5791adc2570ab316c4e86da58fe15cfab2cd77f24a018d623 (by decide +kernel))) (k 6 8 12 0x549fba90c9b3b9f0f19ecdde2b793eede185608642923a660b628db8f785a49feac00d61b48f34a5e15c88cee371bc0ab0db8dd7b910215deb4cbde3dc01276bbf56558d62304123f97afb3dcba1b25eb04b2006b9ce2debe87c32acb202f24079d515f2351c2f9e09255180c36f28051b968a5795cdb9b93b63ab7c129d293a8ee6e169e0ce2c065582f9fe25006f3e3f1078f5055da64b0b95ee0060e99989ce8c0bdd14069f01163588e6b (by decide +kernel))) (s 137 (k 6 8 14 0x35b2c5a0794e8e2c92c7b2d142988cd61ba9f2b07a94a6c8d81462c4859600356fd994e549e6c5af6a47a5366a5ca6fba17ca32e2b2cad246ed706603e2cab2cf5019efa3460ad3aca8d8f992d5426b33627dafb7b98a518953cc0614f131a75c91b0f2cdc298ad16f62dfe072af8b11f972bc7baab747b26ce5203e2fcb31b199206759666a93bec154178358f85673003f4a514f4cf96a9d2f59638915603e2d56d98a9e038bc188e6b (by decide +kernel)) (s 89 (k 6 8 14 0xe51107f650907d96be2f018282df24100b9ac1e62855f5e2f0a355ceab70b0a355cff9d8e16c1e37c2d2e4b7860beb7501a8cb6d76008b405b3c1d7ef331982aef55fd4ff300a311ae6abc1fc9aedd0f860d6d01b05c57993a6d78bcc954075637f4d1bf53bcfaf60a3e1f970a1ea50a1f8ce7ba81a64e0d0add5894767bc1a5dd2a86c935e670b58f2e30519332db0439aeea7a52e647a5aee5c367c936fd9a52e64332cce53292bc8d9165b697af6a377aecbcf330b4d9d4a3f2596f59a200bbc15cd0a4ae860e64b8a5959a72faedfae16948af071965bdfeb794b57ba72bc5b4e0b127e56bd0e1d26b3f4779bb5c293cfe6badb084e3980d32653ad796782c33c3326592db6fdf14b5a6d7e2e2bf2ecb (by decide +kernel)) (k 6 7 12 0x3c8a6abb2ec104d63c6b460f3fcf37b24ad8ac60d70a45e13754a018a59275a91899a6958bb1d4d1bcd8c7f570b70a10a76749a87ea4a1ae555be5f2ac463a520f32c7a575783e196436f510ec6f3cc5ec91efc4c7f541679c2f99ea42b9e7abc1a2b9008b3d403c5525860d4bb1873 (by decide +kernel))))))))) (s 120 (s 90 (s 115 (s 121 (k 6 7 12 0xaced969ae8c44a9ab43d26eb95557669a1e2f3db140504ef6813a4cb851577cd6b446f85cb75aeb532830acab8186d2a6a75a8ce2f29bb4135815704ef6c9efb4f9ba5cf9af7ce46995202b046759d9af7cdeb01e2419c4aa01e08836e69563c7abe6e3 (by decide +kernel)) (k 6 8 13 0x33692e371546664bce55870a55e4e05495af27b669dc14ef275e74943c85eeb786642f744c87ac06b461ed6ca37f1ed786d6559cd63d6f35b7921bf4c6b8add6f1f17812d3dbc06dac5655d972adb7458eb253b960a358642fbfd6af7c95a853b9a85ab345e8206b2ae07790c993651fdbedc67342b446ab733d8053b1a214c0ab9c98aae4b0c52e320c750270c92c46fb5849e2b42988124bb0d89f8b31b0dd18fb4782dc46c095819309a8c09a8c919299372d461b4c89b5198af11972b645861c2bd3106f3901b0e19ed6e3 (by decide +kernel))) (s 121 (k 6 8 14 0x10994a0038139389e2a67b04da35e07cdf785a157decb068f2334851f30625ed689970a13fea2fb5dbd80295a1e099a89e6a17fd1576934bd3ca7ca5057b5a135c8f0f680e32278f152c701c64c9b53dcc1feb7ad526474f16e9abc07534f83cd52c44479fd7835485ec45481c69c8c0b21a2791fef19b82bb9536c8e44b4cc023b65cb3267cf540604027dac57b592518c384813839550adfbc86a90bc688391a8eb692a9302d57ae404b8530a4022a65dc120a97a695d6496e1f5b4418be603bda0741c8e6b (by decide +kernel)) (s 101 (k 6 8 13 0x1cd55a49e2d4b95c3c6404b70e6c3fce28359a0ddc70c85cad21d8fa30e66972f204b1a69b72919791bce9c33d6420d72ccf0adf2f9be296f7be714cd9fde9a9ba6c7f4c99ee4fbfd70ab2c4b072a52334ebe8d06f9c5a548c8ac18609466c615a352dc69d2a8f9b0f878b6180a3334c9f45dad9ffef95009cf18ab2c4fc6d8444de199cd3a3d1535cd19b0e1ee456d5ea5e0d46b3502708ac77ab1ca888a9c32b2a156398654a5bd7eacac0cb20c141434ccd34e81a991133b499253114acbfcbaa500c10a63d966aadd8e830e7f9b56271030a9be403d6db62a3965e0c0b (by decide +kernel)) (k 6 8 13 0x7cb883a526d0bccb306934eb76cc7371c52061a9f885f6ac353e8f0e679c3f8025df6260c9255b6d6e3df14214f81817f953e8ffcc289c06e39af1a3dd526c9f230ee799067cd6236c99329d3fcc30c8f9bd01354093ae15d0667b0ec7ab00c833a7d93564bfb7b18664955c069c39b0cc60c367e1c0e4b014f0e061605bad639f38f01d6eb73e38f55b3ace36932fbad2462914c0dc1f342ea6b0d3bae2b7179933862b4097bd93081c2d9ab2eeaf4466e3c2d12bddb2c3c4f7771e3f42374f415404c99c9e4b12cb69371546619202dc66d823cf9aa5389b6b94542c7b6345ab22d8b910329a27d644ffcc0c59830786020c12d8b549f375b240dc3204e46e3518d3 (by decide +kernel))))) (s 84 (s 115 (k 6 8 13 0x2555b8d2ed862d602063dce202c50cf56a235ccf0cf19b8db20a134cf8cdc6d956e3455a972aca6ddb2b5db28321e5156135f691c09497f959dd685be6cf1545815703ada010f95aa619050b526da8ab4d190e19b8d471944060c26c21a30eebcecaef8dab78d306efb0231f0a391b0c7210b4dc7c59ad86e75ce69a628d9ee507258650bca5ceb5a96735069e18ad6a46b8d8b25a73479c30326dd87fb4e9812d315a6b733a792f2a199ad8a46011d3dca8d86e991e795c930c07b5c6d7cc0d49a9928bdf30341be60ea4a3d275695747ba456995249307ad186f235eb71c2956d771f335d07252301913 (by decide +kernel)) (s 121 (s 103 (k 6 8 13 0x6dadb529833da147ced433ecd56b5f6606db5b2d99a21cb129a9324fa6470f53072adb395a5fd6a35d6cba3de4715fe4d2604828a0cbb5334b13c1f8f524780b4f97cd734a6a9f532e55b0db295faed75b579c4e3c091a0cabb0c7cd96d2f04c932fdacd34c21ae5a4f888247b9da617bb66b1249c4e16f13e58755a5301ee4f6c1343c0f5524de13726e934a74a279530f69099cd1ef791201c8f0b (by decide +kernel)) (k 6 8 12 0x62a1e4fa46784c9ccfb59edbaca9142aefc19abe586801b927c7b9c3bed10ea0dc818dc6a4d46e1fcfabc9f190df2ea4341c568b87053185a091cd7b9c3f55190c23fd717c2709f3f44107237dbbc23852140d11bdb247a2ef68b721b35d29b07188d7dac5dc6b334a53c1da589a7ff7d4801ab1ed1e64f87b9c3d56c93210de1d510e47e351c2d2eea7f39ed7c997d8614a594d1a6d1d384a9c574baca915795cb04b (by decide +kernel))) (s 133 (k 6 6 9 0x4971e71ce32798b183d6f7590de233b8dc3d950b3cab7e2ec7690a42d296096a94af59860956519b17214634c550f521ca97739ca9e35be52bc851a678bdca95d1560c0b (by decide +kernel)) (s 109 (k 6 8 14 0x7b49ba1f4f295acf6d2edebdec814998167b50f24c246609ba26fb524c30c896033ccab1eacf8ad40b141632679933c8f6067863ed06673526a0c0bdaed3a47b64b12f36c36c425670b1f6b0da879226723e1ca5069ff2670ae186d9af10da75d0667f8b1a2fad5e416919a8e8b41aeaadeeb118f1e0c9acf20dc048dc3f8bc763070fd29212e46edec479da8664368f4a78cf251fd39e5198960c8d46e3 (by decide +kernel)) (s 125 (k 6 6 9 0xbc7a979bf6906caf172cd26e02499f8b24f158fc649f3d9f86537429e69605c21a3f3831515ac4ed4b9d8fc6a3 (by decide +kernel)) (k 6 8 14 0x7e51f55023f1c6dbbfb3ac73833352da945cece6abcb9a54f8bbbfc6f945d6f65ebe05b264cbe1654deaeb02e9357823c2ad77e265d45566353f6bc1d66b3ccf059e2739b64734ab911cd4c80ecb31b0daf1c57983c426e0e2acb0ca9f870661952f15679249315953a503d1895a66b34b13365ed62b5c597f6bbbf1124a99edc26db7cb1d99e591529d051a4bb2d8603f53daa40703ecb467edfcede6c32cd7094bd18e58e4341dd61cc920790da9b63be48d781e8ab85221539a05db3852ae936de9255bd60a1e8f600ff5fa51933c54f6182737460c8ac62a58cac4f2f24d5a74d0605d97b5fcdb3caa554a921ce921decb4ad26a85a95da08c1e3e2cb4cf8c3bd7ace736932ca41831e6e5e078ac13629026c52b2f47b5dd7c3 (by decide +kernel))))))) (s 78 (s 115 (k 6 8 14 0x367578fb3981a62914c0c32236a9dc5ee15d59ba5d38b86ff64c32b5f16e31186dd586f25eaf52cb557b85379b2a95c37dbd5cd81420e3826acc3219e1ad07701ae3e2c86c9fa9218d7759a6cf709b715a62b59f34af33d5ea8d284d06ac9e2b85496b41ab4e4bdaf54c0aad6dfab75c97ab7790c5426d5711a437188c8986716d95cd71a97a946a989c66cf32420e85e66cfe38b7dad32e95ad1b2f4cea7550c01e644c7247d49b31acab (by decide +kernel)) (s 109 (k 6 8 13 0xd35808cce9c8437bbc542b88c39c65f6ca64fa66e3bbd56c811cd6d374f55ac310059e74fa3ff2449ac13a70e7c9227e447e74f6587371824892301bfb50e75cd9a3cce171e4bdacc7f936ff9119874a92d6236420f1c4a8bc41873c4937d230e9525aff3a7ad31ce16e4e98414d07459e613a053d3d2a062b7ce04c3f1300c053ecf9cd6d56d70662734a56a5ed5a74db88d3ff2b3b40a6ceabc4f9f16e3b19aaf7e3c03571d9cf90bd7c5a74d183b83e685daa9e74961f30bb4e9f259a49bca6438f6bd59044c4b (by decide +kernel)) (s 97 (k 6 8 13 0xd41bcaa56b0186a5cf1933eca5727c7c5c26076baa5cd54ae6b226ea67a64dee91add2671a327534cbd4de2e9b9ed5e1edaadd66fc2cc6e3448699d4b359ac79d242b8483774c77f1c0f574f933622d8ee3854d15eb35f383393296678b6999539ac96e2d3a7a7a579f6bb1e0cb6caaf3c396d8e2d01e0cc3381092b54662f3468eb18f2352b71813fcfaa13704b70f8ad1d968364fdbf1c6c82f1e4964187594ad061ccf699dd2359ed33ba46b74d9f8733dada60dfdd3831acc9f166ae7d1ca94fa9a1cc86a9f8364ba6cf31ed63cdd7d55ba5e09451e7a4c296173d67634b9874cf914b3e70a5e8a3df09ebdaec7c3 (by decide +kernel)) (s 101 (k 6 7 13 0x2dac0c02418e734f176467b521a7de48c6a5ee6ab5360d254c19f13e6af8e59605e0e1d3dd6494b96073748f75a1512ed44f3498f0644dd5e959fae4dc28259cdc3d3b937225ad97eba12b3498cf9a0d43cb2b2c2ceeac4e974845ec82bf1e9799e6ffb54b0bd0685e64c3cc725ca50e87957c3 (by decide +kernel)) (k 6 8 13 0x7935aac4e692cc94159834851a950999adc4d57c5e061c6d34a56492af8709f7e3cb10bfce05ee4ce3b924de271fe70fc07dd8697e3449ab0419cd300b55a9fc7b8c39924abea86587c599e36e160b3c6db3811d659f1747baa5253d7059fc79b409a3ac63a525009c5b8c4735924730a1f65e02aed32cc6e34299621fc59254f11c2a7a2d1e68c71eaa9021655c0c0b149250fa0c43e7a4393ee94396cd0e462588d4a2043cab3513d16ad29ef41516e2b8797336640ab15b5a8977f49c331c9929995ec3d1a5df52f27d8d32fa5b1cc7b9a6256e529eac8c4735913 (by decide +kernel)))))) (s 126 (k 6 7 12 0xa4aa50685e63f3ed787054cdd61cd33c7a0851062cfe3a2e927c31b7c204f9d1dd7c384d8749cdd70a101703753e780235923531c0c698acde2b5d26332f8a4e9a9055cf626a31515d272cc0166a8c74bd385a153474e162625913 (by decide +kernel)) (s 63 (k 6 8 15 0x2ad75261570c33e5ede9b64f1dabdc87a70cd1c1418bc4c964a8e038b46bccf6a1cf6a1fa9bd7c3bacd691f4e1dcf6a1cc70c6982dd07794a57bbe6b95228e1acd660699aba58f09ba18a4988dd263b513baf80be49b5c96a36725da382321f96e38531c481f2eb5fa6f51813bced78f82282da4c7a3c71aa6431a745ee4e9742923a9cc0d3ecb15e488f98a52b02cd6ce44340a0a4371f9703dcc2d4a18d4e5489d5f3e4988d12a37cb9a92e14966b12d164e8ae345a3c50920db681e9300a6c56248319ae14e25e3ea62b458268a6b648f51b8c4976a179481c6923c9a609419b8f89a5321913 (by decide +kernel)) (s 54 (k 6 8 13 0x9945dad176f0af8e8ddf6a3423750bf853068abf2d1bbc2688c399ae254807845e1ce426a9473f3e0623b1fa9172bee94690e6b84034d9a038cd91b0c66834dc89a93d5bcd9e8bd5227e3f53e785a23e7d139345017ba9b91304db90620d0edb3af341c0d468a091780d9366a3d5a95c86a0c55cf018e6f24403bad121ccbc886982949caf741ad2064344e2e0c8f77824900432268caaf741c0d2b55a1354bc9b14e54f8188c0bd585a83cfc7dae101c785a7df6b9a99a150b53f4faeb3b2d1501a80c8b02c898a48bf65029607c0c4b (by decide +kernel)) (s 153 (s 36 (k 6 7 12 0x54b174382c9353d53f580d5264a6b44695e344a1ceb80448ab8f2fc7259e648d344f626a932d82a13d3837074cf9ba7c61d682a0787006e990e3d5f2c86a3469f7aa5431335af5d49badde0b75b5e59ad10c71a725dad92791b2d694d92695a96c9138edda31815a9d79209d2ac79951f8d76be76858a1323598f2d5385cd6a56059f344872ef51aa3cba4981a7aa349ac87a3 (by decide +kernel)) (k 6 8 14 0x3254f63d4f840769b720a3749d38ae14c12d8d86d3585d1884c254b00a34664a3b488a35267b4f691312dd69f30126e868a9c572c8980c92db5537cdeb81ad00b3dae0952b3dbe7c977951aedaee43f1c3e2cf47d26e839d246984df0e77ca8d92c8457e58e70e3b42f8ae93644aa04a4603226497c8d2474950204ac4a95683e1f137553c97c775b5aaa7dd4d67b6e839a2b9d0ac2ad11c58acd28c32636bf2d56de6eb8089d2482302d13db2588a4b051c5b4631a7a3 (by decide +kernel))) (k 6 8 13 0x20dc5eac68170bd70fca940f8a0e775c24dec7a50f65f1c326032c77aecbcbdac5526817c71a653513e2c6344541343451d16ab6694f10ab6eb19aa3f034153124a4fce5f24928ac96478fcb7186480640e411923f592b521c5779938a99dc6a7f192495c6a75264a6b4874a40f914e58176946faa5cfcff47c92157af5c2189644dd26a7dccb70824cf6a2312f19f0e984d0e09e49fa89e334897dfe866a0d46d344f3e6c4d468d0f6f1e5315f9675cf9db6e8689971e5f8e4b1da1c03a15deab4699261e380919134553d170b350a4491f938c8649b (by decide +kernel))))))))) (s 96 (s 126 (s 121 (k 6 8 14 0x55f3af0ce8b4a6599f6b5513f178a054a32eeb4515a0733955d48f86d98a3236653d01207a1149b585328e0d1cd9c8cabf5cbe2f32bad54c97b82754ef016cd5727e77b9dd2c007438192d610515ead1cef048ad5250c072331cd68bb7bede2e5b2fcde8f233eeab337d964cefe59380c104cb6a49598e6b12e138b8a34d49834733be44a8ff5c0f17ea2b0499dea8f7b44745e384e9f09d3e99d112e55300e9b4ebbc996d203f8c56997c4beba18245b890ad12fac472305f3f0d47691a1f709b5dc3bed35ee97a69704da7de6fa189609bcb574cc95d2259160385753e18da93365baed213cad566854c9e9e097a5726f22ccf69ae3d28e890e6eb5c52c4b3ac0b (by decide +kernel)) (k 6 8 13 0x26cf33f9c944b6ff3a0d73e0605d26ef700ba58f4381e29f72a4a01aa73552ec70762e6b45b64f4071541b95a5217f577a8d93a1e8b4964f4aca01c24dec765e3daf86e99bd432b652f52dcfcc9890cac3d2f6bc745a2a2b90c28cd40bcd78be753d161902f536cb21ea6ed751a4dfe6b2cbe63f1ba76ba9ec12df0c731e8f06694097d9dd2a3ecc12d78686638192f29962200172b075e6367a4a1e8604f8634e568f85b948955d3ecbf398f6b34867ceaba372c929dc98e3173eaacb35c5dad7998c699a49bd11e4cf54abdcc4f1a2aaaf4d366c581765aa8025be372efb5c834dc62355b2faa53380d1244cb1597d968af444036ad56cf55e2fe701c97eb2464958a67364358af33d815867cf142cc4775873 (by decide +kernel))) (s 138 (s 119 (k 6 8 14 0x8936e837846df198ecf47ae4eb8a7e83790c76f03660dcfe89120088998ed5e6633483159ab964734d25799b30c90b533e4887130579a35598ecbdaf95a88b13a46caaca6af7707b60acb72d19a2efcb5cc889bf28343a2b05df6a3355e0ba33cb5e7d9b1ea640cf2dc6e35196598c6998d26f2a4de8b7db5b599dcc6929013dc98e4e32e5fcfe2dc669e3c686bd358b02ecb11ca7556fccc56895586eb7997e1abadb473af19aa69b42bc1b25f82d03392fcbbcf27ced5b26734732dd2514cb747060d116c923eabb32ca9990c541355d067e3048d61794dcfc96e135e6c922e19c9603553383046cc149a0ce4bfacd691d06b830d8921a25abd9a4733ecd30d25d5033f1a33121799695daf49808d78014bff297c1713551e765c8d7a7188eeb (by decide +kernel)) (s 125 (k 6 8 14 0xd576da35b2679a6dd49b31bcab95b2b7197fb6daadc99c37526f83338d344b1c330cd069b0876d21b9fae6cf8635ba6bbe9229f7aafb6997cb8444331ed799b49de67106caa61344f3cd0816af0499e0d8d3a67598d9788f5f94e9a0c69c6649198aaafcf52c122775d3deb04eb301304e093660961a0c54ebe9e2a37b3db20ebe9ee4bcef23ccc7e3b1828e46be0b9926991ef6792b8ed264a618b9b0cc8b218ad4cd90d62c2a152a1638df6917b3589d57b943da6a9a9626499ad42ed324e4b97e3b1a2452b22ab14d80591a0d26d97251bb8c769708b318d351c298604bab5cba8c0bb16c933ae75486a3f2e6b (by decide +kernel)) (s 115 (k 6 8 13 0x45b42c894171bdb1876bd8c94d026a35e7231ae08de277bed472877a9263903d57639a81b2668a69914f0a87928a2a0d7234c8def5dd6eb509993e317c0d2a396e36540a3e3cd955e63caa36715d9ee956e67889c8d739b9bdccd2a31a01f08195619bbc82d02bc8241108add2b7ba4d904e92035c5765ba6abf27a16ddf254e54eb6bc5ff942765f0f6b05da3da21448d323faeff5ccb0b2655a337a8e46ead8ac47c594d1ae8831e89932eebc4904a7b74611e198a166234c99ec7dae19dabaa91d2ab0382813f532abcd9f299e05d89e9a2d923dfe3b1c2e2f29949013d5b2b353cca694da1a8c0634df6a5ea4c4d579188c106264cbdacc6e3 (by decide +kernel)) (k 6 8 12 0x459802c3b610635e9234c5c0f75a1e2b7c86705b109438def8982a1c52638664bf4292608eab1ae093381c96c7b5f8cd6c19fcf2a8b6c712a8d1699ec60342157591b23b18131a6ea656751a600e85cd6e3c500044253f2580110ac66a878168d8a3f26ef6147064f701a1f8a7dcab152b85b1b1735c0c5408e8c0efb3b16a526de6876403bbea6a5ed5ec137d4eb2cbdafc7c3 (by decide +kernel))))) (s 115 (s 103 (k 6 5 6 0xa4cf00523447bad930711ba5369d156a5675c6da3b510f6b (by decide +kernel)) (s 128 (k 6 7 10 0x14bf7b32964f05da2a7532153e4737959d6837cc9e4b72f2bccb19a3dc2896b8c68467b4cb8f70a3cb31c6633e6334684f4b4b674499332cab52c530df783dc2bb2e319b0dcc9d971a8d92e2eb25a821e18d6d643 (by decide +kernel)) (k 6 8 13 0x2afd28d2a02f04c921c13952a52d56aad623e2938d99acda17caac85044220c9728ef3e2ed52e8ff574b33719ed32e3dcef43b4d3bd892403c5aef9a669a97479291753ca69ad566931cad3db0ccc4960371b0c19a8d3169623a119282a8cf99a5ce27eefaac4623a518289d20f6b61a8d951054acc6913e6d6f9862355be4eb648175e68332e4629048ba7018f43cb308b996353592cd19066d1c8b148d6a3f586324cba3d858c95125d660011e745bed303c253ae0322c152b1a28c44e981c6b118642fb2fa975018553365b1c2f0d9413a63595703 (by decide +kernel)))) (s 119 (k 6 6 11 0x304083322f6368cf4a07c5339d6794480d2b8da07dac0bb522aacbccf84b97d952fca65fd18c698a7280f03fd5d6eb72a494a4129a971ae040dd623 (by decide +kernel)) (k 6 8 12 0x3e5859fd788a8d5860383c2929f383d17f4c90382a39be0e0a023edfc344c0bacd4d6ebe383750302d0b6533c2038eb4748cd419968580d249d60aa34cb26e0de025301b6580dabd04d32a1ef8ca94cc6a28b7593bacd28a2dd6bad9e6e3018131a7ca95d481baf049321425c36c8d146e922ca73fd509be5cf921201d2c6dbaa18312b6565a6f95b9ff93ee25a83afb2c4ca7cdd284c269960625679825592de875bacf73aa3c1d57952b0660331cd689f1cf25125da4304fba1322fd4c88404f885e6b448b74b979590d13d4f553aef413c5340c8f431cd6759e4fbe503384200f2010ba1a5605913 (by decide +kernel)))))) (s 126 (s 90 (s 103 (k 6 8 13 0x5943b1e37aad9790cf29a5ca18d3b583c9baf0b68d6c3133ecbdafb21dd3394c4ecb67b00efb5e291e4de18e5967b6af3e5b385860a656dd069328765b848f6187f26fa31a7832ca063c4f0d9c889bd2b57512ddae83b2c3bed6cb6dd79673db81871b44bcda45e250f63acf89824025aa48b26634f862912e3acd63d6992cb31b92db722c094324c8caf9b66f62c460ac79570325b0565d83d0965a6d9afe956cd2de7b4b2d58d719d4b120b00834bb0da6d33c5f080826849bcb3f7c8ed9ea6f8f3602013e2b7cdb7426a5bade489637be60bbe6f9d9ec52e414b1707babadf3bafa1326659fbe47c35dbccdda1599f6a148b2da85cceab5898d7e9b4bd156b9fd70b54b12ed7ef2ae1be3ad2ae3cc960869aed8274972c82b84c4b01b126ba1913 (by decide +kernel)) (s 107 (k 6 7 10 0x315147eaa37c1ab475a2968c69b2aedc180db61f7c5723ee85a3381b2ea946d19e706d915038d6aa961cd1988c17ae27b25471b6008e14448e14544734c898e7d69988bdaa9e2df6fe44bbe7c9ba1add2874de078b8a654cee688e4644cab (by decide +kernel)) (s 119 (k 6 7 11 0x21720ac6afe6e69d3e2ed4b14fdfc9aee8cf872b6cbaf41b7cf154965ec979fabad0f46633c8ad92e257cc9365d194149aa49bc1ec34623f572e69f502057a326eaa67d97880e383435e6bb748d26ae5a96e391bc564a7d1763c59244da6d975fc32c9679967a0db26e58572b74856a1f4e542250c11a69ecba314bc6c70cb3619513d585765b0f6b (by decide +kernel)) (k 6 8 13 0x7553f4b2baa68ed91af832687091fde44c1b3faf91c743c550bf5fc785b07b278756a3fbc89ed789311b63980d7267974d56b5f76e27b9d0e060368b01ae5faf52064c68f1489c268b84ad7c4d0e0723406c3438180d7a084145e2913466a359a05fd4c832a301a25e2ad0c703d52286c743489c1304b54972b6d86cae818ba1b65d8663d1e0f15cfc06749aadf4397816932462f33da51fb2231876315b2b5198398709beef3569d575b98e6eb627e9f77a1af3c40ba30999104be18d3 (by decide +kernel))))) (s 103 (k 6 8 13 0xa93789aa937a1caaf7bace6c148d963001ed6ca4355bf1752bad92c9e6623b499f679665025599cde67b5d97d92a95108a8a232a6ab578437c71565dd6ca2014ab97186d32dba31a70900695e455966934af38ab3c39ed7833da7b6cb5da8376bb18841b97ede2156dd6accf69ed3a6e4d46d2ed755bcd9197a1e2abcc687b6cb41d28736f7c973967c351ba5ccbe7462424a9886cc92a5be46b21b7797304bba17033da8b75d4a4a01cc26d1c3bc8c86b90d15533e4e9e1de68558bc936b074f12c13014f2af2ba53211bc72e70b6a8cb6990e6d493967b904a960373ade8f0339a03aa47f5913 (by decide +kernel)) (s 119 (k 6 8 12 0xb5b5c4bc0094b0e6e94d683506d176a87b571ae1789cf898bf579431a789375e70ec6d36cb8fd7820d91b9e044d5701a32c8072e7354802f3b2cc67368f4409019cd2c8031d96c3daed7d47f6abc14959f9ed3b7c142d0a4acd54f01a2c120b3c219e26a40355852bb2ca37a3f5046b60f063da778bed3f19ad9e14a7f05e6db40f1b7f9e8e2b0775cad0be59ab236cb3658fb307e9237adaa7e968e6b24dd623 (by decide +kernel)) (s 127 (k 6 6 11 0x4584c8d52d924c1f158fd1a72d99e74e4cc1a18a01ffe3f4c99af3b18d384a0db4957e900578365f577cc569501d099695113eb91a4d23ccecb2cecb2be8f6b6cf521f8d4dc1f8eeb (by decide +kernel)) (k 6 8 14 0x46d905453c6d317482c62aa73003b2caff92bff267a3046842ae5f4e27f1b2f17b3f9eef15bbfce23c1a2a8c57cd052d2b3ce9e59e2c433d198f8ce6b12d36362c47039ad33c9e4ad381a66cb4224e8b2e2fe301b2c0480d494fb58ad839cd50c5c2cd3d54e23064ac95188d1f8e6ba2f1c572317e1d74f35c6d12a388518ad3da6741a3e2f8cd7eba751d176a1ff9ab60cd53a968b4cfb3da4029271474381c2c7ba9908655211b4fc72a0a0daec269c29ca192d4145f465a93a88f46a36d8a952c958f4a29ec50e07831a68b44fa4734402c578a0b07a3b8e4655cde2b942bc12d9dcc8c462a299a63401a330573c5f5358fd281bed12467548feb51913 (by decide +kernel)))))) (s 121 (s 103 (k 6 8 13 0xf28423de6c1741a94cdb04d0974f6b049adc4d99129091357a8df6419e0c161b7d56927a6abe27edfd954c52a6a36d4f06f464cd6f5e747a171969f34a0d78a3df880253d367d96cd6d8d6bc2b6a655a96c93cf1e37d4db582655dd364d0fcb2c91fe4f354ba53adfca5340006bb0dbcdd2c52d4e1c2735866a3485dd6a51a998e861ce9528cbb2a385abb4f9ce40e2dbf4804a1166acb4c87ce95e97386b7845b53d4bcd01d0c4b07b80b331a02f4d56bfe437cbb2d92d0e024060c7a11e9b5ebf594976de864da998e6b (by decide +kernel)) (k 6 8 14 0x7db7b4c62669648674587111acb6d90a529837c399c151e1e012c69e287779b65c37215ac2199678166cf21e58d6eb5abd023d96012f6b256afe44a256dde990d865d747140998e6824a91af83066a911aa7a866908ac4f57e59651a3c0d0b1ac1eabe21fc35184de6e275079001c13ba44287a6c9f5e66279a68ce52bc13cad31e0e6b1ccadf596437a3f33b4ab7e3ec823ecf1f179e528b903a6735c2de24c89f88e985e99b2699fc9974cdd2f4323a41c6bf2cab (by decide +kernel))) (s 101 (k 6 8 15 0x3ed53b2d97d66833b3e8918ef2c71d26bbfd6c5964b37cf8e85fe62fb3d122c47abe835d9e55b4d97a912cc910b3f69c5664ed2d7b248717cad8ef2196bcce68dea13855edb82813baf305c655230cc53d1cf0cd068168d1fc0e88bd2ab7da034d683362e59a0d5ae647a00d4a5f019c578991e8834c8f48af800418365e4b61f9688eda1c3ab39a55f89126fc3f2618ed409dc88ab8a6af43957b9d83c58a835e605873 (by decide +kernel)) (s 115 (k 6 8 16 0x8593db7f5b3a85e7eabdecec3046f1394d13af35506ea5d993dd287d29ed9b9e9ce55870364f14909c964bf534e044c90ed3f5ee50e8fd68cd73699a1bc464a6946777bfa6a35eff913d84292c502e69466a361d16aaa56773ff2ca35a9e396223759a4b54fab9561d4d01bd5f16a3a2ef2034ce9b4088cccac634ecbf525000362b53ec64b35fe59b94d0192d8af169d795ac392c470921178cd725a7560b270581d5e2abc8ae691982c33bcc900d93cd18cc980d45a3cc5b99186a371a6d3a70b5b117d94ad16e2d62fa3c96eb22f71f16a5e2f0d16932d0b4485f4ce263a6d32d33c7b655bd33e074e4b1c91de88dccaf385c0211d31acab (by decide +kernel)) (k 6 8 15 0x4952252561a9e5932e1a17090262786035c55e62ce05d4b6cd5110a78e25a24c685c3a72cd9e65c19dac8d859f56c87274c06d2f9352aad00e4184589639604c93a24f305b31068fb2245dfaa31fe5cb80ccc78341a834c20d13c8b0662906f0301afb7b22588dc6c78a64425eb83754a96b410e3ec83791830264a47b1052477a78813e94b3c99d698a88e8b518d384b1325f367b90f4bb409f0de6db0b39554623965b1e041af8302e5235e8a920a7353c140d8fd5060685cd6937ebb3a5d299e2912d12632e60d18233d0b1aec99211873 (by decide +kernel))))))))) (s 159 (s 108 (s 121 (s 115 (k 6 8 15 0x16b17802bc93204ba8c93040b609cb6e60a7dc7bc2c17c1f6794a94577df2a2f9e2b374a72374b37729ca8c7980dd6ae529a97e4ce52bb5675ae446af392e0b9ae52f7ae44f23848f7048ea209e0d72f57bf6641775be57861f8db22aa694e8c907855ae57975a8d5e3d3a1de4aa4a12d59d033c54aea34ab79a65ab32ca68545e61d156ac077ddb2f54f90ae062375af7c8bc9dea1720793bd15715a2e7a9dd27429aec432ae0624d060a336800c4689cf988d13c970a334477489941cabde78a0785728265cd6b (by decide +kernel)) (s 107 (s 85 (k 6 7 12 0x79bbddd207de3d70a071e639ba7f282f7a9a478bd2bb51d407c5bad5eec295489479bbcd6b7501bd6835cd1ebdd56e106588a4dcd76cc371c6a7ae0b9ce1ecc824e406e5e14396461b8eb2d7c73f959620f22b7013540f2dfe61faca8dca30829304badc0de5624c0723 (by decide +kernel)) (k 6 8 12 0x3a60f73c12e922c7b98e5295f0eb4e12bc5c5cad4fa45443539440a812558fb8248b04e56636a7a9648f0874a2b97b964147a461b7cb9f172748c1305d6bbca81e65cc06991ad5a18321825e6aae111e71cdf68f77da04b7a0cce8943b851b53748f774ad76347bb37824170b05ef2a07980cb9ea91f2a16e525782e962f8241b5675bed5e3033a2e172501a8d26f2b96a00e3cc974f03825c947b3b9fc2d6603d0e478a47516920f5a5c2e511e2b8504e5603a572e3e2fa533a8019d683b5a65f2f06948b8e838664704570f366fb586b921956192194750dd124f91f7bb4493fc08f2a6a371893 (by decide +kernel))) (s 91 (s 120 (k 6 7 13 0x749d10bca1c068b6f287a1c0d26d9eb9921bc331445b91d46d6a10e8687e1e2b9377c5c0c8483d244e911a6878ae9795cf30e90d07c984864372bd2c0723048f20120782609baa5e18f3c1e25f6d51b37cd9431aba509b947543a63962014a20b3c437582ed923ed253c1bad1e37013a63a0f86e3 (by decide +kernel)) (k 6 8 14 0x46441f39a0b5b8c504bd7078a49bbd5ad0e07a9b4971cf210587355aed251c4c8f72e6d523452bf5e0944977743cc2b06fb76f93f251ea62f0b4b7a38feb4cb65af1e317291a7264b5683649775ad36b8ceb79a6188fd973dd35629b7c61f2e5e686f4e72e5a991f25ab060cef2b90651e074a5ddcf7ae969817af307c9a56ae47a5a261f1515e27e0b9c355a56b649b563580d557bb6d25366510be6f7bcd64b911186da906b923def21b55b2fe1bdc6a117831e6e00608f764b5764af76ad06e0eb3c86d20d4bc42f2f3a9c9d2d759a047c6d30fd297372c07eb5d72fbcd9e4e879b8ecbe1f6514185f0775ecc0dc60e9ef9b7d0c73845bb5615ae5c723750ef0af06b64bd6e38623 (by decide +kernel))) (s 103 (k 6 8 13 0x156b64afba774837863349770ba7264bd6cb66477582cb458224c1d3c4965b96935cf74a1ec4e7d9eecfe18b355a0dce05cfa6723a51533f272f014a64c66e5e971900098fabb2e97096f84c177901d8d0787c34c7d5d17c34c947c21dd8675ae766e160d33e284801239e0b5785659e76690f6691ceba3e99032ac2b51ad9bbd68ab2caa8d3a5626b90a17006e5b6466d8ec66c05a604bb74b1f8709cac20f704b1344c6779aac736aead721baebae68acb01b96ab22120dd02e529c0eeb1660dd3661200b367b649820c1e637a2f4ba54ae480fab843b983ae336b4b8038ca0c2d181d8d439d65585743 (by decide +kernel)) (k 6 7 10 0xb5103a540cd549dde8ad650a9dfa415daed60903d28f71277598d556bb2b9fe6e30bf946f35e561857b587371ac7161646b555631e8f80c60b619cb4786ee596416a0f09861582d43c2e70bc46ea8782a382d78f7c198c699240e6a41112747c08384e280e0b8db8731dd7c3 (by decide +kernel)))))) (s 115 (s 97 (k 6 7 11 0x10a03409ad00d8e3d08d9a2a86513cc81701a0351c8e16e4df1b686e368808f773f8b14af146f5f0f123ca6d96041885d497bb6da008e295269fe8d9a8d79b2902efe435a6293aeec70499590d2212e4fd366a32a7735668932bb1bbdcdba2486a37ac16b979055d548fa7018977ef7e8cf1af301a80c3b05a3b1aaca6155908806f5b5783 (by decide +kernel)) (k 6 8 13 0x8daa4121d56a85af36e6d22f071b48b868916eaa15cd02cdf6329b87318642f9a555ab190ee9260a6ad2b7119160ad036e024af3d1cdfc0960fc124b5b0e8b9545ae789751c28777a85aac47c0920ae4dcc1852e7a16b85e1db3c452f58a8342ed60b13ce44ea35e6e344e595a92e0d56a361c0c36adeab63bcade07a25d2878975a1c89743ad3470dcb51c0d338a4730cb57d8f164f8bc4b6db078a5389772d06237880ce4996b58d3b2d540f145b48f358311a03448878ac32b5d960e824a13f4b937325a4002175572d6ba2e17d34df06391cf9c4639bbc24c16b96dcd112e14aaf6be78e60342ff3c160342f00cb8a2dc16ff78b77b2189342cb6a6d062d02bc1a0c19e057420cc16b5c0cab (by decide +kernel))) (s 127 (s 97 (k 6 8 12 0x179a4ed6e3d2247bdc3935db0c5e401be877970e405b285c10df43e66934b284b4b4b3fed6b901b67bb3f6fa1e2af749b4206358b335f49ac0e868c1e99ce70f05b03dcc1d0991709d4e81278c1d098a5ef0198f060b27f21fb6a741934455c7d88f112ebce9613a66c6be121b2904269402468b725abdd5988dc735a2de578e0060b159797e64bba0d7187c2e18bd501e570c3d4f53475e70d96e08624cb30785799641339d1cbb2c136471c649da727afeb4542f5936e5df16e566350f6b479b82189399b8f568acd366e3fac06e0b23ca1dc7596bdeb01916a3 (by decide +kernel)) (s 101 (k 6 8 15 0x215abadfa3ef0c931ebce84f73a7f9d0b92699a34024fd363ff4db3849a9d3531a7521e10cf578d09933acc1566112763b7ae87e95661ccfe90ac9945b1dc68dfe9f66a51f676cf0e6305a8a84deb53a91ca13b1d9535191659f2067ce84cb385c8d72fd22412f97e9326c0278e53a1b10624d46e3dda0348febc5981e594220ace5fa7ea5af3ac5b81763797ab950619ea4272a0e861ccb385856c3b4ab28f5905b83867767f0acc78ad2b397d290ce906079e72f0c98dae724facd69d6c384a1daf36424c70921c919351a2ad0670b86f987986da8d7468b2789312ecb (by decide +kernel)) (k 6 8 13 0x1144c3687d027d650fa1878af3152688d869364fd3acd1cb963911a0ecb1caf26688c8b81e6694ea3bbd357b2e9b25c8b72c96a1c7be88740968bf475ceb430c46e325a4c74b0dd30445ba5cb8dac24f8211ee70f05b1c5a4967c25a879d78c3a03982d5e60c2ccd1b0d462771cd65926f8789e294391d0f51bade6cbb51085c6d726105d17889e15cf1139c66bceb217e37110e1006b1657f4f4e7a8ecb2c8b71cd6499ab047c9e60e4598e446a322e060586d0a60334f2c7c1aae16375ee4961d0c1c3e91166319a44adc281259f66616370bdc623e542097f4e8c4f8d0c1682ae151f19af374e5414225e4bc261a64fbe2d67124df462392dc709f7c60ba521a47cc1e274f25e1116258d3 (by decide +kernel)))) (s 119 (s 137 (k 6 7 11 0xca49cbf4b124d5a5561c3d1317615b2a1d878f9267aae97d59b2c679cbc6ba32509b0dc0f4f450ec7acd4affdd66a0e076a23433a3406cc0989351e26d7c61913eb30e377f02f8de4b266158d3fc8179ac26c90650995ad52bac96178642f24d81334aa9092d2ba225d068915558764bd1c0d4623 (by decide +kernel)) (s 145 (k 6 8 12 0x14a040bcb21781761da8d733d0e1b60bc567abd2ec6d963c1283b5c22a69ec481c9b658f3da83a18160b50ec5a4259670f020260b9db2788daa09721813170b43a225e45a4487445a362c699a638456928ff502f6182d72d8fb5724580e5cb1268a5785ba3d2d070351aaf2d66c6b92ccd912f97c96a3acd9eabc46b8501311605f035390d06bb62f8606d9e25d34f05c385e9623 (by decide +kernel)) (k 6 8 12 0xa4af7a4c1153029c8b2daa7f4957f3e0d860a17e290e5e6ab63f94dcfca9f2d72fccb9fb0ed499e0c69aedbca11ea6a46cd10ec0b5ee0a45a2a2e8ed49bc17a7d26096b9a61d170c3430bcb2bcc8b143e1d86295e390172b8b1e8a0e8617e2af305b74b1c458e6556f6e69f950906bcdcb958cc2506bc0be86c35182d438b0c691fe90f09428243d8c2b2da87a9f153d5645c6613d44185e8bf5241793353b0c4703 (by decide +kernel)))) (s 131 (s 109 (k 6 8 13 0xb943cad8d3acc6a1950fa412e12562f4b4c9d18faa2cb1fa58258f2ae0904d8eec998ed413e3acea72b62c4b6183899c491408a321f240bad69b4ce77e6402e419952c74a4b8a8740146c5ca98ea2e529ae6e7f0a25a32a633498c5e9645fa656d0c12033cdb34a828e10278cca531ef4f4a1027832ec6e394a12d3298611be76252473841885e1ab4a7b9ebf169b35cf8f3285e8c46f9daf846bc2e1aafb646f4a61372879434af1846be2500612a247a50d7e34262933837d284c3e5cd03580eeb (by decide +kernel)) (k 6 8 13 0x42dabac33b5654630ec7e771d299fd96afce04a5f3d2f9d29a574b1dcabb8f3a13b7e987cb90a85a301e3047388d11bc5b83afaa15d86d724cca2e68b9c0984d2059a14b9e500c49dd6690bd157b98d174f2ae14c3cdae9b1b6cd8645e733cd745c2d91520b54654ee7b44550abcc2b750c85e25ced0be4fb4d5625d46e3f3d65402d13c16a8dc604c53d7a528e4f1ef463f3ead8538133502093baf6b (by decide +kernel))) (s 125 (k 6 8 13 0x3e5f234b1d82441561e4bb074e59b2f0f45bf7c16e5aaa1e57b65f222cbba6f91525d63b726acc5307c055425adb257b1783788afb22272c59d2c974aa5c3f4bc6e0926fc567ba74b19b960961b658fe53a71dc738465faae28ab0ad76ead33d5a2620f2e782b8dc99a40f60b4e910e5f8f718b301ac79e46b813c6d6b36cf03c6824f185a28080c7ad216b374f82d1609176b05b55151ce2dc615d8f193c0be258b053e69217adb4413ba9f731e8f0f04c97e3d56bc94970b421f325421309499a38e0285306af4b82e6b (by decide +kernel)) (s 133 (k 6 8 15 0xd590aa8415c2c4e792c15d6e097aac35c3cd4c90e85e330ae8699da20daa63e2899b845b382407778252965b859a8773ecf957189391a2d4541da937bad3d9316998e38f1267bbdc22c564e049c8e86a3c71406d0caecbdcd5e23b5a15981673435ad4688723e104180d143f0aeffcb972a878270b2abcdd155dec2bb52bed48e872bdb9b245847badf287c2e866905d2d320b4c4195e4bd2a11643f4fd612d00681491ca9acd6e60d5ff43934a11d7666032b1490d06e5a8c49c2ad62c1e24bac09be6f367de6cf62cc5636e92cb1bb96698a36e558569350e5c36f67048f4ccaf7c9b79c80d121d3aa72ecbccce5cb22d470a44341b6d2440b5691cacc0b50765a8dcb31a470a5d74362c0b (by decide +kernel)) (k 6 8 13 0xcba56783430c803e093100ba762f02405cc889e75912f8b0db05085ebdf921789785d0ec7d9e231f4ac7e9789118219f201374c91d1059b59bc9a2c5a0c49828931224f2609cc89362f8b09abc05d3817e562c02cd59a8312723a1a8d136f4a6c11f2e5629268610d46074614abe520a09fa432b1181d0b2dbc587ced53f100c52cb639da5c12e67f242f4aecb787a29403baf1b0fb5217451199eed51889289a33a5513b7c8a11980d6823f1c289785d3bcd906c925024c4604e6b (by decide +kernel))))))))) (s 120 (s 115 (s 121 (k 6 8 12 0x1a9e54184d6a3a5a7ca07ad7dad727457de5f265c17a0b5f2a82a5272816b4ecbe5bcfde4ab4cb5ef96bc7980ef2d4534eb5ca1e2b29ae5ef8a4d69bd6892c714bcd6a34a9c7b10cb5a42cdf743cf0613629f24b5ab1cb373ad69866b3a0af5ea36eb72999a83ac0737f670fa92a2d3ec8ad2a1d6d40321f2c53e588f972bdfa8d7317d46c0683918a4a9af21b2753ea4ab2a6b50a89955eea179d655a0e16d373bcaf15a8751b9703 (by decide +kernel)) (s 133 (k 6 8 13 0x5e48b950a13be4b12c0a36c37fa8815d87639caa5ef5e6c08847391ee49d54bde3cdab86396b6b8cdd6d51b8acdeb3ad4fb58e5acab1744cf369b95b0c89ba1e5ebaa6bccf24342fbef94833ac299e481147754cb39271a4714b16f5ea5073b513a4da65ab3aad0b2af95f3c33caf10fd5da8e93990d221487790232a218257a2d52c569d10b843bc8da1d755c21de458ff15bdb6b16b44165b96a394856a78ea32db8f0c47734abc6d4c9d60830d81555b1788f7e195783 (by decide +kernel)) (k 6 8 13 0x7cc5fe10bbe7470b8b1ee4f070b6c2a9188de255392eb51ab9b6fa7dbe8ec3123da236dbb0e4634e1daf2c3e09e8b95246505fe6badda4d7c5e2d7a8eeb25a53501dea382f0adfb5c8c33f90a52c969f35cb318b45c51527e9f1b57a925b7bfde4de15ba4d874b199775e0d79c2c54a84f4d8ed8fc35cb921d1509f1c26a244fa6657832ac3681d150e84e1da84d060f333e95abc1dd6f59a6f275c5f793bd69f2b521d68c59a64f75a80eb639a9aa120c7284c4be19a4fba1733cd2a7b513e439675da44f90c009ab5ac9540945f0bb50b2772c54ef3e096b58d311a8711b4942d69a642bc92e5a985f6ba75c81685ad6a9c65af6e8f544ed58e6912f6b75a8249af51f0cab75bc5a7e3b2a17dbe82d67b58ea4f07b40b3da65ad3baecb (by decide +kernel)))) (s 131 (s 97 (k 6 8 13 0x3ae9eb2a38f010ae3f1d64ce440caf74607381820a24003361b4d526694af258802eebdeaae3644e18503d1b4c22e3c014d29a5dbbdfa33b26371da6d4a85cec7e36ac53e714cd634537494c3261357955840b65dd4c735b8c52292eda9e89220d6d3419358f335a6b419810880b37f8c86d37101de0615c674e2b508b4bcd5683375b56bcb9d676bf1d652f0e013f54afa18966b3381d8ccb (by decide +kernel)) (k 6 8 13 0x3ca9ecb5878cd277b1dcfeb0700e7b189c39ca54ff189f08a9cf948b4506217d03c6199d13e312a46a6188e8bc4016d6bfc7e95074a4c7860400eb676af188dc735eac86a52f2b6e875c2d4a86fa95e6997385799ba5b0f46f288e466327eced0a200e5fa5d870ce4156894a46d2a7e73a6c833ecb8e13294a6ea758f3dc9874a110f73fdf7201abd2e46a32264aa0297badfe950e35cbd0f7855ac19c2e9380a013b53bd41f1b6950d50b990566c3e68c19c3b499f4f2571daf1e942f04c90c6e332fc6890a70675044f6b (by decide +kernel))) (s 107 (s 137 (s 121 (k 6 7 10 0xac8b74615fa5d92e6f78602b0752e18d19d4d852a69421b57ca6791bac852a63ce14eadbe55d07c92bc36a8df2a08694e2b2545b14672e1534586e674ae148253468b2af88c3308bb68996ca3266761a9385af3a09a55f99a4e819f944723 (by decide +kernel)) (k 6 8 15 0x26f8bbd77cac294e40d3e06a67dde6a34f8486553d08a3619a93d62b90a37c654e898ae31af7228d75acc8c468351a2a230a013451af674509aa588d1689953bfdf2c202c62b142a04c5406236daf350602eb51af9d2c56a0856356c311b55f59f0c99d66e7e093aafd8922d64cb61630da75ea75e76856a4fd7c58e8b451bb06bf4f59250a19d5fbac9774a22f9387d8ccb525d759b3dd62d6381149fae9cb3ab4a4dab2da7588f8bc490c6280e8129a314a42a720b6f1c174f236a8207bc138b59a5247a90952e755fa6d70bb15f04ea3153f1e294c5691454c1646836ac54b6c8119d6a3 (by decide +kernel))) (k 6 8 14 0x25219508326f8c2b5807ae1a21305279d3af3a9ac44cd26e9ec31a6ca87d0bdf46d05eec394bde85f46b394c6d36667a1d72bdf46c5dd7c3e5ba657686c10fca3c45a6454d3d18bc299d20fb21b533e1ab3a521535a7c5c642684d4a6b4deb44c1d69f0a634f5a6bb412a60c41fc3115ea62fd233fb3b9ff2b11e9cb59f5a68b5172507580e18bc69d0cd6e97ae7511839e5c6e5504f496984d33c5681c126d9d71588e4644cb69df1b4cfb1a9ff953c08a4fd4835fe3956afc831498414d8685d11ee042dbe35a689751a71b5846d6154d4b04ba951abf3e164b5d6bf78a34f87abd08c99e8e8b (by decide +kernel))) (s 119 (s 91 (k 6 8 11 0x790269cf20916ec047740304b12eda6f791075a0e2b75ba8ce840d7ed7c304d65d42f3ad070c1703c522d7a1e0baf305c6e74870bc998d3bcd9e873bf6b919e6962b3cc77ea769f45b14bcf925490a3529ea6a854908326ee555ec5b568b636a10a9a4d91acd59b67b96c5acd722a5676cf2648d0675e8daac4a98ad60d9ec5c2dfbfa8436aab88cd0675b0e0679045909536284abc2c5a5119c0c36882e251884b86a91b8943edc4ae76d902203bdcb84e6a0466242391a93113e321b6d811033ad86e3 (by decide +kernel)) (k 6 8 14 0xc975c6e15a31b6cb4bf50be8f61826cf16e2302e36b0a3cf357a00bfd4872f322f561c0dd549caa7c0d76b035a2e2c11b9371d8f5361efacd979963cd6c6e30dbeb0ddab4a92819a99e29867cce76faa93d6e37c5eae17aba70a62cdcbfae9c2864bdd120398f5e21b40765b25f6d856693459c0e86eb278d00e195ae1aa53df6e9e4b81d2506c2e4f4785da64a0e14e336479b29dae5c09a07182d55a4299b012e5c9d2b2725c0ccb0aeeb75b1ff041ba7bad1374c3d943c68b332484e503d0765a0de019badc98b30ce22b65c107a7a2576a0d12a5c9665fa81293c2ca932341b1ceb0af6b44a0d154e627818a5802b8ec71b65498c94499916c20619918ae9f659cdc3eefa5c52c9b824808e2e89c9600b2392dc634c4b (by decide +kernel))) (s 127 (s 91 (k 6 6 11 0xa55096db1d95f65e3c4541cd978c538fd319427d68e29520567a0e1fad3c538dabdacf2e0e6eb76222da4540e36aeeb3da872da148a71913 (by decide +kernel)) (k 6 8 15 0x31703342b3519ac3a1881c8e60993288738423b3c72578de4c81d4d2a11369ac2b245ce8ab0ae72e4c36ba489b004d88409134bc149aa4d4858b369a97b4dd6674159574302fa6bdee1cbde48858d34c6d999b0cd15d3cc1a6658d743bafd74fa9c26bceacb5c9d192cf1af5458e4d468b146c3369a0961b4d2efba70fd3b0d5998df27473472836ac0ba1d2757ce1932cc6541986e6ae4c2c1347c3ccbacfad72199d6c30af6b1ce309b9e46bf57acaff53c9f10b8182ed7e5c6f4374d1edb916c2161ac450f15e93acf9933a592c2e4a56c477f270fbc599e7cdc634d150b8e596ed3e5e5b2d833f0835dba3e226f6ac72a7aed2152454a7c57a4c82f53f461b7c7c9b60d18183e6e31c9a509e5ef403c86d77aa618e4d385ec326632575a810b2ce99fe30aecbdac4b (by decide +kernel))) (s 121 (k 6 8 12 0xbca1ca8b567d102c1ca465b418824024a8cb818ace5a980d5aa2dd45809324658745ed4274be110d272ed6d5e2b85c66029e7595767b0ad73a790fa5aebb56b01a00848dc983746cb73748aed696d9e65642b6bcab3a419ed0bd72410b5adf21798db4d03bae87193dad79d20e11a3a4281a2c5e39cbc06395a655c8e036b6f9c068a01abd2ed24072c4ed2c4420579fdf4b0cb12ab1c90dab3a41de588411516a9199886106aef275b8e46a3 (by decide +kernel)) (s 125 (k 6 7 9 0x6cb1ff95ac55f36389771b6c939a3c42cdc9aed0aee7ea509bb8b3a1de6b3a58e549abf4d677896b53ceb0ac553b951e78f71eaf1fe059b97457abbec0cf6c8e36b0ac9d1cbfa5cb9d7e1c7c585763 (by decide +kernel)) (k 6 8 16 0x5cd1793f6aa3e0865064ce126eb993b93ac810cf5cf8d26c856743049bc32374a96171625d8dd363f4cf93549d317c7a664680c09e2f2c420796ad669d68391a8f950f5514a7be77357b5685eed9cdd7ea9953ceb2ae55798deeab27455ddec2b5ca9f7916e14a7a115639bae867965ae7daad779201495d06c4a5ba5cf153e2d66933ca98b45a8af41a162596d9069f5419570a1396a374b113774b907fdc6e96e5d66418c5b88da4c39ba363dd2a7c4efc20bc99b290e5e6c107746a7c8eeddebba84acd2ce5c23e473266e3a1d8e56172f76eed72c2bbc856372212d66b77620dbd951de57bba70b1ad074302e13bd4f67b8854e2567c227b8d0bc5023cf2d9619410e06dc6a3850fd51a92c4b267231a703 (by decide +kernel))))))))) (s 126 (s 84 (s 121 (k 6 8 12 0x6a85f1b756c57236b07ce2a2de89dd67b579e387a904c135a71f00468b7bc9505767f72597eaadfd42b5bd542fd2e8b078b83a7f8fea460984b9709e182512c3b4b960344c02bdb3f7cb1cbe67ea0716ec739a13406e582a5e0ab0ae8605a661b25e7397ca00571f8f870e94045e1817098480b9d825c20b2cf280f6b8e860b73280a0dc08e46a3557223752f8bbc8639e0815ce0b05a33f1f289d1b95456ab478160a95e848e6b (by decide +kernel)) (s 127 (k 6 7 12 0x8a19f3a288dc73796d100a87c0c0b24b8a18b34e594d1a11ba8160aa88eafdd03cd17966e7d54a267530c4b6cd28972c22c69aaf5f5350e07d181597240f42c14bd096483755e80765bc65bce509ce407acfc6c575c245284fd36475f29ab6425df36da1dd06e53d19cd4250f1a82cb02f6b (by decide +kernel)) (s 119 (k 6 8 12 0x84b6aa5cb0ac5d5ba751da4284b62ecb45b3da89196690ab551a976b6772dc719559bf4b41a07b97490a32d2b1d162a55d4e042b05fab91cd5262fd74bb2f6bb583f4bf335d1f496121d640562a87d2ecb5572e490bc69e335e2a3854f237188d141b4de7c1c81583e57588443c171332d16cf8f8e2e8b71b01e97e900134c6d17f1e8718a50b9aa90078352ed66a46c304178b289b8d54018d41c8f008c129368927bbd85e0a59b8c8289ed024406505130ae1e66abe73582b259ccbea02566e4cb2a3b2eeb (by decide +kernel)) (s 131 (k 6 7 12 0x1b2d991e57f02ae2894817451fe39acb6af770672dbf7a8f2bed67975caf0b16e3af727aacdd059c46e538acf6db7caf55d3a43b17a311b94954bf36b904683f532a021c7e39563edba1fd516d0dc7031a7437681d3c01a6ca294262af56a65e958fb2cde408d9469f8eeb (by decide +kernel)) (k 6 8 14 0x4af2d87c99e8c11aed42fd377a3297494aef2a4af16558ad72e23f1cd79963dbbd1d45a65bad7e5000b977463447232da09730647410b02e072341456ab30485765e574cb1246b8f4bc7b93a2e45f95c13e3e2c1fbd6f06af65bf914dc5683717e2106d54b139d9ecf69959fc4e4f29b2d0506dd34cd9ef981a739e60b1333f07b2d91b9385b67a0dba6d966411cd01a739eee45ae13e34b567b99395192972569e5784d05a19292d69906cbebdcfa72bf1e9615817f983c0fc58bf55ee85c95c8e119b24ce2347e39ae8b (by decide +kernel)))))) (s 90 (s 121 (k 6 6 9 0x750bf6f91bb7f5fc365bc1135db72731d4a82b02e17be8e1df17ea1054e71ce8697391a0d5e0170d470c1297fcbed3eee3252e715c2b4e3cce05f4d7230b36e76b36870c7711c8e6b (by decide +kernel)) (k 6 8 13 0x4933b0cae8942dac1307f5366c82ba3c5512642a232ae0fa9905b6bff5dacb31a3db85ac40bec6c77166349ccb945e5302d133b455aba734196231513a16e7fc8f00fc503e0f62e8b9af1c786a78daa7029cfa95361a4d63f0fd69bb075a18b744a8e18eec72e43a30aecbdadd7133c0ba2f19bf1d3d0fc0b6e32106a3b2f1c4a0918aa89adc6230e60a9c8e686207140f9a82d085374745bad5262f5273c552f8b65c57ce39c2f5e245cc143bf266bd1b8cf31dd9506299620d8e6800ba3c0c16cbb1cf267509cdc72648b405c066d41a9359ae7410374b1e8336e53d1e0f54538333f5f0a5f8ae59140dd6bab536caf0f37ccb9896935a85c13c0b55a4b0c526349a679a72f554981eda1b85eb85c82c99897a3e18d3 (by decide +kernel))) (k 6 8 14 0x20df3f1cf684d90e755d591d96230e613712a5e09a1380343cf14e3b21a6835130d0c6982a1c6805c0e163205a50afd6d973aabd72006ab203b88c89aedf167251005fa60a6ba2f150f03e0e5348f6ca736035f062b778ab2ed0812d2d8acb41be7bbe46dd2811b8c39ca8d2680a8b059a500950059130503d5367a8d01f8f86d4c102dafae3cd4acac0c150b07c069aedda064f4abad468ab8c461cfd7c59c1205cd517a3 (by decide +kernel)))) (s 132 (s 96 (s 115 (k 6 8 15 0x3e64e89f156c8d79e337b28735c85e67c2a168f06ab64669920ee845c85eb9467832a7759edf542f04b6e47e6d618333691f74c34783f4b2a775e6cb75b0918d305321e0725349d0a5866893ce201b57f903c6d6dbc5a9684e8b54c93e62fcacd234ba51867e98933b7c8a2218cd52dab85c4fb334e808ef93a1901091f39502a3d4b427659261b986bc38ab416ac0b853eea5eb65866180b95a86a41c57ea0019913440481481688772251cad03873143d119a473a60322c462a9dc724590d0021862582d902142186456394da7d321c9b711264c79c285a6dabec6d358feb15c221a8e9e52e4ebc9615b4d0bd8e8c69a17d51d30195703 (by decide +kernel)) (k 6 8 13 0x64ee026e0d8b11af8705a00703e06888bce56e90181e83682081f0d0b94e833e1c978fb59250ac68822ce821e05fe4019d831f35d171b53215c384d4cec70664a77c570ca60b010b728019dcb52735a24ef100146083c7cd7b40a972cd6f598d527a806ad55af31d28b772e8bb53506e079ac14a42e860591324bd196b80af6ad5cb21890147c06cdce22e572a96c2736c916bcc0bc55eee355ab924790c69a8e940f03f260e0751913b4f6759a2b9d883c25e94f07ec89f072669cfb2a74a2641c8b09a07b51a78c8ecd86aef0351b8ed5572f52ea322623471a1a11f6977e4ad4cbd388d125df93c32231619c0e5247d01611c178fcac0b4600f1dcc1c161be8e0b0c8664e74c19fd775873 (by decide +kernel))) (s 121 (k 6 8 14 0x750bf6fe3b2532c70af6f0e76b0dd8eb90bfdbd92d7070c5f02181cc47798be03ac5f002b2afcb6cb9f0a287a1965cb950b23cfb34783c16b941bd60ae30e6037b2bce1a094527aa822b1da0cf06aa0c3db7ce29870d470f91af9477256a60cf927dd4bb29b4f9c1379ac494067d971ba50715ae60abb89cc2ac30cf44d49cd6335f2e4e63e42b52d06a519186d00d6be5367fba5081957e5a25a8468f38876d041b0e185ab538d61cde6f1ed7c2f7a8f52bc19ad4e2d36c13d6639ac0b (by decide +kernel)) (s 115 (k 6 8 14 0x1515b662ad7957a9aaf92d0645725eb439235e6ab76baf7614b6dd8f8385daa8fae6a3e1c5e6ab587231a73b518d7cedb1fa92609af11924c78ce46ae74f056730bcc9227da91ae57bc1e05a739595a2782d59bb569c920cf894bb586eaa0c56ed5ed76a224b61de74fb56b259cd9282d09d707498ae2caba2c72628f7285baf0b435591db30cc1e27120e585e6199552d138dcc8a3619cd0651f0c56737831416890bc04968455c0c96c6b128b83e51cbb2c507a269975ae712cfc545a9773d6cd56df2251ccc2163919bc5c962a2bb9a1b979341b81069a8ed361835ff98be113d870d46395a09f21cbdaecb (by decide +kernel)) (s 119 (k 6 7 12 0xeca04259a445ce68b215871aec2c6ea3405e2cb506bc63d1c68e1462a87a81cd16b91c91c598a6a88499b5a84458b34e6aa94b7f8a6864cdd68f38805bf499b0d4f0355befa04fc4c8e13a056a53818ac0d0c353b8c474923d841fc1578573c60fe1c58ac2a242be2d1813a48d68a492587a5f0c58ea702a1a0f6b (by decide +kernel)) (k 6 8 13 0x24fac72a82f2498d0bd553817a2e085b5ae68f552bf8edb52885e55c8adc1e216765badd6ecbe4d93f5c1745e5302d3697759a0dd46c7a148db3c45859aa393b8c942f3da05d16ea17b90a50f12f6b87aa393a7ab55ca48b13f549681149d5280ceab9491763ece9e44a6a98b0228cf3634cf10a4e47660f62ecb328be1a3156a2e68a3d66b1e0426e94c1998e164ea46ae05d07831a72963c73c31af492eebdc160f52f14049cd8a8b1cb8e6b (by decide +kernel)))))) (s 125 (k 6 7 11 0x12a4d06ff799f86bb4c2edc1ed68923ede1cc14a8d9a6e57b16ebb7882ae1f96cb5861f4f7169339b3cf62ec6396bc39007254d1515b8e4f99a5a2a5e0784262dd786635cb02d36e246bb97d95e46df2f1304c598c92bdfcf49ad4c5b0e6b (by decide +kernel)) (s 119 (k 6 8 13 0x3481e29518a48ee4dde6b80d33c9044298fb2f86d6aaaa9cc990741ad94e7a5a4db2e188df6c92802e89f3b5e89f3e264865a261990df6c97e5aabde4b409f9e1af344d96190be0695da5cb32a3b57ae7492feb41bd342a062335908b57d56fd54f836e37d9ba7c9b8de7e263b619bd68bdf35c6d91c3ce3b60a19c9603bacd367f248bb0290519a9dcb85fbed52b29a03badb2012ba50661409c8c46e3 (by decide +kernel)) (k 6 8 13 0x372758a65c9c0bd9d19203a14d64bab0dd99f9f6f34ea8235ab63e26d5929138aa51a2895323c14cee38660a870540871dd21634f070d1ece0d842c19e50f02e0653768aa140bc280eeb29b292afb5e6d86e55c8f29ad5d8634cb6ead1e3d6bc2dba97ad78a3baf06a340bfaa1e2bb2e368979dd70609577fd02aac170e4374950cf2bd8b81f96aa17937bafbd8f8502daf194d53925abbbd73b7a67d3c595765aa4aa07e5a8d9af4b5456d7793bc40131a7c3 (by decide +kernel)))))))) (s 120 (s 115 (s 121 (k 6 7 11 0x264ef1551aa5944f119d728578bf6b0add30c6ee1b50e27c0c36ae42ba0c062a2a8311e2e0d49573248d464385a0e911b951e0c3285d96b56a36b5ac14287423547eb9477e1e10a7e9901b506438af978f5ae6b9cb29f766e3c8260eeb (by decide +kernel)) (s 133 (k 6 8 13 0xb93243cd5ce8029a2d8a354e1071c702b98d72fb6898d72a1637d92c4bd50afcb44ecec3f5b3b9e56abb971cf0dcef48973e9ee89ce6cb86d7bf863588d138a17f1c7f66349fb437a02b108f14f0cd5325b1cdeae9d139cb80a02450f0a02ba6acc140b4c577f2a1e5145b884d8906794161b053631e42a9dd3e035956896387765bc2863934c2438e60a692055d53ba7caa4f9ae7c759b937269d754eab44b6d0e66086e351ea9938e61db1eedae0516d218a50f00c78d60d5f240ab4fb9ec6cad4a79b0f83ddd26ccc8f3b1a3c419a2dbfc2be195739b3facdba6e9d196d03fd374c86e9861876c661c64b41be65db8f3a9aedde6d56edff2b6ff726f35c5d3d1f0c4783 (by decide +kernel)) (s 137 (s 91 (k 6 7 13 0xe5afda96e6e92add6a9315b57dd0736db61a955877cb16babc321faebe2c1021555eade461959b54f242778f311f254b7bb5e55f0d5264466d18d469a72f9215f1c2d52dab31b57cd1d70cc86a92abd011a27c10d522b1e65443 (by decide +kernel)) (s 101 (k 6 6 10 0x3a648c9d5d99d315d2a5f6f1720c2a4c128572a8ac095fbcac3255293e200a6a37587c2a61d68cb4274a2cb2f69961b2c66b4c769caabd972aeb259270cdab (by decide +kernel)) (s 151 (k 6 7 13 0x113eeb90af636586291d267a578ad452322dd8649d05cf19274196a407c233c56a19b56e34b843d5a2e0b355a395ae1990eeb249de140da7441ab24813bb8aed315b3dc3374bb3b3c4b3d86d762d604afdba75bade84f86951193c292352623 (by decide +kernel)) (k 6 8 14 0xdb246765f084d7e4d824702ba110df6bed32e1c9775a24c7a6c72be34b370ce56bf626e9a931184d13d9e4156196dbe059637da6395a8916762eb7da4bc04bf5f02b648a4ecec68916623655204d8ef235cf0c26d8cab09a5782f1d8689ebf6d42ce56ae78625aa54b89cc61cd3dd131c89ee36a36d4f99a1382c9e1412e46a34398e71267c1718d03639c96396aeef44b0122211c3321b6ff8605754c80ae1b58808a4c46637ca9e6b4283f5bfd14c81549ab386053b1f7354a93818f4a92dff0ccc3b237ce01d9d8dd5a995a81549b0b19566343ba299f69fb1dd783 (by decide +kernel))))) (s 131 (k 6 8 12 0xb95a0ca1679e03ccf2135a9ae7870340b0ad532763c56c4d7a96bf86f595ef966e4ac329ab35e3eab929d0b6d9de999725caea65fac9615c29f35af6bc50fc48e7c47c7c5a325950ba301ddf694b991e299ad5263f9040b4a749926437503c973903e57f9d3fe509f8dab4542e4b7d2ccb2737ba46b3204d422add1c10d6b330af8bccfa4f9aad2ee4315a473e3331e7994a211d2f42ee6cd1a2c13b1ba41cd193e7c97a6746676332eeb (by decide +kernel)) (k 6 8 13 0xe50bd8918bc36d0ba5578200eeb748043dd26cc192e32c95bc46091d69041731853860b81e123c56b4a31aeab7280f1554eb4ab81395f2a1d9bac92fbc9683259201c29f35af6b91e4dbbe0bf136d152a64753ae796abe50ad0fb5dac9cab09aa709aa7ba79985daf8b79b27901aeeb8ac95d4c0135fb5ae685d61b5a817866eba1655aed209cdef75d7698f89f357903e48d46b5d96b9842bc38ddaa4ba53a3282663871418cd4f6552b1f2c9789f312e1a8fb338f748d74b8cc472bb5c73b5c8b9582eadfb9cad1325b6316bf192f3399d190f3265873e2d3265248993330ce214cca198d68b74fb5c8b176e6cd93b5cc9f348b2188d14b5725a8eeb64aa68be56396ad18e45f04c9b22cb51957c3 (by decide +kernel)))))) (s 107 (s 121 (k 6 8 13 0x27954607e248332e9bd72f2a9f85f662887596605302717ca040a71fca6409e2e8bdc85745b408e15d868bde093af55f5c8f721b738a7c385238522b4188dd6e1b7f2a7c1149e242925a535ac36f1e73598f786de2c36f1e434a70dd7a4b5e74a4a4b5e75bcf8b2a6b4fd497c617b57b2e84d4a7cb57b33e2d0816d6a8a730d4c178b827f982157fca535a7caa43cf068b536b37dcee4cb41853d4a169092d701b08538ac86a920bb4cb5ae04ebff5b472470af493ad0743f5b15f9b4cb4db8034098e7f877e0c4723 (by decide +kernel)) (s 131 (k 6 8 15 0x42a938f25f181056b032e1ca7724029ee74b2dad7f9de86ce08aa5ebe219857ea97b0ec689b38f257ce0472e09e2f53c3c4953de7a986663e55295f1813808f125b4d2d5f8d0bca96d256af1b53d18f1474588d06e0403c17870b0b5dfc767948805b2d95386e32ad9288f702f5409f805738a440f3e19adf26f733d4fb0ed4d2e6ccf196d25be3f66caa7ae7c6b9d7d9162b54fe0e378177c28cb11f166be7b1a543af69b8f95028b9f9dab75f2e5c2da5df28c14a5f25e9f254818cc3a68936665d8eeb (by decide +kernel)) (s 137 (k 6 8 13 0x3c6a52c4a46982fab0fb959f3933b3b93f1b89afff8d267758735da0350f593619e04c472355a2bbce1820d640d7351ae0cc57c6ea140277fb31a8d753658d868b760f9def2311f298b035f970f11e33e55db63bfea532a508de4e8eefe4cf59e35ffc3e29dd74b27a130d6a48c2c46acf86c350fe2ce4b297541d8e86c377be4e72e5b713b4ebf61cdf3ea8ddb6e8c86214c3697287ace123a3a2bf08e29953865b629e77c89d060491a8f1217ac23adca88a94d47ca17bc6896a1736ffb18d3855239a5ccc49024bb99695ead7a51b0c919e3899614ec3a5c21dd75950a452e5aca96a4aa7595087e1b2cdd5294bd180d85b0de314b49190dd54bc500988f8b (by decide +kernel)) (s 125 (k 6 8 12 0xe52db7dcefa9a0c4bec7a39572f498e684d1692d9f4743cf2bb963e967374e04d59288023ad078592e3c392f26d01ae8d031a4dc69c9816935cbb100f75aa69c698337da3467026e35162257793262e55cfaaf2a4cf47c30a68a0442e8d57d1a28548d02d12608553d3a10b9fa5b6a6459a0f26e4daa7a32a749b3fe36372e4dc36e168e9c2bd534a72b4962687a4a574385286b90e61943ae58925a3e1b0d4699e0890a6870da79ccda1d69e67954beca9d4887b3429824cf02684f8b (by decide +kernel)) (k 6 7 16 0x856f0db17ad0d30482649ab15a94a52475a2c7950bc0a4614d0fcb87a9724cf612596d459923fc9318614f46ca3976e3921b0d926c33c28c5fe5412dccc8790e298299fadd6b953505d6f25850f2d5c8a4b4ac08c2d59b0d954ac40d72aeb57363d671451ca58f65c3c47c5e8eeb9c957c3 (by decide +kernel)))))) (s 119 (s 91 (k 6 8 15 0x2b25b4070c565b40e0ad699b3e820e4709aa11c124108b45cc73a703daf43ad25384a992d1af8f0c09494620e4609e56ad2874557c3ac947cc949f5d181379856c3a2c193e25168f18f6915cadab01e97934d9a78acc9d00696158c54872d070bb73a925af6bc569af0a7642be5e64d186348717ced467256819ecdd1b5ec3525d6b98cab792c7325cb54c861374bf2a43dc181b747c325761092aae845ac36b732e6db6dffc7c56bc5ac476edb4eb41ca7435fc76e36d422d7acd86db51520535bc33a7fa21497664dd7354d0765d26f82a8146e694c26a576ef8a124fbc9d6410714c1526eff9aa10fe966e0066493afa66ea5d921a1359b936a9a0ca9c0c116153b30746624a4c48040ade46334e9872a871a729043c0de6910138a6e3 (by decide +kernel)) (s 97 (k 6 8 15 0x49adc0c85383fe532a4c2c165c2f4b6c8092ecb49b07c76f56e342cb2c6bfa5afc3de9f6c9f037dbc31e7896af6f00329413689e2ade4fdaecb0acd459c781633560f3459e4dd3c0f32600929146a9811a9b3166d90aecbe2c52d78318730c1e4870cfc2b5cd8e57f2678502b4ac3384ec15a14c59b8dc9acd4259ae5c1c3685f6ff861e5290685e0029ab3ee72a2ce3dad972bc70095d131c8573201cdc58db60e94c1d262d286b958669c732374682102e064cdc686619f7703d274a480f65ed743040f8a23e6426dad605cc075903d4b2129040f3cc0ce98315e56d5ca5995444ed34238a49a8d7c5eae259884fd7d965c58572904b33b199783 (by decide +kernel)) (k 6 8 14 0x1237942b5485773e07eb8477e920d0a66a475a0ae334ebfce96335c6e4f94578e14e86678526e8ed40a0723c6b8cf3659df8a0d4180d2c4b1a79952d3aa40f35166a48483f5d39cd362920dcbd16bb436e674ff41426753628dcfd4d895d6658a545b93719cd408782178d70a76a67b8daa0bceb750a02a2096a5c0f058c122c1a38d33b9f65d1c66b8d639d724c45b68f1aee350805a1c09f9b3c07a5b93c4bd69f0ad19e4b4e43214b4ee350ffb50e75a50160461838de8e6b4e699724636165857ea6b74f5261e274f31e0f6b (by decide +kernel)))) (s 127 (s 91 (k 6 8 14 0x858e758a97c90ae09d6e75dabf19f09321d6454d90ede5881ab2ac9342062a3c349168f94f92107458171945b87a00324c13c5a3d113d0fbaf42298e62aebd0a23e6837480a3b0d3e60c79a2b133399ae3133e492a6810d0e85ee628757cedfb0ff2f2434b2bafdd0a5c608c06490598ec218f39191324b845cbdaf4576f25ea5088649f3973c5c1618699c68e14dc7acf920e1f2bc54cf1649a003148f32182d409b3a5439110dc714eeb (by decide +kernel)) (s 95 (k 6 7 12 0x6ca9fab015b8537ceb77cfd199a8d6ae09eaef711a4dde916b2dd6e356785b97651afbdc289516e1e14423aed59cd7a1b0f8a465ae4caeb567430504ed1bd096e5773e2b3c2ed4cf52c6b896b9804a4ad4c19e752256ae3c06131987ce8b35948f2a6e8e0e23548f9a9821b3c2e736cda5465a66665b2e315fc6d5dd783 (by decide +kernel)) (k 6 8 15 0x49824e40e3cd26a1ef47dd068364627dad2c9d05be12dcbd4e37722b75cf2e330af9459b9516a973e0793640e60627d650f0075a58311bed9da9350f167bcdc825ea3dd0680df6a9f59abc890b01bcf070368f635dbd9f830acab2543a4dd1d1e1b4b37e4418dc6e5ef2d35c391de2374b852b1d660ab79185331d0c73b5c735dedf1331cb8f5281c257146284049f230cc9d8a5988d410fd48c8b82b71cf04c500091c97a5eaa31dd07a1928a1f1cd0f21c6832c73eadcdc34d919d67cc4b1a66344fc7953d3831b0dc36977c68e7910c6d9b5b64e7c0566190a1f0123b170cc6ba188d03ae479b670f0e559c50c86b25a0c14e8e08b953c79d2c5701b831e0eeb (by decide +kernel)))) (s 131 (s 97 (k 6 8 13 0xa564914aef3c99f333a57a728860ce40e15e314a5e4b4868585311a84f047fa54f6611fbdc798508d42725ebb3207097af6bf4fa6660ceb3e4f1d8ccb27ed9cd749bdd16c66345450ff02cec5578b69acde7b1bd6d59ab51ab55eec104e1330cf6ade7aab953c183cd86dc6b3f0f61b95b3006accc6a0d7f20c42e8accccb6ab1ed608e70f70756e4723d408d0382f164b4cf6e0f331ea6140e45e299635913 (by decide +kernel)) (k 6 8 16 0xfcadea7fe5b80aedca9f8f96121433ca997296ad6b65a75cc61196ce75c2bc4abb1371a17b12cb026976ae943d88fb42b618e4e88f5190e550b88780971a1358fcfda7384b973cbb3ba6391c8deca9d962304b9116abd49174a3c010b54e4e390a6372b43c8eecd16af45d985765a2b5e17bd65586db2fca9cc4e0ae35ebe51b08b85a1425957b94ee27b52af53146a171b9e2cdd0f0a6215321e940c0bdca1000aed93e654e53e2d68b4c79c06970347bd77549165607ba61998904a075ca1654d150bc1029883c11b2007a592dcbc69d284d2887ad6a3226fb412afd7f2b5b812df695745e3e89fa78f53fc02406c3b1be5d349867129625fa598a7f8b1856e90c9f16bace53702ff3d672807a5e27f3e37198ed58914f3811f69b73a3b701cab13896b25e271a8f6b (by decide +kernel))) (s 143 (k 6 8 13 0x842bc215e870f29f36b06f30d47cefcac09c9625acdf0038a565406a911a0d5b82c3351c678f1ce172ed6095ae3f6acf615d03db0e1fb7f15dec2fb1e256fa49d7acb13761d20c335962674ec81ac4438116b453a71d568b8f9c29fe6c79dd9e978857f3ee5d2acd07670272f52851c59aadc0b21a8e8be5a3c12b5c1203b3c1345d9ec2f0fea1c13b920e7e9e7483de743451de6f5418681ecba573f142b43ed619039df099455a992172f3300f4b6e0d312c10c8e58986db7fc304ba4812abdc86dcaf128c3af12990a76fb72d07b956e8b4586d8af52b4e97c451d9c921b9585301e96fb58be96a56996d0da14c441c56090210d2db04cc779320920c064351913 (by decide +kernel)) (s 103 (s 133 (k 6 7 12 0x5e58f5a95baf4a5656cf615825d6d9fd6b51c65884b450fba15fea140dac4c68e5a362f385a244c59faa111072870a251886f709179553dcbde625fa9e56bb9c235e8986d1ae410e4cc369d697701201cfd2e2c219130ad921b406891e858534d16775e30cdc8069a43c428e5b7304b87c4a2d76a95ef24229a0d4743 (by decide +kernel)) (k 6 8 12 0x3242bae76b3ce1fa7626093c9f13ba0d6ac6b942310530859fa4138592e1f0c955a6b374f427b5857b93a422d565afd2eb2d785663588144351f2c290dc97274c5f682b43dae967b4122c726a02969f0d46cfea3722d7c58e412143a6a43e16737950617b1c36b964cd7217e942437251e4d6e312e428a106b4c72b5d0c13478cddee09a3c2bb3dde56be92d0976ba7d1e00b6e4d2a69774b4c66bd2d6e4d16a13d01e1bae56a43ed7a974a1dd36ffd2ecbb2da51699eda20bd4f54a8d6ad41042d6ba1913 (by decide +kernel))) (k 6 7 12 0x32698df657ff768b711b8ef254e49f1c7aba415b5d167904dd2cd72db9b6d8a526542fb2a3350a68301a0006e9fe9d200d8dcf0b3575a75a96e9abce80ab36ef09deb4d468b5689414dc78adea9d3b167926eb40da4dd096ff0da23166240aa371eab9751aaa3688ccf2e71622a650396a30a745f1763 (by decide +kernel))))))))) (s 108 (s 127 (s 91 (s 85 (k 6 7 11 0x306d1e06a1f40e40b266936d3a2c7408b148f2c3d629cbe121a1f6586d43e29b887b2ada8b48a863cc7202668082eb6801e6f5aa6090f1e5280e4644cc691e1803c6e655d23d891f2f2a376e64b409c3e0861921c55b499e3d1cd6e3 (by decide +kernel)) (s 121 (k 6 7 10 0x737c43bad0ee2514872adea508f9e2a1f935df0907df3d5a55ab37843c2d82fabfac92edc7bce7f941dbfd41709ebef8eb6cb6a20ceb4cdd71cf77b3c7943cee8507be0ef2a9309df1bb9597799e777a1c8f26aa42bd7ed52d4e8113d603 (by decide +kernel)) (k 6 8 15 0x84e367c4ebd5fac3be0dc1096747434592c399387e9eb45cce8dc7e580d0275e1cc5064e0ee75c309d7f41decb45d16372e07692afe9ddbd2b9756a742d0eb947f29abf18ad845c88b2f42ecbf9a2dc89af149b3fdb94d7f8cc6937f5315b89cdf71e3822c87e5e67176391b2c789b7559390ef9a20dcd874eaf93e46dd331c21b8febd9b634c66cd9b59b25f3a33049d72ed94d79b05690c57ce633268be449cadaf84cbf034b959b461b384cf3038218b384a298e126cc6be4e25cf1f5da4b984f29cbb5a421359f466d3d5e2788f3c64580eeb (by decide +kernel)))) (s 97 (k 6 8 14 0x17941b54e78287e15d35526763acd640f6e30541a4472e135f840d7991cb3765b95c0dc4e9e1623aca57ab59fc3e08142dabb18b34cbd38c46febc9bbd38faf57461f050b8c3d73058b3b1b9335e4ab1cf018de0b609bb50120be491e2dd733dcd456b56acec66a478d685de5abe9285b8d0a40e63227431c9b1afcca3c565d0b15f9131d51e689ef4369a8a17ab85e8fe6acc96aac0f0b40d6230db4763c821e570bd095cd6b92cb8fad669118b2d54f3c9362d33cad099e572963f33e34703cce16036a94742c41929b4df8dabb1d66b3be77be7205b56296bf9395e118c07831c8383450e87d7ee72e355141a16cbd4420b6664b72f43a1e8b68b80d08cd608b382f135ac5d33958b007836afcb (by decide +kernel)) (s 95 (k 6 8 13 0xac8b7a0036f20347680f2b0a6835d2b5a174a074282cf2b4005982ca2678966b35b7f28064a6cd3f8fb6e92d36af07458285725b45e7c178bb1cb0bc0e30da075a413a746ab4cfadaade88dccadaa082883c552c41c26ee15355f6e6ab68683c2c699e753e34015e73e762aee837a3ad32ca55a4cbdef4ad5a0d0b87cbea0b3cef73cb5687b270f585f29d0d86be30ae59f185c168cf2b474da7ab348f0d9e8d16c8378962aab79b0f0703 (by decide +kernel)) (k 6 8 13 0x2cdd07c66ed4391cd46f13e18ddae14f8f666d4e331b8c3437a1ae060360b4050f8e4d36892bf21cd1110f8e7ca4923cc923def9a382a3e1226633ac96a2da087c0f2b570bd0195cff10e44f1c2f4b5543c06ef71bd198e5b9b664b467588e6ba569be4ace37a5c2166e30cd1615ae7086bc70805281f4b0dbe5f1bb4db26aa05c894772f10e67598da6c9621fbc47244a18e406acda68801a5820913f23e6258d3072f074b3e1d0d1568255b8b32b55553adaba2e729340e1ff6a741c69174ad4074165a4d038d312cb38401b95a54245faffaf142fc6f0722596395c913a52ef0585a5d29173e63372f9ee14c06e583695a74a8329b0345bd0e0f05aa6945985354d9f8588c0b (by decide +kernel))))) (s 119 (s 95 (k 6 6 9 0x124188095bbe9f87f1fa5950f158d3250ad3e9f295ae8b3ce9eb275e399e733a3aad00d7718e7046492c5d86e12c50a8306779a192713afe751e9703 (by decide +kernel)) (k 6 8 13 0x22f151f6a8853d23a2266704f5e59e521d28f74269783f4f5fc93ad6b45be7c242e59d2d1d162923a0ebf4b1a2ed7aa10a696e5c0c0b04e5ec3123857a5526d353be5fa5e0d0ae5c5be193f467598e954bb29d7a4258d319a3355bb9319ae5c59ba98874909c207ad743a58ca578a002391d615e25282f04e5e63c1ed609b3e2fa5948edca326f32a7a9cad2f07d98508f5ad70c17ca42e1991a1b805f13410675ed78a87cbe2fe541275ac69c285f2f8cf968f57d60ded50ad48bcd22e872db9ca6920cd154d6b5dbd489de15c24e9cb41d0d11ee837d8d430fe8ead66a17f3e57a5c0d36b9f09066d9fad2dc6a3 (by decide +kernel))) (s 115 (s 137 (k 6 8 12 0x55b89c4a7ba8d4728b3f552423a278046ae60b2bc49c692d83ec3acdd193d9bc571cfb988c155ba8e46ca244b63b84d2e649b235667f25480d91ab06655c0d6604d6612d8e6d51586d30f98db23560309a15cd813426c966c8af46136942be325b33026230509a7c000413956a3e2cd38342b03f8450027052bcac469a75807e2cd9aa596e5f45c4613601b335b45caf6e356e368f32e0b35b540755a39a44715a8dd53857aa95edcf39f1f203a1c8d7cbd6b92bfc60ce95d9e732f0763 (by decide +kernel)) (s 133 (k 6 7 11 0xa4c2ddf7ce558d74911fa628af1037982481654e730357690c6f30054311b14156341aa81eaa3dedf2771cc968c478910d09d450c731403a86f2ad3342c6b58e48e8adcf409c6fc5a6e00db82b3615c2906e68650a7807998f1a3c415016235045e0aa772f0a57e8e49b74a6265373a1f8c4699e0cc1d8e6b (by decide +kernel)) (s 132 (k 6 6 10 0x55a3c8849220e539ca8d08849bacb9d46da6dc63ee693015e8f2200d021374cdef9b165ba40fe221f044b25d16ccc3294765bfcc11746ebc3b24aae9c688e46a3 (by decide +kernel)) (s 131 (k 6 7 12 0x46a9e8826a10ab7c953f4c159d5479bdcc7a933b25470b04c89954d60d2973ce978e40717a0434532d09f64c92814a1bc86a4e9405a7eb36e391e00b7fc8e221a8f324344a996a38324b9ad165908b14cb79580e76c979c97314e578a74e940b909dec6ab73a11197e36aeeb (by decide +kernel)) (k 6 8 14 0xa5ee7adadb51abb754e0835d0e2350f44e213fa4d2a4c6bc551dd6aaa5d45de04d52a1942bd508d21a0c6bfe556cf44c2689c80d78fb0dbb55bfd4775c570b07e29521d9483528bae2bb2d73eb72836a1323b549c4739abe4ea34384d1bcc92725aa06f7aeeb15a513c6aa82b524751a0e14cb91daa4f75ae50fb93ee75a921c8e6b8ac554e2a6344f270ad068a174599b549eeba4f2a924a4735c1644fd2c9119874c109d0bb73948570dbc5a1775bc4cdcef1398e4f1119a148d79d58e0b9ae8b (by decide +kernel)))))) (s 131 (s 121 (k 6 8 12 0x65b979de4bd5b2dba41f972b21ad42494060c0c46ba6e803427a963fc7240795e968a6b72a96e980f4f6acf3a51913e974f0485663426d5b5ba68fa54a4608eb748f722cc735c247b8033828b1df0f21303f53f78083a106bf4e0d0198c8b060e0cf74260b5634299ee0731d0eeb453e0de61d3659590d33e2a771af7badf294af359d6abe9827563cd3eebebc5bbcb325ee8605235c8d2c06a3 (by decide +kernel)) (s 101 (k 6 6 10 0x5a6d2c314f5695e7122ae80d4e603639b5025b9e74278901d585e2402b7420385b55eec0b3c83208f203025add61e84f198f540b929500e472503e96e3c6a3 (by decide +kernel)) (k 6 8 15 0x12da728cfa5b677b99d6896000d2fab255a3e769aa04a3f4d8788f18f049332b070b4218e94e854f3906ad736b6def77635a9403cdcf3d5e1765bd15609ea63d36d931f6314d859b65b1e55c0e120212030f6b94bf289407433530b9da401665565d673274b1a946362d72f7ab7f4e8822d1af3a7c9a58efe4cc7e3b1e6428b3589810142e0e59005dd163d68010bf195a1072c4c4f56030b22eeb02e5307949f20f0487a8d4a22f1a133a9481728373e2170782b4f24f9d29d294e9c4062735a356b94afc942665d2a112b01be9f2e6588d4aeefae157995af4ac0c0519761d61a5c0fc763fcab7366535e940796d6cab30ad879ece8ad94a64c9697c93e7e7de663a2e6b (by decide +kernel)))) (s 107 (s 121 (k 6 7 12 0x3944423906684ba63913a8d2e37f2f823f4685663e502e864b89d2f47315fb5513a83174dd6d1e0f3bc0b7afd2c703dd6c1fa9614331d168a0a95e09f2d9e63c19f2652d4d6b40336ef024e80b8418cc0a684f8b75b07a54243160b3aff205f52438bf528b509ae5bbff382c4723 (by decide +kernel)) (k 6 8 14 0x17ce3dd16a13f8c4f3b109c6bba22db7de7a4d258ff159b0ad16e86fe563c0b6275903d16e8f389c6b42e866a7439adba762c47c5c2d1ff257e8adaf5d984b559dd252f5e8605b1799b7ddcb7e933b4946465be1adf209d1a8c13a72a01aacf8b1c9b14171bb88d750a2e6e34e99560aadc14c0d60951e8e87e3b1cae1ed942c178a168ee4e2b1c2e304a287c56781f8c08e399a673ee4ba725d3c1767727e70212d0425a4b867b3d082d880b01a948c253e6aa67d2fce04e2e8b (by decide +kernel))) (s 103 (s 133 (k 6 7 10 0x4ad120d2bcf2b4d2a2e79826afaafb1e636c8af76633489d9ef12a3dc8b254d9de42f0a6c79e638ec0563d0785c64af148d315d60a87ba32526b17758b38ca02bc2b42ef2aa7cd23523e7bdd62cc36a5ee785644d1aca1d39b4d9e5d30ac9a0722e0472d4743 (by decide +kernel)) (k 6 8 13 0xe9e0e568b508c427f5775e148f7ad06a1411681287c25a427c5de7939407d2c4fc1aa3d257fc151c5ef207d2ecb918aba6afa530f90dcb95abbcb17e97bef3b523d2ef33ddeaeb01a8d2251b39d2feb49a34d4873ae0ba52e52896a2977b977f4dbeecb5ae864fd33aab109407a7e1608572cd9e030b07c11f05b971969accf4b320b0501e96b358fd2bafc5e32b05d5750909ba603d3d66ad7d0c5aae12d6e4d59fa79397e8a58eeb4d8b44891aac88b5e64e845190a1f089b962cfd3840982fd38df6f82c231fa6b3a3aae46a51d2120a52cc63d69c7304c7a70fa501e96ea759130ae8b (by decide +kernel))) (k 6 8 15 0x334702f79f6595023826cf10b93bdcb974b82d72c54710e99db95e96031a644c1613a5488e46e7848d7a62805bff89d281f4be5bce3108140da61b6a43c274adf71301d0ed5c9b889d41f5dd4380f89d281ccfa5d96cb593558521f484644d4679b499dbba04241bb926e35a362e868b789062b16e3459eed95a91ae31660aae96b48ae3567aa35c4028b3051a12f8e082b91d1763 (by decide +kernel)))))))) (s 114 (s 115 (s 121 (k 6 7 14 0x5994c0c2689f058a92d6e0f34240010443444f09ad43477c168ca44f1a3ac068324e37a513fab5ae120b983d0f6b0dda96b3ad155c389f6ac35ae4bdac56a1e8f258660c69f689e870a7f9c3ee60b6245a8352623d4e1f2ba0dd4f560d6b45a3df0eab238cc17578b08d70321a8cb237c9d7207a3d4d45932e47059ed5aeeb (by decide +kernel)) (s 97 (s 127 (k 6 8 13 0x65b6fb2db7e89b2a22b4cb2e6ccd1106b4541b261ce6a1bbe6471e8b4060e5511c62cdab0a6e3456c2741170cd56b890ac15b44d56c8e2c599b325b94e756f29006c6622b5659326562cca6e9ff32335ad7eb76e177f1639b8e19c96598ef8853133e0bf57337ab4e595ac04961ccb30799e59c20092d998d7f35b6e9f59e2f566d534f05b4d5752acbdddd38ad66d7643c16d76e7934cb9577166b72ab4fb4e09be74e8a0fce29eacb2acc530ce872bd51dc5bed71be993b7fd97639b5e19c8e147afb0d05bd6a3 (by decide +kernel)) (k 6 8 13 0x4d65b3b56cb45c6a46fb798d78377da8c37366b986f620b32c3688dc6cad5674203795a19e6160fba635d9e4b42bed1edafdc37b129aa35e8c73d1d5899ef90ae23667c5b8ff2ab47b532e89bed33f6bc52c907a6a30c92de2757e9ea430a3e431ae4715ca46f8bd5649c6aaa249548f8f572435c8d6bc1ab9dbd44142a720a870b25c44b60b1ae46aad7c97e419e4d83df3c588dc603 (by decide +kernel))) (s 101 (k 6 8 14 0x3d2178f30e2b596dbff4213c54eed580c93a9e242fa991c56013265a32a6cb44f985327c7e12c7264f2a0ac33c43291c56196a83c79990e68e1556c2893f134e6197a603ca688531cc8e6830d90a430ad1a38dfa2c59180d06ca4b609e64cf1e78755a736cfc40c6af46cad7d0db2e0b62d9340c8d6993d34bd9264cb689b564b614a201cfd481d0553bb0dab3add6d384cc8eb27019ae5742056559ad7a0d1241ba6a78ded369530559274e6a3c59925d4f250689e53150e00b2ef4c826d202bf8ee9b4b9fae8c2b92d6b65920cd8628ff93ca6a63be5f2642cdf38b86f0fede097c5aa6474addd172f4ada9739465d8e952f6a3245a3bd029d290949965375329272598ed4f345c4b35b2798d94e8d6f9310ae4b34b56c3866e3 (by decide +kernel)) (s 85 (s 137 (k 6 8 14 0x1727583496c73656af8e559e5498ad86e77c64b2078aca6ca84c66f7199d8d4b3612acd9da55f0e4bf49ad6af2ace6a07f4e9eab55663166335ad7aac97fae76ae5c803b9b338678a5f65ca84a0e635b2dc926addf6a3289b56a94615490568969ee8bb33e1853549d290321ff2bfaa0f6a7594e942bb336ae1c8dfa661d290969d70e19b2c97a56e0535218fd26b7c7e90184d83d528c019adf1d13a9a0742296fb426c9029a932a92490ddc9dad50ad927e9f3a9669a276fb66763c1a2b9054b362663bc9655fa4abc777c9b0cba9ab5cd1766ec4a4f062b6dfe6b548d59e7b91cd9b853cc95f99b0146ad0819b0b3429b335268f8b (by decide +kernel)) (k 6 8 13 0x2160fdef435441f1cd946fe81abe3e2a7cab5ea443a102984d420f1f69a6c6536aba31cf87a351c291c0fd50bc762d6edc5ab1ca85e6484d66ff7c9b1dd998f3c1c64268572a65b6d53966dbe848e63cd9507c5d176b34f97c9b32592ed58f0a73cd525544cb2000f30136cb8a4c774f06a373d413506b42b4e98ee706a4c536ff51cd635ce60f1bed68bda608b33cc6b2aed429be6ebbcd6250f26bd6a3c4d69566dae4c79e0f8703 (by decide +kernel))) (s 89 (s 127 (k 6 8 15 0xd9e6eabbdec090fec36e5ec2cf3cf96e5ec0b6b9c0100cf564fd6c8fecd9b0166b9cbc7fe25e0e56b0b3d0d2ce5e41849feb5afca1b3de62cc4b8bb5a49826bd179be64cbcac56b0d532f29e65cbb9e07bcc36b9c3fe5dfc2096b9b1d130ce66bbe5c8e6662bccf576fd30f9704bcacb3a14fa53674b17c7792f29aa8fe9efaa7430de712a2699c1b4582a9a26e3e2d52a9cae4a480f8f06d5e2e32dfb44c7fb75cb3430c9939335b8e79ae75393b9eedb47bdb774704b7de0e0615a2abd5b29b3ccb33c9e647bf540d06b5f991efd5039e635d77606a7c799618962d849d3c5b94e86b674e0c82176eb9926098b037a4e7d5bae30c5167e39ad10c562fa1a423b8f382d0ea8336664cb2c1e806a3 (by decide +kernel)) (k 6 7 11 0x60d6c816998ccf70a5176ac288e3b1e65568986d8204cb7439dac7ad41e65c8c55474340f4370803a8ca468a9543552f52cb699763c1e658f33e1856819ca997458658969720359b97b5733a5ca3505f4a004b52f9243ab920dd86ebbde68d9e672b29bdc4a89996e3e2c1cc90a3d101a0d33679b7ccb565981b1689d1b325d5805ac6b (by decide +kernel))) (k 6 8 13 0x21a679499c29c6556cd649cce1cc9bd70d461b704edaae811b965b9c66cb9da1df5509a5fa3058f9497b5053458ca132b4be95abe4f1d486bab2cb375be329c2a665e0ec64960496acc6a747e5066cdd63b9df2992ed2d5ca63be5020c2e496d4b5c930478b941925af5adb6926a8b59ad33c9026cf87a3aad72b35b9d4f7219aae636aa27e91e60f29b24db8f7949836213cca0c2bea706eb0cd9bec3a72ad7d518f7325e8e6b071bc91f6c66ab878dd89b8d16f8b38741ad7a683506e747a5db6ade6c81ee479f0cc9acdd199867c721b35e37cc8a743b7d147ce990ec6bb4a24b9a2c064c5e5dbea8e69b4ebb2733c3327198665b60fd5e8c8b21a8e8b (by decide +kernel))))))) (s 107 (s 125 (k 6 8 12 0x6de3e297a9e17b0b1d66554b44853449333553fc0d68fa853e2f92c32bf875cae3cd17478331caa9f259946fc5b651b8d6cb6742e3cc1caa9fa311c215df690f02e60e15d14868b834581c5a4d2980d23e0f3ae63982062cf32407bb6516f8d09973878e15df6a171e60d868f9db28980a45aa7accb9caf9dd6c0d29a2ccd59aa41928ccce7982eb3e1bed0a35e836192d86e495231badf04019536d3eccf8654f46a3 (by decide +kernel)) (k 6 8 14 0x4ac2c2db36167558259f808f0603503aa9f462bd25a75f4ea391c1664c969a18f25bfde0b11f1eeba48e45bc1170874953851cb1c91cd88d24d98b32e156395183f31787029b28b785b55ef7e3cab02cac36a242884895676951da46b21a33348f02cab3ad1215d83ed53f87b7cc9176b432ad2b55a3fe5298e6495547c744976625a78e858d6036298b8b21a4d51438eebc3d29482de7c59578a6dd368ae8ee35aaaad0f0b01a4c7afeeab43e1816c9f3b12168cf23c5cd67def55acc3cf47f364c5f491a23d0b4265b7f2e5e4ab3694f0623818abaa17afff17c0af65e3df242865775bad66ebb1a650baad0cb6e0d4fddb80c78c5f5354fc1a6529f17c046e3 (by decide +kernel))) (s 103 (s 133 (k 6 8 12 0x24d13c06e1e634484f64c59576a57cf741a57c26df396a311a3789c5bbcd10a312266f5c3e491e47bbc524764f5ee58b314ddf790aecf6cb48f7212f869578529b9ea30e6298262353cf022ea6dd70a63cd78765956f9d39572cd931cb1256890b3ab4e6c7ee4d4ab0f34dbd5f0c47835550e7be42b4aed348f75dc9568569580d0a1525621cd665913c17c37cbe6b9a0d0397359be50f4ad153bd782d6be48520d2007d6f041491c89b244fc782c59dd7991aebc28e78a4268e429d97ba6a93a0a75577f869c11b25922cc4f75b1743 (by decide +kernel)) (s 131 (k 6 8 12 0x2aae50fba71931aa5ec753169ccf2c5ec7500d42ca998d4eed5fde555ba814b57167959abcd167d5f0f144f0afd90fd40d4c7d5d6d8263dd5e9abad675e2d97298dcac8753683d65eb5a8d5429d4cb4c7192a28c8b226b9cca8d89553699eccececb5af51ad74a754acb48b5190f6b14d0000ddfc97f8a1582ff75c80e870debbde92e25e8b71cf52b3e628ba70a54d57290fca52a1e432ce53169cec6966dfed4b4e8057636b98a1559be4e5eddd0b1e2e5bbf5753407c3b2cab (by decide +kernel)) (s 127 (k 6 8 12 0x1cdca4ac5b29ee2cf16c82b0a39fcaaa3783f353bc87fe86e37af22c4bc513f17163993059bed1af468ac150f26c8b2dcb04bbe6792c4faa0b22d46abbdecea7722ad0ef3d7e1e8439daf8c0ac9fb3ca1e0dc4abcf7ba740b33de46a3b2cab95c7af2cde749d7e2201b264f6588d42826bec62cd72b91676772709bce5155290e5472036ae182ce8775b24aae80c1fa099b9067a3ff86f4316e6a2ca1095f74a0a3b2d46bd623 (by decide +kernel)) (k 6 7 12 0x10a2a0ca043ca72e8bcb568303c3216bc590b7a0dea214701dd70b97e285e75a1e125b44b23a8db5c3df1693549170ac415b7b9597cb29ead8fbaa1ad379b647b6bf5948f96f3d5bd72cb5486e7754382d9333428e5b5e8d1d524055282b3ad9247eaf15732351a0ed572f543bac07235e6877dae2ecb92e7a9c481dbe09ab2ca04acc6d2a575ee7f73dab2e86b5913 (by decide +kernel))))) (s 119 (s 91 (s 133 (k 6 7 10 0x106d67d690690a3feb8769fbf4b19ba78cde1b6d00b5c278f0919b54d6b9e65cee7b999efc70ad3d1689d2d6596c3c5c5c9dd924dc5aa6834a60919a74637d25cc8b21e0d19ba5f0fac36a27ebc9da31c308fb31651f44f0153 (by decide +kernel)) (k 6 8 16 0x39215c66b57daa52e643fa25a025c9eadb986daa7d332c7151b6a7747e9aba8dace265b6eb6adfe9c39b4348b9b53730da422b918cd23fd22fab0a3eb36dcd099ed2cd16b9acdc2a9d1704860d17d68319a590383288dcdb6a065a5c69a43b22d968b7ae0cd2e79590c66b1feb5ac57f24445a357597303ca612adeb36969c03f061a911d2e24236de3c8fb355f880f22eb04da689fa9d087b5c5765c2db28275fadc9fa54d288a9e0901f8daf07d92c956c89d78f63cc8a80eafebe4f5ec2f34472e83c6eadc40a5d6daa1b1726cf38a7ab45ea167accb35ff36157e3bd5247a354aa98df61f0e8b95a272fc40e57b2d06d7a3 (by decide +kernel))) (k 6 8 14 0xc6e711225cff7a24bb80cc719e05dd886b756223d125b967ebb241bccdc986798351922f852df4b148ad6aff596487248e8ce59f0d169096e8ea987f4757f5b278acb7262cc105c6085304d96cb67a0d966e4c2b94ad167efe1a285cb3f5c0c331dd0b1e397390c565e287daf4b285a214d26f1792e46d94a68a37a9adcf1f517301d0cd5cb85f3b5cb8b1c6e8b3f8574598d7271dbbd961e896bd0bbaec66359367de6e95bd9f85d0d2145a1745a3cfcd96800633746e4d146f0c155aeef8ca8df3e80198e86b37170b41ba79045c8c301a283406e5e2be523d05ac66a0db1c652bd1857f9b2b0c745b3daab7b2c120331e0f6b (by decide +kernel))) (s 127 (s 97 (k 6 8 12 0xab852c0021ce0bd78026e35ea82b16590532e0bb19ad73ecf79b5993f57f5bcdba130078c109b88eb2c3af10835b9e018a4641684d5d8c59c2717db2cee82dc460a63c75bb11660b0583c59d8dc9e3d7e20384f5fe4c9baaf5f2dcf39986e2cf09b97099ee5df113b165996e5911c170355e6617155ca3782c06e0c6795cc16aa2cec74311a0f5eb362bb2f17ef2cb17b1e8f15f367f57e20be2f8ead665cf068b7c1b02e9d9ef46b71683701d5a2d06e0189d8d87396afd7cb05375de80659b1a67400d01a5cfaba1c1699553615156f172b45bd5c9d3df68d3919189e8e59fcda3b53ebccae6df0b3615340f15d978d2c56d7da5ca09d596589d8e46a3 (by decide +kernel)) (k 6 8 13 0x3a9a3ca98b785a51fa3ecf205ce7343ef82f948eb916ff5c30956e0965c8c46957902982f07534bbbd2d1022d03c8ea6c9e0983f182fd187daa944e4db83d18490cac9cacc59aa9247bc80197312c142b827eb13f92c5cd6e9727a9d96096205387eba2d068cd11638b2d4c79c1306c39da20d5882bb931643a27bc3d7a161582716278957cebae4c9c57b985ae455c2d620b7dc973b2cc6957f47d5a6589b374e5cd2ea6ade3c4159b61a8c0680deaccacf5ca3187501d6a464b7af1e6eaa75ca51933325bd5e8f0763 (by decide +kernel))) (k 6 8 12 0xb6f9df240ab85456c92dbe77dac007a5c8cf685f6798bcde5e9d640e5b7c6834b5182d9775a1a231661b4a8aba8c1f10db75a32ab3b2c113ad2152cab0add44294f74516057726e3e2ec743416610d548e33ba0090ae4013f59ed84a0d72076e7432ce9e07a2c46a93aacb5191341a0a85cabf8c97a8b25c6180fd22aadcc6a1c80354b9a9866a86617f16035af11c90bd2b65a14c3b2c15a26dd29192b572e2132a794f16b3f044a5d76cf67abbae35a0ddee6304826df597232278e573263bab9fce6415fe7f2a59104b8cdad1725a80794f15c61445d0d595ec63350995ed5c78c88b99392d92edcd180f4b31cac1340916db3d4f820480e2b19b63153d6bf4e5735b17e801e970cf32634f21e351ed783 (by decide +kernel))))))) (s 126 (s 84 (s 119 (k 6 8 13 0xf367aed02a3e9745972c41a2aed15aa302418d6834cfebe1245eca59b2e1e5747e36dba1950bd970b47e87533d0981683a4ed6f1cba0d96f94a32ca81ac07c4ca694d1a51d250f79b2f6ba4a1cf3658d32cedfca875184db3c3cfe21e193a135a02c89d0d069100b2fdc81e8c0cb4d626c351b5cd537ccac07d9b3a0d0195f8f4b24926ef0da0535b4d12f1a5a1351be38b47e9e20177dad1ea371e233469ed6375ced4628f955b854cd0a51d1e05a0d520409dac9375a8d51d96a5c65001e8b642d205191779b4943d0c699a910a459d29128f04b2eb9db801d1815dea973e84034ec765c3 (by decide +kernel)) (s 127 (k 6 7 14 0xeba10bc7f7a057925c397adadcc4649dee7350bc4f371aa28601192499c942e0605acdd0db6ce21cf83f9d4d7a39b236a6f95392e0f5b80ecbcf49e488fe7698ef870251658a54e0342eeb0db740b702965f4a3c526425cb02c89d6d1a29beddcbc5abff1958f566ca15d8d26ab7ea965812e550956ce24855fb15aadd084f01b8f5507521e2b50e593a9668d8b82a18d3 (by decide +kernel)) (s 131 (k 6 7 10 0x2b407fde69b3c001e85b65a92bfcc1307b3d160900a7b2b38263dac1d2e0359bedf6325ba796d6648e8b7590233daca74cac4ce91cfd6abb2c0bca62b77f64aac684a2d54becf204737fa6ca9656977ae691958ed22dc4775817e3 (by decide +kernel)) (k 6 8 15 0x79708350813e3d5121a68a5b60381a6a3e2e86c28569e848374f15b25c56b1311e53b1c254e44e462b4a8ef9650d5afa56395a1adcf41e4af3ce8f8b11cae66cea10bf143c67bc32bff8d8c5689e46ca95caf46717f942ce68831ba56391a274660bc4a1ebc5957e371c28ad6e614255022cee5fcfa3a2c15cbc2b735da37f55a3d0975fd72a0a870ce405322735de696abfaf1f9655a393ca7b94ee27cae8ba5cf7a1b65e7bf1719b239b05e57726acf72a4b4caec952aae97cfa5a8e86d9e7250325a296e649945cf1a5856093bcb8c483fb284552e68dcbf8e6b5556e847360bf8b5d0b8ba10304a1754e5fa7d9609a3f8bf4aadd304c139304b73a3e6b29bf565452354f2d56b56aa7f8d2e132c72d560489ae8644c0b (by decide +kernel))))) (s 96 (s 138 (k 6 6 10 0x97cf82cf478d01d3fce8503001753712858d26b040bcff434e1d25451e891a60a55d64ba781c09b5873 (by decide +kernel)) (s 57 (k 6 7 12 0x54c6a2b9756747c002f3237985625f07254a7ac591913252562e8b9acf682a1e05ca80ba03fc78395da19bb405a0d95718d3658480d2eeb84d83aaee2c5187354a87ca8f66bb617d9a8d50240385fae93750951cf36a6d969aacd4e544a34e8779800792545d765d24682365cbc38c505e2c7c3 (by decide +kernel)) (k 6 8 12 0x12a7b706e360605491302d52e76253ef34354e2695e80302c56a8c1f1e961ce16e9b2058d216169d1e825fa67b98c89cd6799be0e0a0582c244c14a691356625c2d8f1f0e549602a48981749c1b6466b16342543a53aa521322735c2b9fcf8bb9d2c0604d552c39b4d1a42e5f65a8d1a00e17eb51a345db65f474e720311a2c158f86ab2b7dbca0159f44c1facc96a00085c364032f55b3495813f56251f63e806970fd0d038a34d66bd222684ebb661b (by decide +kernel)))) (s 119 (k 6 7 10 0xd3466d8fd58f89ea87429615ed7894eee729a9c73a97439227d846faa81b9f0f12835070cd29683686798ee04e1e8c69b4dc4adf342b50743c66903ab8d4b1515a44f86a369b476204cf47e2a17227a5faa179af154b03e9df17d5b884e39a0e1a3e133f6bd188d0082443a069f0c0b (by decide +kernel)) (k 6 8 14 0xae790a7cdb6ac7e2e3a18d7b1e2e5c960fa1966cf25255af4a0bfaf722c04856a39201554bd2e2ff267c1ee4f29aa507d51e0633552a7f176ab7e920a18264644c0b19b016682479c005d275f219ee34471cecbca607ed60e938f1f6c558eeb3659ad3ddaaa245cc401f4362df2f9e2d6be34342d540f840f4602c1e4b2cf4603519c5b174582e9ff285b8d669f742a4d132d0211e53c1aa991e92315669708fe2c4ff492d2adbd208c78b2302c89cd75b4af15ae705e4e5655a160a54c59272b89c9395c4f0302e12a749b215b89e059137dbc9c3cacf6bf25c98c33266e549e4b908466f358fd1cd7892c8b7d1ff701f427718f74b9a07bba0b8acc4f5556e211b81689ac960f22011cba18ad3c817f4534733ccb2648c566dcd16b123347631a7c3 (by decide +kernel))))) (s 96 (s 138 (s 119 (s 101 (k 6 6 9 0x665f6c9e04c1275240325b3e9fe3062f07c6378edb8c3b6a9830018e52b7a2dfcad60c018161443 (by decide +kernel)) (k 6 8 14 0x1f4eb34a4853a3625514ac0b14ab2120279b25c4d37129a8e07aa05cd7864ae5a2d5a04dd39a6ccf772c0b4db3b54b04b2f0cd98ed31d8ef274a41c997eb6886e69b6a90b8948190c1354d443b2e5a97aa0dc0237fadb2e7b7725aae1ae68bb9771f8d474594d0ce0d01e13d55a44cf7019d689fac56b9c331dd1aa747f0d6bcb8c856241947cd6eb459d368bc4a77afdb8d468b668581585e1428eb72d16ad48de20499ea80f3cdc64a093a65dc59c3b18d3f52e0b0d69179daf348b7f3bd24bd9b55cc83928ff8d930cc5bbed23ef98110fcb4cb935317f18a65fec9164394f9c76c3392c064b4dbea4198004f9d368337da0392c551bb91b147f5b2c93ce61d3292cc6dad92016434aeeb (by decide +kernel))) (s 127 (k 6 8 14 0x4ac1c94f94582ca5b80385a3c2a170bd1e3cc0017696c89d59b655be1cc77951a0d02ec7e3d5016dd62eeffac1abc1abcc66c2199627640ed7d4c5e64c8f758ad86557c4eb2799ad211ce8f04e8877d22acc59b8c32492afccd775a650577db83ddf203653a58e8b51b0dc11dd74acc5b82a79ef45b8dab070f22ef35a8c3e491013c2dd62ddc6cccd6d1ec453cd0f096be54516e3cda378d2a7b5aac1dbee76bd1725c3a66c6511ab3b1c0fcb6cab7a399ef2673bc401331ae72574f9391c095b3569b18d357e58d3 (by decide +kernel)) (s 131 (k 6 7 11 0x41166e76574b13a3d6b4c829f7363500c868d971a66eb95003bafcf59bf4e99ae0ffded60e67cd7d416c5a8d3ae413686487e7813330085ea952885bafcfda1c8002db2d93147ed696e2c7e3 (by decide +kernel)) (s 107 (k 6 6 10 0x658bee8a894fb90252522426394ac09b8f152fc53ef493e51d2bf2b0c5c0f1496c6990cb3d0cfa98bccb91c6b51f972b2a6362e8b (by decide +kernel)) (s 115 (k 6 8 15 0x2162f6e0e61409c520fd2d4b58d7f4ed78942e0a0400cce1b90d86ea3bafd30a8702f2a622f5ac69da8116f649b752ec5957496bd45d7659ad91a0a8305b6d05b166346802504e6086f9312b2360846618ba4bed1190d49ba4167b90d09b26192b20d8c931b11d26188b5d569962191323922d89a9326291a3201ef1b67c21a8e8b71a0b7dc4a79ed02b52a549c8c1448f684d11895f3163289fe8b35c884d52a4c7f7c5a247f2daffcf7a2c56499395b92d23f162cd1160962b3c05e2c155b8b3bacc6d119fb5c333c9b7b5aa01bd01f1837c667634daccc48d3dabee7b68b3182a656fe24da22470ccd36319a6351b8e146f316009142bb7ec373161c64a0be7c5ba00c6b040b21c28df0c025da6334d8dd6cf775b42a980d6b25bae34c92ac0ac31703 (by decide +kernel)) (k 6 6 9 0x1899ef474c91c47c56116d1d0acf0d1d0f02e0669d28615759a0a8371b95a74f53f9ec719c5418a45bb9e5b4527c72d47e3857db5c23f31450d0b02e8b (by decide +kernel))))))) (s 119 (k 6 7 13 0x32f11131606d92e3653be549413c562ea9b64b895cefd53a33fcbe5d533fcbb0f4e925c822932b666790caed32e09e2a93027d952ebb6160f75fd60cc9716efb10352025c92826d1f880c4ae2b54c553b972f990ed698dd3c19c32b6ac0b64977e4cf731b9790da80be52e2335228e1604a476a8c8989603 (by decide +kernel)) (s 115 (s 84 (k 6 6 10 0xcb47c8e0ca3591fe8148ec58644b5f74766e572461b4628d4e0a72f119d319a19718330cc9d8e25c301b4de26232d1e34d9680df215aa78f29b0cc131b8d4b (by decide +kernel)) (s 133 (k 6 7 11 0xf99ee27987619dab70afa211baca1f0ed2028f23a9ca83280008c6b8588f367b9bc86c234ef8c4028ba008373225a237198c66acda023c1a25817095262a4a6d32d59bed65fa62b7d986d36b15af7068cf52e39aa446f1e0b25af4cb9be6aba9ecc8bc96f0f2b0163 (by decide +kernel)) (k 6 8 13 0x2ea48b98e8f51b23868fb1ea6eac264c6e354aa7e8359802b16794db067a8d2a8af87697a19f2419bbfe99ed8672b49227493ef75e578359aa91fdf1ea9fa651958ca6fd328c6a9fc9960a7de2f1230dc3371b33d591ca7430ee5715b4d12ed69f176b80074d339598d882b4ce245cd76b11c32781938bc86a3e4f26cb67dd963bb2bd0b99f76668f128f448999ecc41aa5a6856a94e6d344f2e6036592ed342b69a43d533e93d5c66b832e79929d2544bb502e5657a99976fb4e64b4c848b9b4da28e6a5a13 (by decide +kernel)))) (k 6 8 13 0x2ad1f2b2b4782e07f58a078585e2c2682b500e868303e8f25b83868e07cd40d0b8585e2d0f0a0343ff30b000b19b358131a70d1ff58a7dd46d1cfbc13956668a5f69aae99795a0e561519c2d002c480685f0cf6d9ff8390528425ae50b8f02a959ba17835481c29b691d02a40685d0c0fbc8971d0f51c284dcbfb305a5ccb65c3192df51e60c404a94bc98a1c1675824c9e9c960a5a00c897e6d2658c998cf9a13a5ec833e01352bb120a1a5735913 (by decide +kernel))))) (s 119 (k 6 8 14 0x317859d0fc0a9238106b84d9a654ac68123540799a804a21335e1ac364f9741060591369a3486a90942567d00e51bd5321d8141e876b6f9c52518db74745f650ba02276b47f650ba0227437a70902106ce8c87e0547f25b68128e5df799131adb6fd0f1d5a906eb3dc9bd5347091385b6cf7d1bad57d3e4ec0a07c351835c6da45fab39a55c06ad667e5a2635405017834717d993fe74604e92c7a3826801ed5b6d023a9a85605c735db836831c0b5009a4d0c2bd1a0f6b (by decide +kernel)) (s 115 (s 121 (k 6 6 10 0x17347acd4e3560d96c30d243184bf4e0d6a365ad78de49867b59266b35c14b6b8cf6b030c49f6b50d64b609e8679ac0b (by decide +kernel)) (s 101 (k 6 6 9 0x19596d62bb2c3264e3c005ea818959ea818a9204de0571cf1c0b35c6cce19d8f4aba38b1dde9b8c5539a8cb325dd68f53eab71a3799621c35ccb3552c94c56eb21069cfd53874dab (by decide +kernel)) (s 89 (k 6 7 12 0x330b6894bd58efebc0b9cf30ccabd73a196cacb3ce562fc3a1495972ae3cad99a25968ffcb8d4b44a7753e09a3068933d0b658a8ef25e53860f71a2ddc6856c3f54663916ff9b1b3cff2acc2b3a689f5e2d332474c276109329df805765fe58f65ec38dabc1bc704ebdc7c40d703 (by decide +kernel)) (k 6 8 17 0x494a1afce3118a7b0c0fb1aa79364a6a03d13e5f0e67ead189b54a1992c530c9397e0de28275c1b3332ec7b9e3ee78e0cd8f634cfd5acdb3cb26421c5699466e62b8ec38612f0ae6fb51955a64872a4b6f9b126bd1a8fd50adf0aa08e60fe6d98e479f660b40d58305acc1a857dd99b6d03a128f4623f532b398fced713c46b37daf63c66be1b2b159cc5960b35052329b0dcc69ec81646a31a663711e71c6b13b26128b6b954c4f86a3a3d13478802a1bed2544a8f46391bc4e8ccf205cd69953f7347f0e858e07eb6ff1aeca5c529a3192d53f058c94978878cc52c96c72690b258660f1023ed1cd936672588c66bad8f883fb0cd38591a36586535198cdd3c337a699602de1b88d46e3 (by decide +kernel))))) (k 6 8 15 0x6a6d78fb52e3ade2ed4b8e4e0b14a8f2981feb0bc485d8e930325b7fb1f674da857980e009a8f8f6556e9dc2fb382a8dc48c69b6d53fe80995c0fc4ed78385c1d46942e733982c522146f9c1e5702e567b9292cf32e6a48434f870b81f3a3878a57e042e92358073491be934382e06c5cd6a9fced6837a90f79b05fb285e0d472b44b6992b413ff2291e6a91a86353c1ea70e5912e866b42b52c0b4dac951d9521918f06e9826a549f7626a6bb5993dc4f624a75b05e26f06b9354b12541171e981735913 (by decide +kernel))))))))))) (s 63 (s 153 (s 114 (s 101 (s 131 (s 137 (k 6 7 11 0x6beb39f2c4b040fa055d0d6659fc5b832781609920b7e2fcf05a0286cd34bec6c335f6797a5152f81c100a198d948301f67f552cfb31cbd9deb9a1adc20b731bc598dc2e05aa80fccd3b1b0e86c1785cb370195623 (by decide +kernel)) (k 6 8 14 0x75b3d10819a6dd4e3368297a99664bc7fa9b2583cc470319acdce6d531ee44c66a138f5388f180de3c068f353b2d5a15759f4ad34bec6034788430c59d6daccb6d92dce63dd39e811fe416cb951290bc965465e2275a71f0aa7d05a2ae892e2301aaa77a3d2ad311636af29f29cda209ed563a4956aa1b5998f7559667739ba36ae2cd247b01dd6311b16cb59b383c39ac4a1b632a76a6782913056a4da5d84e65e5305b279d02da23ab020a8cb6a52f8b0c996327d0d7ca972c32f8b05ce0f335b6b2dda6887a665d8d99ae654cfa391382d6b95f382b10e69b7103ce060a6c1ef0a9dd16b318723f2e334799e5456c7e15e5b0e140698c8ba5b4799cab256cb0ca847c58ed6bc554ed7b13360a8ac91ab3180f4b (by decide +kernel))) (s 119 (k 6 8 13 0xa363355fcf33e89e9e378a6c0ad99a6c0a6030489ae40f9dc0b91bcdecf44db69d0500f4781b9619ceeb7d1033844ad182079de45e327e3a5d16cb493ae339dd2bb1cadd3e16ae55397534e8b9ad4a6a92ceeb78172b40e94dcd95af92d1f96c3ac80d0cab5e3e78cf963b60667e97099e3b5040a4a56c36ccb1cb3ad46c1c0020c03d6b19b9dd6b472585629a0073cb90539481cc856ef0a7448ce8e4bc5ddbe5d12e68983e5e02982da2d1e9663 (by decide +kernel)) (s 115 (k 6 8 15 0xa37d37b499f1eb5daa72399c3a956ae54cb7be0bd482ef76220ef6937b3c0d0d6b064fca7ca64753bd89b164b45edf6a6698227606029e96799ae60168e44e7335c4e9ccd6cf172df066cb9e6cf734d8615c0db6adec5c2836ba8816e616bce7194ef1c84e7313a8ccad00d2db83ce57a8dc0a2136513b2b562dd968bfd05036e3ecc6830563e76c275d8767aac2b4745a8d321e5edd145b6de271f95d46f1e091e660a9c56cb72bdd665818d2c06cb429ebcb04fba5108061aa82406635ae47396516e6adcb0f5a731382ddc86d281db98b345b61eb12c1d2064b35a0b78f1164c977bdcd5b80561ebe563c001fab68a49f586746b96e62cd876b6b2492f15732319a090e91a33064e14c193b73d2cc6e3 (by decide +kernel)) (k 6 8 13 0x136e109eef05b5ff5c89046a37084f3cc59b2daff857595a5182d107913cf37c856a38b7cbe5eb71cb73b853ad27cac5caa0498022f57558b9c8930023ce75939a74c59e589a6d4ee27c3dc6cb842742c9538d7adf94ba7201f285709ad52d6a3a1d0d06eb550062874b6739dd73bc727b3afdd2d22d469d1a80300a56770ae4ba18172355728b941b2dde816ba198d13c98016b8bc551af7d1712c16a1ce95596bd62585723b19aae5eba3ade079a5efa3b73eb39e2c8d4644cd58f4b44627d0adb2d9aacafa009ca2045415595fc5c35795f23074ff5724a4af81be68722abd1a8e8b (by decide +kernel))))) (s 125 (s 91 (k 6 8 14 0x16fd318725e8b31a05a6ceab2649d06b46b84a1c79a05998d0ae69d1e73fcc664377d19cd73836b36075cb13eae1d93f2cd3a3aac659d4d570831af6e6d9064ab110614d17720cd06cdeaf4735a26c513751ef39e1f17e6739dc79ea746359adca6a56a4be53e98b3320ed21fb5f556384d91efde424835e2cc8988cd26360fd443c9a54c1965683c41c345b8012182d79b0c3648614ed6d568c1c2955a3f2f161da78076deed10a18c76c0d498e18b39ac8bfc81d6b294a34836be52b40380d06653aacab (by decide +kernel)) (k 6 8 15 0x21a2e8b5ce8249cad46113c089ce0d7ab25b4dd4e0d499a499aaacf56898d6ad5497a98bfab8bc1a5a2c2f9c48725cce123998d00493269cc79fa6af217c44901e7a3e1bc341b93731b54f8beb718532a0da4dc368f7eac19670ec385a473bc28e5cd7aa49f5e2c2b72a5a1442a263add296a8353c36e7701e51c9b2689e91bcebb2406c94ac29f97ea578e4868853e2f528b4b9e8b6f9b5998005c9c642fce716097ae090a78c1203ca153c1b0c96a5ea786d7265475a5a43b0afe5b2ade85f86f96d7d24186d7186dce7c5d0df234e9ee5d39e36ce2f20add739b2e7096eb7d2d1953c188c1691c40b70a65e242ee4d100cab5f968d500d6ac687685e23b57bd878322763 (by decide +kernel))) (s 121 (s 95 (s 77 (k 6 7 9 0x678e49481e46ad61cc1d2464b9c65141a570adf9482e86b91222d40f7cf30bfa6b5e2405a17901ddc307a2dee734e87c9f6e3b9e82f456b8efdea8989723ac9acf3a1af7a8da19a99edce0b85b923b50a7d50d823a78a276921b566ac27ba6dae11e58b4c49bf3 (by decide +kernel)) (k 6 8 15 0x22075a484438036dbc111c8bc1e0d4e16406a00ae3519f2643619659690c9259b26590ad96d970a21b0f49bd60344f23d5e795bca82360f2a48c76bd60b6325ddeb7e665f244fcbe26ddec467f56cb75e7aabdff47e64364a8c8b326790a44d61a2fdc4f4e7746b1353bb560c9d3b90c2b34ad6512fe5aab94d5506b49dc482356985ed5d0dba12c163f9e240b5682564eea9749ec4a8c89354ad30ac86f5aafa487e48ad712e4e8c704803449ab05ab46155e0ca9d13b56bd72030686c16aab5d0ef6a2678b3e2c36b2ade24d46936a3917d326b3ec5b56fcd9476c119eb5e518b0623 (by decide +kernel))) (s 91 (k 6 7 13 0x31673e58ed61a27aaf6b04a2260bafdae6e97203a1a25389797116afc867649ca2d5d01238df4339c24070cd2d417bd26492a689f27bd1f089dfd5e0cc9ee7140b0707578ed4eef7e0a9ac403c297c12174321c0c8b3498d7e11f4331a8d525f04fcc4b073bbaf0e96f821d2df0471ac76896f5c669680cd2278f3474b9970af0623 (by decide +kernel)) (k 6 8 13 0x929c2a6708f07a272e1c8f07cb7bd874b4381b7aae99debf74b48b0ca9705a036082f44069585335556afaba1b96ab696fdee5c2512359815cbdef25fb94ed7bd8bd98975fb54aad1bc489bc0d9309a22abf312deb44b307825a7d7a91273341689557335ab01b97432c8b2720796d0e79ce56b9e1dcc3f331be945a030e6d91ac18398e87e901939169774aec504fccf27972cf2f5f0c4b22d92f796d13c696b9da545cbd603f2eeb5cd1f1506c7aa5734382f145b89efcd46a8d823704b26eab6f86f550045d0d566bbd6cb429f934e2c1f9623 (by decide +kernel)))) (s 85 (s 115 (s 137 (k 6 8 13 0x29361ef5cd5783e38fcd964f35ba381b31666396e2bf08bb0893592d126cc59929b0968531fdf735cc1f2a0752f121f525c4d07eb1fc14e79c4d311348f16090aed113c7f29749ea04c9f59b344987d9b857fa02212593344b370aff36cb61b4d81b71f62cc1682d26ea59a4268aecd9aa49ba9029bf38486d66694d1ea6c25a2c0a60331a3fa2685362ecf7c59a79bf9fe8d295f79aa932b354eed5a249d4df1b3305ad4fdcc297e92cdf469b7d89286f5108e64b42ba934725c242be9290d9e0d96a5e6a893cf178199a9399aa5d296833b40ae59b12e94d72f6aeaac7f934857349d7a5f4c3357c64cbbacc9d13 (by decide +kernel)) (k 6 7 10 0x19fc9304f49a27c5614f15ea55af26705ce40f881c36c57558d6b360baa8d133bde8b269435cc1ef5f0cf3d43f912a39daa04b2c8205e772cf0c6b54a2541160e77e035d0d529df8133e5d2ca0f7449d6905609eaf0703 (by decide +kernel))) (k 6 8 13 0xdb596aada6df17f883bc8d10c29b17aa6539fe799ca20d403a5a64d54382d546f0df9dcc3a6b04d5a8d93fdc02e687590a3162cbae26c4d0198d55ee7b7a265916fadd8a0899d0dc679e3f394b4d2a364b9774e17e9f88711a2dd470e26b164ccf30437e773cbf350f59e557098bab006b041b48f62d0ba19e738798226f4371a879b1af3a166e38182d1ee03a9540673a1a6a3de16f57c3149512d8223f5984c36a17cbd5b17032db0584696678cf305f5b6513e12b89ac5b2d33d173354dab82e86b9b2c979ad6be0b4648d7d83aead66037cd5f5d9b28b5db4e64b656abd1a2a2c9320d5a5371e0c0b (by decide +kernel))) (s 89 (k 6 8 14 0x9db038f70d9eac46e82e486a966691ef0a167913dc624e170f113d19715121582a1d13c572c0709a25aa5f8fda2e97b974771f4d1bc46fb7afce5e779da97f2a573029afa2f05d0e12034b8344aad46f5cafa72897d0ca80ae40f47e1d2d1dc60b42f11ba4556be87c3ecc151dc744debc1b2a268bd578705badf39eacd70a9cb8ce75fb44f26483773dc5b8ef55b9e46bce66a40f3242065f2485578350458e5083906619719cd39baa03d665cd28eb4b2e24b0449c3579042d2bd542c282e870302c738473f9448f5d6db381fa5f0689323de0b74bd2528243260ca9b8c129c0bcefe5afd8e52839c3a1322d33979d54dd3c1036a841c2e161973f578d2ba1c0e6b (by decide +kernel)) (s 97 (s 115 (k 6 8 12 0x1921293609fc754c8018534ce325aa78f2de09aa53235c16658a558ca4c12c36c5f04006b1551aac919e2b341fc2785389b178642b80c6b5064deb1fec4d71238b5183453c5a832654ee7af52785f1993c2f09bc7b2b28924b0adc764ec19332422f99bd5cdbf0f669375eff6e9cc060993bf012e365b05d2828208bb70cd3b9bd70dab21bc721ac51504ed6f05a92d12f7c1665896435efe3e2f7c8df819aac551be6d7d3f0d6a728c8df90599635d13 (by decide +kernel)) (s 127 (k 6 8 13 0x54a26c6222c72c789f43b944c522c720773c8972943e86a971c0c3244c76489316f5e65ce8a17134e86cc2799b4b5e85916e5c4d1536627c2e1ec8956f77a26aa4c0db040e6e216f8c5fa9c50e062b0427a87af06b9fa8b267c16e5fd6798591c2e1ec89521df73d4854381ae44fa26caaa25a87ad9347467d10a23972cc94944b85c3d9152ad24f041413e82a971af13fb9d13e4c109e2951bd78b54e592fce78c31cfd4b056b5e45973c428d4b99672314b5f05b9603 (by decide +kernel)) (k 6 8 13 0x424483ff73e26d7e89a797eef591635a4d064ba86ba1a65eac16d127026b84db1f9622689789a45d089b60c9bd6e3717f3ddfbd095a3fba6ab395b2b55982d7ae7bbf322fa6fabd7377e6795676372c168e44bbf3ee5af44fd26b9b18e6562ba1d139db2c89a24c16d17f676bd1ff82d3271645d82a64b625687a89fa5e849fb9d13649908fa0f5c4d4ae15c4bd2d7e4852c69cb15ed89ee1b4c9c5cad132a603c4c8284afc12fa70c817791212e14cc6897d74b2c0dba7faf0f7a4d16a4429a2d7a1f1348e14e94849624e12e343f7172465a25de16dad4a2b372d19a61a97c960c43591779ee06d92ea1ff86d31cf304999e58b86d01f50d6854381873 (by decide +kernel)))) (k 6 6 9 0x7ada95375a23f3950da6bd403fae181733589e7857cce1c7247a17f29ad470955966ab2dfe9abebe6683ec2391661d1a23a5614d10ae978e7a6ab31a239d735b9703 (by decide +kernel)))))))) (s 96 (s 121 (s 120 (k 6 8 15 0xbdac731e7ede6a0376fa11465c2a5313b18ed13bad42dac4b5c81f6a6325a84c3f9e2305488685e21e9d8e5429472aa07689f682b12d6b1c809389c17bc8fc10d163346809166302c868b04e035021e45a8e190a04b052bad055f8a7f800bb569b73ecad10bced919534cad38f45afcdd689437516f23a241d8c866350f2733810cd19b136462351f0d76aa5320278178948f36bd50fd60eb46eefcec63350e840aa18b9cc0b72c523b76b44b968a1efdc1f2c4bbaf93146465f32c4b16b4c625135684322c96a1740b401a4319aa3470863f54bc66ad0876361a65fbc84ca8f72ca64cc6336290f6356991d8634cd42f600454a9e755cf154f621b30cbd31542625f98a50f5a64372e6b (by decide +kernel)) (s 126 (k 6 7 13 0xa5734581e291a1a73b877dae669aaaa773ac69ee708aa64c8b9acc78bb7aed4bd54ce7c3ae6b14816e58a73b81c192e94880ed5dd68911aad89a089e469df39f5c4d23e6bda12e73746b37c8d27cb3789353a18a45ce6408c173bd16a3f5127210eae4ea85d4f4ac48c6c9cf2d5dc8fcc471951a735540cacb958716bcce54d60ac5b5763 (by decide +kernel)) (k 6 8 16 0x9b43bd2de2a5a0322c86cd60daf97b58cdcee6a779926b1a6bb69714cf4ae6f9ce0f96964b6a4aa2c06a1e008b02f94079fb5b0ca6a285c001e4580d43f68690d773e4d695b97eae400868500cafcaeb359bf6926f1f7792ed7e58976a27a15de3407f39cdac94c89df3945fe707f34bbe8986c929cc4bf2c46493265e95e44350802775a116034c7377a5174b68f09b478b324993221da2588d46ca2396b9c1f8a2006ab3b6860c1da619abb525732de2d0388e26832844d4eed42341aab1e80cb89a27d01a2d321ee6f30936d68431da87621db65ca8874e65c32de984d0cd5ca00c32cf45a62ad12b01ad58ed23cd58665e2c52d1498a0311e56a97e76469daf1fe58283f08f1353b98611f25fb8977db2491c48a9a9763 (by decide +kernel)))) (s 125 (s 91 (k 6 8 15 0x2b9ca5a273155c9529a9fca8325214a5deab01f961350e859298d11910d3ebc55a2939eab4b0b05abd06772523c8e9b4420aafd48f23ee48aab2edba91493f2ed683100131324d92208886859a913a91353ccb091c971490ed265ac30ed6a6091af23aad12bb6ab2e7e314c97048d3faf4789b7ccc9febca2e3134fd5e3f3899a248c87b624e231c91643127b902e0cdca0c4b92faad57ef4f29cda04c499164a6cace8fa634e6b (by decide +kernel)) (s 107 (k 6 6 11 0x5a6355b2c7f91331db8322e668d108b45dab5e258be1069a3c25da79c6e4ce32c5c79833182d23e3eb9c418974aec6c325022225d10e60592e9d8b8f387ca9434dcb (by decide +kernel)) (s 95 (k 6 7 11 0x2f8d025da0b447c5bac2231673ce3227d53a7540aacf56f385d27544b88d6be2f1e6e1cdc9828782b973aeeba590f1e0e5309d7126a4093af15c5e363a32354b12e2ae4f188f39c2cb4e9b1f4b487e432cebd2ab13d2d239668ad5ce556c306af639a62a968f106235afcb (by decide +kernel)) (s 103 (k 6 8 14 0x1729df13af2555f5c169176b7cf3523a16343ce16891266a4743c69a7b0d90ecd25dbc26dabd0b91a34d1224cb36bb4d458e5e801f150685eac77bda84d1c2d5f96b588c14477d23234218cc76e9e49d389086458ed4523f069ccc7a900e266b86ac686368e87848685c29ddc797aba0069fe70ca1785eaf9f3903ea44e649ce1c352a868342d6b2dba4c5295af87e772753df862de820c49b0c67a67c3c484be7d4873e6747459a05e1a4593c8872839e708d2ade2d6bd5a1e713e178a871262cdcb (by decide +kernel)) (k 6 8 12 0x2e2277270817126849bc59ccc74b7cfb5b2dcee8b544467dac39b6d414b58e4ce13af08330c80d8e0e9e63dadd7d7488b251a124c9a6492634181b4e7e971c4a7a08e7aaa78040d5b2a1f580f29910418f3026731198dce31f55b6e4ee1d130588ea498e636b2da5b64647154da42f9aaa971e6c5b250835d101ad608debb76baaebb679e7364ded9ef5401c385e8f143cf87c37968d39eee311e8fcb (by decide +kernel)))))) (s 109 (s 115 (s 132 (k 6 7 12 0x62fc26265048c6f23b51a52f63ed6b94a64ab01aac876349a43613e4560b569523a58be9538d5a538d4699b3bf7c7131cf1aa639ed32d070a9dccbc572359b5469ca32f209915b8c4623486e31390384996730ee0a5729a95cbb6cb40ff5e52ad2cd340b51d199332dc7cb55cbbe0e56936e3e0782faf130465ee481d1a72b21a65a0e4663 (by decide +kernel)) (k 6 8 12 0x4590f78264ec741b6df3b9e418c1939aa1f86c1731f8e7699e0b996e7026ca879389dd4550e6598f860f83e49d9445d3f349bc5cf86b78bdf14b6da0a409980dc74b6ba7a4d93a1321b248ec4be1ed1acadab5ce91962364e6341c5769d3d00d43ca59f3a31dc79cb1eaa8f86870c703b5daba6bd920764c56637d26586bbac86996a65a6ce0665c6a3840bc511ea993f514fccd314caeb679ede4981371fe469c70c468a658847e064e4fb58932e470e7890532217cf1247166e355a8c56eac4f124db329acc7a3 (by decide +kernel))) (s 119 (k 6 6 11 0xb947686b35e59bc676e5ced31a6a43ddbecd96cf7e38b765a2dd2b39f28b74a9ac676d4f57574fa78b38ce3037017d9ec16e14d7a4cc7d9d107c265caabd6b462b4db57c539763 (by decide +kernel)) (k 6 8 13 0x154eeab7405bc5e28705b15c8c47791007bc89f0ff1d2d1381302e96e8dca9d0e0348ea775727c5ce739893b1dcf4b6cd2458d17c9975ff0260c12f35b25c80bde44981fab71b5547c7c225c2fc6fb792d41393a625d879cec73503a489ec587dd2b4f0f45a074cb9f67c2fc66a57be511662771de5ef02f95cf4a32e573cc81d3cd9a53d6eb793616d32cb3715a641d2c1718a91da812c716197aa95a0ce9d8e964ea7d4d23e9e2b25b979b0cf64d9d8ee4435a7d9a56bd874a95e17358937e669cbe944e948303d6d13e16cb27d3eac8d3ff73ac09e2dde0937bd0246aeba4f2cd6e5c39537dcfd972a6fd265594d7a29a5375ba57b371e8d25ad4419588d4065fd48cc7093773caa0ba4d8add2f5e2728c38f1c1a838242fdca86b849918e4623127c3 (by decide +kernel)))) (s 101 (s 119 (k 6 7 10 0x276c67cf8cd081a738c916378a40f9dc0fb504fbf8a1c0dcb25b9cd38674f0312e19c24277993c0775a8d02e25d2af38b072a69609d265633a50609285d6032db9c0c9f16fc67e5b65098a03b5a25dcb05ad4c591663 (by decide +kernel)) (k 6 8 13 0xa5b42f6b37e543c203d2e73343139319cd8b7554a776115c2cc9cc931cc00f4b9196744872c316e194a63b14101b1bd62ae9c49f3c78cc46f811a03d2d88c6e3a5a0811999e4cac3dfcb242cd86696231d2d8291928e598830bea8160f0561a2d31b1703d1e6d053cb0e69a6d3e0813cd324c316ee3c4c14d79188d2ae1567f350be86aa0400cc71e24048cc6b5f96e90446b8dd30462d55a98fd1a6d33e4894f9b375afcbfce73f2038219e4999060875d876b8482e0046c86e1d331e966a20d4433303dd732234ab183a7e4d94b8d99824467331e8cd227b00a95556a20069663c2fc783 (by decide +kernel))) (s 97 (s 115 (k 6 8 13 0x31a3798d9a096397ad08e966f1792d13c140f127ac06fcd14b88bc4c328da99604e09d298d61defd1803444a132d8b71a6d93c3b85ea3f23ff5025c295325a1df7265b93a65183274b4873f6659d30d0465b12f66b171ae89820413c9bb268609371ae198d1a9198d59afcdc623a592d516e1c21c5e8c81bea989b3488b98969b598e7fae9b44f201cccb326b588da134535f990da20732db449da278d2654664cc6b2769b245b99311c8d66c2deec1486deec598644839b8c15584367990d25b0425d131c92dbe605f53158640635832751bd7a3 (by decide +kernel)) (s 119 (k 6 8 13 0x7af033a299d28c93e7a364bf7c3c97ce434ce34b580f2b74997338902434c7958644b09da9832ee992c26d9cac6774a47163290c23176b847a63e8bdcefd9b2d0c8df44c32e5d0d13a47c33ba4c84bb55bdebc97a4c4990d31a898001ab99333ca5f801cbd2dd3a77eec981b646f01c968b4fb831abad71c570f626aefce669920719066371b338ac96235abbd60312febc5944690c0bb8c724773df9f654f6247468b3381a3001be9f0bf2cc5ac279a340cc1a3503e2d19f3e4a9684ef2fdfd41827c0feb21a4ce244cb271484bc1a599bba1397c925f89e0b4974963580c8b (by decide +kernel)) (k 6 7 11 0x39691ee4d425c40a58f238df4343e9672434a98939af54945be17a1e13a56f42c55eb40643395887a5a42c075348699c19c7166f1ee0970b62feb0ce9e269add1b0cf8534498b74b14138b4cc114f0182b9031d225bf7759cd9763e5683822170a314944299731e3049e4d6e3127c3 (by decide +kernel)))) (s 89 (k 6 5 9 0xe51271c567981412b01fc55c97819352d09c68b4ef5aa551cab1703 (by decide +kernel)) (s 133 (k 6 8 13 0x44d2da5ba5f4e9691763b5e04cc5259f0ce9e59f01a2599bd75dd957e7678c12c718f59aa59d166dc6391bf01e50673e9633ce71eba5acdc8e3962c8b25ceee3d192a873aa48a7ba8046ba1aa6c3f05334c5263266b5d4d4639ad4e70824e96ce34891603f3d9476e01a92d958b9505af7fd06b2182b7b176d219168581649249174a87f1c6bb5b35cc11e34a33cc215ce5c69940f59cd950f23ea96bd5139a9d471b9c972155a3b1929e6c735b0e76f9c322912ef7e7395a2e21e80b46886fcd0f0494499ad8626e68dfbca804aa187302ed7808dc225761142cd5d2412fd18739adcb (by decide +kernel)) (k 6 8 17 0x10bcb1c922b35ce979328d88c924566bc273630489609920b33a66b4ef8e4960931acd8a05881f18fb35a04c59826133d8f16767b658a928e3f3074b8e0d8deb65a44632cd82c715c9951f10b749b85fe2251f99891ba64ad6a73624536f0adc9261c935cc80cb1d299990cf202729de386009df3fca67e992db0f5b8d31e73d1b289f619be271274e3b90d8ad26f1497894cc9333d1d8b34c92d8e6fce520008cb05e249ba533331ad64ba7c50b874e2dd0b8679aa9202042cd867c064800c08ccd66bf7b4c7073258b330b5f9605e28a9217f50191f3b6c61cdcb (by decide +kernel))))))))) (s 120 (s 78 (s 97 (s 115 (k 6 6 12 0xc408195bc46c5013479cf193e113ccbf10f311bc6988827c3c7192df99e60b90d114482e05e52a4e2d1c97b4e3848e0411ab5913 (by decide +kernel)) (s 121 (k 6 5 7 0x17922b5a1f0c5fa7e60347b9779ad53f5f8f6cad1773e3d6e97e763 (by decide +kernel)) (s 127 (k 6 7 14 0xd68d69d00d759a1de80f3cc931c6a7aed0eef4092638f0b09b73f71aae4f39c5c3c43cbcb8e46b26bf634e09ae54fc20eef43dc698f1619fc8d34704f323dd4f29af9caf4b0bb4cdfa354cd413719737ca1dc424cd5287711cf154e920e18e38c4617ab04c1415c9ca44097c5b16bb4798470bb439a97adc61629d38777267266e9c4bc5c7c59f3 (by decide +kernel)) (k 6 8 14 0xa93e45ea780d13f0bfcbf3d626950971ad89ad5859b069b0d26ae569e304cf7bdbfcca8fc32c4404cb9cd6e3a5bc7ba580dfab69c2c3fe791ac4b7e67b566a042f0b170d0d4b02e06c9929543e1719ace25cf1a68d878e1e7cf3982732c5a1d123cbb8a548f981371e27b205feb4496e92249ad5f49e8da262972c68eaea4cec785bf315a734b9b014b568b566973d5b0d1c62f136a8cf4989709d125c0f1c3f136e7dd6be6b1cf979b3d9cd01530b4cd57d8b7e73b4321fb71d67589a9332c21a289f375faf26e8c96d66064718b3678c9703e2e56570f727410f195dbc40c66413479cf1c3c2974ab37272ae40ae54ebd0e07b5873 (by decide +kernel))))) (s 89 (k 6 7 11 0x1244fe36a153cd2f5dc690d0b45a3941d1cb6a521d0f72745b2d7218f06942f0605b675646d91202319ce96afa5a9454c2d3224a5bf31a68a911f5423529068792a102d5e630b75d20843c51882634f868a041cf0d13a5d8ef370e6371fad7ef5afda4cb6d7fcb6bae1651b0638e17af954b85e8d1fcf5f294b7e634e6b (by decide +kernel)) (s 101 (s 115 (k 6 7 12 0x5a4b687342425ed22ec02b15adb7405715a1c55d69576da74d0f03c1a5cac7706eb359ba0e69a20f293e3977a4a6ab167e48c311accf06c5c2641265ac2881475dac962a35e4b490ebb648199d3152ec2a9dc69f0d8391303333e62b9c2a5a64988d03e8955ced4e7694e1102b9676b2788d967d93e6234199248905cef3e2533340f4d6b458cd1375b1c378b318315139ad93d866346e3 (by decide +kernel)) (k 6 8 12 0x8b44e45f163e7794e774cd520e2dc74b58ff9cee2386422dd0a5c3e39605745aa5cf1cdf79ae15a1c56d05ac89d8e5538179e4533cc2b8b148831bb48843d79cce69cdf659ed36cb101d34aa1d2d41850ad3a5b416b2260ac58ab5e2e9fcfa5f296dd3f9f4b0ae8b02f1c54b8b8c833c54f63d2d1a721a6ea85c1345ceda5b4186b5817191ae5d81347e3372c4669a9165ac0b61856193e18d06cb46fc54ef64619831ae99650dcbb4e9f674e3a58615c0c39ba74f0ef07cccb07bb12a5c679955ac95c60cc97181961dacb76dacc8ad6b2571b1716a59ad30e759af56b697a61d8ff305ff39dc28e988d7198f4bf1ba59b92c1335acdd6b22783 (by decide +kernel))) (s 109 (k 6 8 16 0x225a6c9c4b75bc713e39358913f499676f9e4a239c4ff2d84ed13d2ba546f2c54f1c38e009e1769103b7cb91fb6e332ba24ed3a625a165344a4e44ceb1dbf5dc09e62103d8fc71da67739b3827a5da8773572c7688d172441344dc689ce3911312cf996d04c26ab5af9cd66b1fa1c7aa6de09da50e8a1d6b8569ca4ebb1f794abcf9048e9a0e0685f24f969f45b9cdfbadf4b48eb794d2db9cf4745dabad1edcce703b4c8468b923a63bb739a1da5c46694e352e1874e1cdd73bc0ef309abdc8eba567334a932d3a66c62f32c26b7e66be73e1a668d9b8f0b15a8745aa941ad385b8fcfd5686a5441c116b22763 (by decide +kernel)) (k 6 8 13 0x1a6894327f1f94811372da6a3ea75ea70b3287e2f4b8cad27380f992428eb226c31c9f704d16034f844dcb02e26853d10f2ce85f6a858731ccb09214a5927cb61c1fd42f29a05e650f2cf1491ab5c6e3475d8d1a21a97ca940dd4ffce9e43c78361d17696caa45837ac854fa7e443d1b37c6719a5fa34c6c0ec696d726dca2c86c345af4e6ec315ef01b6b50734c6691e4615bf1cb22763edaa7f1e8b8374e1e411d5327cda2c7e68345d54b5ac89d2d3ce0ece89850fb3c2ccd50f850f166e4ce6a1e5b6c783a2c0b9559a0decec7f0c1cac0023a5d6c12c6b5e708992a3081b1d2a4466842f12a5c26e562cece882353255af0613689cad06208409a924b71f9623 (by decide +kernel)))))) (s 90 (s 132 (k 6 8 12 0x890253d26c4ac0d86e4534ab95a8c4cc90b330fc0239fcf119a5680076b3713f2b59af47cc76c4dabdcfb1de66b1dac0c74baa5ce96a1e467c12d4b29b01d3b94194dc506fce465b529890e891d16a96dab4aacc4241409d5239cd38d4634e14e9c7bd4204750aec7e4280ba2c16d52b03e064b6af61c7a9f83b4b9e7dc680589a5a830659b65001072959f3c543a5016c3bc8640f0009890241b0c2b0e66b529d69d712e3b9adb512e59ba62b5488c4da83300c392cd4098eeaeb62b8182412c391a0fcbdacd5fb89fb57b5f8345182926d8eb669ed6cb42af825f966a34729ae1583ad13de9924f980d3e5177201b69ba221d8d92c046ad1cb806390dd46ba5653488c605913 (by decide +kernel)) (s 159 (k 6 8 14 0x2520ae5d4fc3ed70ea90ee0ec753e46f15e42bdac39be4441d12a7d1605eade68b9ae722725b079087dafcb55bc2550ee355b2ae7566e4c66cf066e1e0592d4167bcd9ec39c80ac550ee79cd174bc727cf8625aa78f6bb7c0e4797ab55df2e4e14b9526ec7a11c616fcef263544b0254b93f3c3e6b6cb2db38871a8c698ac10ab2d2ce04a217862b6def967c502d41edb1e5a0d13391e8b9735913 (by decide +kernel)) (k 6 8 13 0xb79b38732489fcb83c2c90e6bfe598332356627f3e69c7eb679af49aa9ea10605d164924ab18e04141cdc6e94a60e818be1af40471f97b58cdb572a4c77755679ce07f912c4f96e36da0dd8f8244d96e039a29ab4d0b353e09e87e38cdcef2a24e48381de6f303e0fcd4ba49a89e879c8104f71f0f540a6b3ca0aa1e7815627813f3c2c5455c7136421c2b19b35a8c69aa67307c02a0384956c9320a990ed54f09b5e2df96302064ef5897be4057e5a0c544f89a87a8c0b872aa91a6e535913 (by decide +kernel)))) (s 132 (k 6 8 16 0x42a8da21ed539edf2baf4727a8d51278333a70953aed2aeeb2b7caa5eb2fbad0fe5b3dd8e75f4fc15345fcbbbe4b0ced708d762fabe7eac81a795a8e923482f497ac8980f73e5c26976da6b17ca8263b76fc0d3438a4c0173c5a54490e6a374fe5c972cc76e1d46d565a0cd2a1db75a0d0b51a5b45b8d3cac644d26d2a1e470015c635f11541f978a016844e1345a8c87aaa5d52fc9382b8c6be33545a8ce6eacd655eacde536831f87758cd538a86739f961953d5e6307b5a8d2a19b836b02d4b (by decide +kernel)) (s 60 (k 6 7 13 0x89318fa916a39bec5ad674bf572c0ba3c66a9026a911737d26cee591304f9d4a8f03cf2a444855285612371f9623849ad3a1b762ecfa5b93a79c07a857ea65e6b518d339b0a05359594d52cab1da734029396490e793176b64bcf0c977d2981f4bdaf33591195a9310efc3ca4b44a892f18640fa70ee292a62e1d2714607381a961351669a2a923354f9513bc81644eeb (by decide +kernel)) (s 150 (k 6 8 13 0x49f3c2a951f3587092a7cb36b24ede5b50be8f38311b52a52fd50b4683a2ce6953d5070302e161629e89559b8c4e7358fa58a7a306b64b71ed7e5d265439cab9c4b9573cd6d971e5d640fd27e713516c0ff3226a8b19a0b95a1e95882a438ae69c6a31a67365559a2d9f7217a8d060d10ad52411b98edc054ece4990bb68b5190c66c4d62e458cd1a6a752127ce6dc52e443b1cd644c4681ff21de164a15599ede221d973cb71d2b1d0f03e10779cf101fcb1a3f30cb6d6eea587702818ed1dbc5c001afccf6853901644eeb (by decide +kernel)) (s 168 (s 51 (k 6 7 11 0x59581c2c2b41005d16d903cab79a5c03877f542e1fa9e548398140c115ae3f2eeb85fbdb345e3155380c560707cd16a5b66ef2a53e550b62c69d254bda8a486a301b37a283b1820825cf5983e5dd644e123b50e3b5ce0cd8ba4ddf07c0a58ed0606739c1e41adcac18ed7180f6b (by decide +kernel)) (k 6 8 12 0x7c81f0729a0340ba2c72534af52db2a31a60358fdac1f5f125035a5d62348ebb406bb6e8146ba8fc6e30c9af1c5469a8db2a5ed0659923cb4180d05685421f0155a4d6036eb054e3b6eb31be3eac683226ebe72bdcf2a27f3e12a4272a02e0653547aa175a7aa0c0ba2c72534af52db23b5c744a31a68ae75a2ad826797bc192d0b55b0752e54321cdc71775c2716ef52d468ed7180d56fae0e171e5b17b5c254fc7155380d416321aed9ae576bca9931daf582b4daeeb22643b (by decide +kernel))) (s 51 (k 6 7 12 0x1db079504b1ca80ba2c76b1631c59cf387a1291562ae14634eb2b4fa6ef4941d9c56694644c06cdee78576cd73919dce48b11c314e9e1c2c56977018ad62c398a556b0c33a30bc3aa97acd121c62e07396cb6459eb3226ab5e80fe5dd6d377274528391156b9683874b24f93174983dd6e36b (by decide +kernel)) (k 6 8 14 0xf573871f2220e05c334234f285d0c471f1433030e775aadc1b59ed45e271dac0eb29ddf9d9c55fb88c69aed45b1cd48d16f59520ae680ba2cf6c25696a83b182f1f16410d464a47aed61cd739dabac89ca89e5540d329a8089ce673c3badb2c7ed7e5aadf573fad1735829cd2ae0e3916e39d3a116815cd51605ca89fcb4cd666b1ca0f4a97d7290715a354f9acab157e15ea7c1217e6172ce19a860720550e2771a8c69aed63fd5c7e5b5a29516937b9f5658e440f42386a9a1c7028182e739b25034589061cfcaeb89b0b270568dcc87c2b2fdd693594d0a160205d9ed41486a3418ed43ad2eb22631b (by decide +kernel))))))))) (s 126 (s 90 (s 109 (k 6 8 13 0x555271ac7b8a23a197aa445aea5c58cd5ae334466913c084d17c5a8e54cf5a113116ee5c1789460366815d176a2c868f72f9cb0d98d33ad395bb59dd40b046e302ed36c33df287ad3521cb8ef394a2d36c12d11b9139ae96a33e80989c4d86dc708134667e24cf1273aa59739a06e4d68d4b0e6a97cb539da27b952cde55d8b0dd2db3b9e1dd4b85d5b194d9da6591157f8c58972ae5ad37cbe739b2e8d8fd502d408df9e2d5dcf29a2c31b2dce29ba4caba1ae403192b4ab85a9b7fbfd013e9b4d2aed172afd9d7ec95d2adfe9c2d4bd8a89e93b4fb31bc26c939d27f4d552f01afcba2e658f5b1744da98972b712a12c9459f9731b0902096acc47c3 (by decide +kernel)) (k 6 8 14 0x4963e96571ced67b5cec479d272f8a6383e8b9da635b8542345b25cab87aa9415fb14152d7140c6e0c47032499d96c1e65fe7019d4117aae5e860502c11ea92479e6d9da75e868361d1794c0b85cae5b4cbbd32a24c859c126d4ae069b4b90762ce6c1ce6c1f86859572a7dd0ad4afca707a272e6b95fcea8501ed5cbd041b0c0ba3c1c4953c49502b8c813146fb572f41872be933d879cd0605ed61cc52348dc3bd0d463ad1f2bfd7630505e1fdea385729acf6a00bd0bd2dfac948f71a3342b618735533cd605913 (by decide +kernel))) (s 119 (k 6 7 12 0x34d39ae7c3ab19b532d06a4ed40fe1c6997f7395a0f4b61d1e058cd1235319ad7296f45d58d3353aee7a70cf1aecb4b27473ccb2276365d29daa5ce4a9a7dd730a9a2fa5f2b01ced9668b5d7d509e8c8b9da8ba59cdf05dd88cbb1dd7eaa370766b54fb254dd65739817eae4a4e732ca1d0943227eae7dd52b1e94c7a580f6b (by decide +kernel)) (s 121 (k 6 7 11 0x29aa1966fb1d0d13a2dd7c95dac5857673db672210a39a6a35b827aa789f9432bd0dba9afe3b1d13a1b194ef24eae76c932bb5addc06974a0aece59005df288f10a3466235b91358bb38aad715e1a8febbced7660bd92ddcfdaa1c2a5d8f379cd72f66c646b51d165346f45a65ad2858c0b (by decide +kernel)) (s 109 (k 6 7 11 0x12aa48b6732cf2adf8915c805faa8c470b0ba4e96cd52d0aca68d763819ed13a2d32f3bc8d0a02d946acf3594d1be9688d4745f8da53a283cd13b19cd13cf3c44e58ccb52959bd08e689f618b1ad32878571c2ead86d0b64b16237e7c9d2e57a1ef97ce9399ad4d8f967ab97ac834237cfd7c3 (by decide +kernel)) (k 6 8 16 0x9c81cc79e26f0a1a6acb95f8dc77439a395e79d3ccd23cab966cb6ae5b2dd76381cd65b70f45e12e5ced5618d5192e0c47752b2c73ca8c6d0c023052a1710b818172b9dce69d2094334d1d0b8ccd0a80901a9f140f619ad812ca06b70b80cc64ab5342552f28c8472b4705fae0ec5e0f6ba1bf78e6474b72b99f07f9514a2391a275085b295e4911f8ec76a5782d9ece6c102440f70cc1767b9a6735c6cd93d88c7419cd9282e867376a1d3d86e35ce23726cb2dd83330609d4b863996c428d92656916f0b0c478c085dbd820e8685fe4e6a801b33448d50e3fac160f65e3e820d964688dc7e903b1c32620bd2fc605b2f9c0f73f5265fc269e09f181ec3c7ce44a39ae8b (by decide +kernel)))))) (s 121 (s 103 (k 6 6 9 0x72544aa73249ad8e89c2a6da22706bdae1694858d96a92acd66322e5717062ca42ba2d4bbda17d1f83cb85e96a6b65be7332ed64f1db24d398a72fc541f0d12b92ede106b0e6c3 (by decide +kernel)) (k 6 8 13 0x2f6d1cc93b51bd9365a65f072b717398d6b3494f8644e62592a4d82ef4077e1af1c8f446a62b5fb88c4b1a6e985bd78523373e6b15a04f9a04b67341da148c0207355ac712c1ed6c9a0210f5a513247699313c4d43c8b218cd7e0d3c8098a76a698e473a5e8987b43911e0d460354936a92d0b9daa8a2b560a0b9dbee168b29abf50bc66cd146ca179f20bcab51aef4d19e2fabd1f9aedf2a0035f9d53c5b7c03716df65cd9680d0ac068d656d5cd3a269b5a953f4c69c787215e80c321a525a3f375f9b01ea89aad72e8643f50bf6ff5a5666f401a17d12a46b2b21ce6942b1a82e89c4d6543deb9cbd30e30f0763 (by decide +kernel))) (s 101 (k 6 8 15 0xeb6014d38cd38a702729824007aa90d41a8db27de098b85c004feb34a9e8f42c93779368a88c56ef764e16042c1307eb64654f160e2785f8ce15e820164b85111ce52cc8adc6c95da27a3d4f055004cf833408f4eab05a3e146bcd246839da27ced518a90d9a62374e8abe6b85715c29e6d3458d72cd39da59659d2d0aa3d06734142a0332120ce2bc4a0de99cd6282f5a04c18dce9698d71b1318be52cdf40130ae4b31b2056e36eb60921060361f96cb40f1bd76b978a7df4f07c507f9d380f14098204cdaaccef4106058250f4b59ba002c0034b538833a7e5b0e133dcb166fe7c00480f163807964cfd2d1a0cb281e9a404d87b9fda95d84e615873 (by decide +kernel)) (s 109 (k 6 8 13 0x224e8f9723a473965e66b29a25a240e5353b8cd2ade998d52fc7c8970c565b89fab20c7e5d13a5bc7d1e27157125cc73b6126e0312fcf15338971c09a96537c9d294543a50d82b0dda78f82e266582a5a3f5f8a88278cd2af86b44489ea9abfcb11a17eacb4439773d2d4e21e47e5ee688b43491cc297b9d3e529691feb7a62b7c8c82c11d17b965b03053489fcb9180d34fd3524e1a446e3026a3 (by decide +kernel)) (k 6 8 15 0xf5f52bf8f518329ced80492bc09a6d30238fe4b052ea6914f76da82c36b1c9ceda1c17634cf52c182fac772e116a3a2d13eb8b3b729c16b9738b1cbf17a9c198dcaf2463ea916a3a2feb02cf2d96244a1655b260f63e0ee5cd76bc7d863b260f61cb0e6ab3dfd78bb5c18d126af8ab19a458359c70c97a593518e6884c1a35a0dd9274d9680d470315400a647992c1681ab0509d6b330547a30cb1f398e70f444e74b46f548d50ef6f1c99c0dc6a12a689c90ad518e472393a71ce29d64b166991cc73a5b25bf354a9f88cfe4bc0637188fcb (by decide +kernel))))))))) (s 121 (s 96 (s 85 (s 91 (k 6 8 14 0x116a911ba2e1f24eb2a4202b406c441d4e6958ef6db8d1eb07a97eef434a2dd51897c0dcafd2022bfa41bbb3aacab459a04dcbe48b5f2dad3aca01829c76755e6496c57baf99ba176dc6f901b160b0d1a65d8864584de0e9f0e762e06e10688b87b8e49a293740fbc81a800176cd9a28f724d100dc656431662ac3586b8c2b4ca916b9c8526479b53860daf0526ecfdb5c62d2b4c8f7e3eaf5248c59b379b87a24512ee305b2321993c4bd22becdac9d3448b4af530d9701ea50fc3d5c5a0362cd9c2d407783f5a3345aac4b (by decide +kernel)) (s 115 (k 6 7 15 0xc4c2b5ce47bc16aa95de6b712999b8cd2428f70f403060810486aaecc48e3527190ef19a183639a977f26edc25a95cad52789926e3bda77a92df458338cea6a96839c6415a22e86135c6091d6a8b46568937ae32e28a321cde8c9c577b68f81a88937af5f3ad55b67b51368b81af5d8f68f7a9a764e33b7b2d22e7345d0e06a341aafb280c680c87abaa4312723 (by decide +kernel)) (k 6 8 14 0x126430d03c260f0c80d86ff3ae7c58b51819140f7791a0d86e566b35de90f95e3dad86d4661af4f5599c126788580d0e470ed4542fc2b4c9e87c2620114e11e78f87b584d16f238e34cc608b0aa8ef4f9acc5f7c2a266f4f35c6fcc1440992d53c0be172381ba9f1a2d46e6c01c2de3e4eecb8339e1a289376546e0680ae257037c612d40608512ec92e003de9cce9ed625f660fadb25dcaaad78293ecbf2090914f0b354afd925ae4ef8a4c1066b5a67c6245ba533e4118d0248eeb5576e6a7483ed2947cfe213c2c96ad6aac58ad7679e2807b5873 (by decide +kernel)))) (s 89 (k 6 7 13 0xbb068335f9fad2bd018a484e94186ab4a592b577a675b0d2e3d70600fd4e93699d800e0e9b4a807b1fb97432561278a12735b2cde0b4caeb3533c487cd4886ed00b5127f4f4c4bb5c3d8680e0f037e8cb03319bf4677a613412e6135d96b1403cacf824d47734f6d0ec7b0951d17c3 (by decide +kernel)) (s 77 (k 6 7 11 0x228a9df09a2f8793d15fa738fedc8b6b1cf77a299b51be3dee84d8eeeb1ca5762e5418a6e6d0cfba7799af4c061903faa567585e2c9c0e24e52a497fa99c81d62b1424e69cd68a77c4b5105ce13453b916036ca1e00888e24ef7bc732528c80bdf8934ac0b (by decide +kernel)) (s 83 (k 6 6 9 0x26690f5ef81f5e4f5ea009321a8443600aed3ba224c1690d4e793aeb25ac9536520672a10ee6b22d96ccd4ab5c1b53b57bc8698f8fecf6b (by decide +kernel)) (s 101 (k 6 6 11 0x10df3c33edc89120a1c49a560782979de6ab7c97e5b0e16ecdfa19066f1eb99677cf4c9d7f2c67cb4c985725c2d12e7cc8816d50af8e1a5663 (by decide +kernel)) (k 6 8 12 0x35569e9c012391f3424c16fb7f22225dbde0b66f700b48b1a6d94ee089705a64c93032191e9b4c832c41266b8ad415dc0e66b10375168b2d121910326ab80ef210322e6b2da77a2c4ed66866e334acd68f1664dd709782d23b1305a942cd874991eca604d4a3bd8681761a54d288745993949df2985a944e677cd6cab4242191634cc7ab84f415127390fffd1a994d05b37993a664368b6ccded5fc936890d72b8724a2d86d906023c30d5e9003ddd843d5e501645add80cc73ca41f25b200e73034c685c0e869cd725b40f853592549144ae7f18cd74a042e064312645a8f1715398a2bb3191f0729b4dc885284feb5449854e6bf40d21e5d3196916a33269b52bc885a65dabc49974cf88a1164305a5deb315a3e390a3a2eeb (by decide +kernel))))))) (s 114 (s 89 (k 6 8 13 0x6caa8cd91f0c544b0fb5ce4cbb902dabc87f03b539b558395ed7793da33d7adc7b3afdea8efc8741ec7a64d96c7ee5d3305b7bf656c91eabd7c43b22ed395edee86934d46f06e1c8a9e933c6b56bff51bd5017cdebd27e939b05aa9d3827a5c412578b9941b2fe57d4434bbd688eee4d5e88aed469cdaac864ec877030c8f78cdf3d2e54d95c6ac9384bbf2caacd3b3719d8fc2bdae8605a23790d12e337aba523a174b25c28800dab94a1e49dafd3a5deb19e90fc8a0708375252897066a70703a2dd6bdf4443da39140c07558307350bed4010e29a307f4c06ce13be6498241c79f662803aac46a3 (by decide +kernel)) (s 85 (k 6 7 13 0x61a0d13861b51b61a948268cd52fdcdbd5197d6aac367225f0d543990c19a3719698d5aaf1e0f6b2cc1e37eac1ea5cbb7534055756b827adb7d6fa2c17ac1821a68b05eb46734c26b73553a35b0783732d54c99275f57aa0cd7c236863477c0feb9cd0716b46992c93a7033ac87e5d2c4df3e2bd453b26dded7eb75aa980f7d10f319ac3603d60321ae401acd7abc79c1f06a3 (by decide +kernel)) (s 91 (k 6 8 12 0x2934790c36920b49779fb05a64c8fc1f66af12ec30e4a87b1e39c3d564ac443c8709bae870354a77a48dfe4c3449a40f1da8400431bcb207fd0243e1e9361b540721b03abc3bade3fd64347ba12e7ab75a87d1d86f136e00c869cc8b7ae93a9fbdd6e1e221cd0c0b81f28f7e542e0b05a446b42a869781eb5e2854e56f02db803c562628f30183dae56d7ff8e634bb1c8b0e59faf7225e0e4790e8b (by decide +kernel)) (k 6 8 12 0x899314ef81c2df4c96a5c57a191ad2675fa9dfa34ef0aee7e45cb832a6c311aaac4d09c6af92aa1392d4bea8a406aa41889b7a9a5311a5df96ff4d5aacb193e5e2d4accbeadcb4db6ae582e3cf2203f030c4876ca56ff3c880b84f9eabf7aaa56aa84c0016e5896a82d0125f07f46392f6b35a640ab1ed47c169d303b97f97025d16951b6a02efe5546c068cc105542b1af2c76f53060197d7258ed32f44350944f536a84996e5f565b40e7b7a8dcef2f503eb12f550922f70ad081b0d7ee37b0d9063a2c1712316440c76892777aea360bd0ac0d86b971fc86f31b3431d1674c1f3c386048a990eeb (by decide +kernel))))) (s 120 (s 78 (k 6 8 12 0x394818251a6e90a3179eaf35fcbc1b5ce4f939c075b1c52779f0c66a7ddcb02ed5a934e91a625ce6d646f05823503d6259844c813c69ce713c4e3d5166881247e588d93c7bcd1c680bc51af2d11ef35bcd7ee743db04c082588d8ae27cd23e5b8eeb74c911375fac65a9a15e4798162a8789b2199b949069a64ab99f46b0f574b9a4bbe63d1a5df618135da8499820134b976ee6e1173cad869971a3572aea9e04c3d03305609e937a735ea4abfd6246ba53660cd1e2120d86c870842a34e0990cab (by decide +kernel)) (s 90 (k 6 8 14 0x3aaa76b29ae5d24c15629921508f123424ed68a8e68f6babd60594d9c81655e933da85dc8a96020d6ede74e0915c37ce920443833a49540da9aed2389e611618cdc0e04789438070e5a2a730e449212411d2536cd655e9329b5dc14c49324c1d9b832084354ed514d14d2ac08836a60a0539525e7b42f4e0974bc711927e80808637ce9772c469f176fd70b4bbe21e8088321956ea36c342fc1b7cad7bc13248f6bcb64ed0e74b88239ed2ade0cd24246ea07aa20e351b6d7bf26be609d04c917caf1ab5aac61bd6839cc0c0b5db091c8f31d2a64c655a2e5cd734c46e5f24992bf03373e653768a9abc1703c336daab033aa65366b83201edbaf41e80b41b25c6d29e68166ba332a9c94d7a318177cd6b (by decide +kernel)) (s 84 (s 132 (k 6 5 8 0x336e8aa92257788dc503ca9956a588d7a03c0649949572596d03d2bc9293 (by decide +kernel)) (k 6 8 13 0x1db778a7cea319aa74678176ed0162badc8ff59ad408fd65583246ca9faa03aa64929a55c9749d5d6ea4ba21f8f575754ab21fd6bb4029ee976802ad064953f540755e148e05e3454e33412195683fa56751b858583a901466dcfe876ddfab07d65128c870beb57ed783a59614d52ed44f500384029c8655de7cea587ee6dbc54e40683c0497a8181694ca68102cb3daecd1ea5dfbce50700a6b8eeb6cd1f1604521f6b9a4629101c8e120b5780c860e1359366bb4478c549fbacfe8868b4c8d5c682006e35194dc3d32cc067d797a27ef21a395240329a04a588de007832014d91bcd8ad0655cd30ccd307ac9157eb038a51a8c85aa7c1f8e17eb29b6aa79567b6ebd1ae5816a36f3e702d49e13 (by decide +kernel))) (k 6 8 16 0xb89c8cd7e7004680dc4d319a01c25324b65e6db3062971f8c5452e3c2e668538fac9385e3e9486386aad37b4b9f8e9419aee3c2c9244642a293fa4af5526e01efd9ecd936ae0370458d086a35da2dc6aaf21ac2f6a51cb03c170345190d1a3e023c1a381ee598cf9e26afd521924a90186a7d1a17d529c9263dae4b454e8dd78932f77aef7adc892d5fd9b5a27c1a625c24eba5e0817abcf9a276f3af890bd4f04e4b15b77a12400bdaa771a93854c80266f40c8e1558e31daf7d103e52324eb8e698ab8f3c12603236cb8d4694c862334a9792bc84dbe381a42dde3380eab3e623576a0db688d4180db214e3ef6662daae03b5a9b7abc1303c29378ad0734e9249acdca5c63485a49a16976ea9eb60980d2990cab (by decide +kernel))))) (s 126 (s 90 (k 6 7 11 0x1798cdf71ae25aed11a8055134fd227df7da44882cc01ac1646a3fac554e04c578fb78ac053c33bde9b8d0cbe4c88a80f4e6b2af15948f318a6d4a98d1498689520ca6dbe700cb2adf2647c9538cc978ca7386abdadf3031ac0b (by decide +kernel)) (s 84 (k 6 7 12 0x2a27bbd46ed70e6a7237b6687abe71182c8d477912ebf6f510b0b97a56d70a2391c2c0db9a24a6a931481e8a321524cbc46a34667b7562b82c565963e0689d5002391a8feb34a64d32311b0daa1aed44b65529ae1265c32ad768d151a76b6488d2adc91397ed60364b1cab691264e5cb3b52bef3d79a4ab826a3ebd1a57829de5bb97aa030965f81b5d0c0b (by decide +kernel)) (k 6 8 13 0x4976f92d16ded1bcc7dfc3dbee912f44e7de7b406e7de46b02fab25909405de6bd5dff58962902c502e89ea3134c06a91ad522cdbfd6590161f1bcb2b78235a2d9cb8026c3d501b5d0ef6bdf238695a8c66bd7fc8054f5635dadbe38eaa4bd7eafae88cb29b6dcb3432eef5d2b2af328946669f2091f3b4f52f6f1feb550bf84d76e497b5aa785d669ba9027956eb529f217be407433cd971af7c00f59a7e808541368e17cd371be7540253d54a00abe69c8d4623 (by decide +kernel)))) (s 108 (s 85 (s 91 (k 6 8 12 0x29695b9d2a338c8adfaae7c3ccaedcae95cf5cdb34ae37c80cab62b4e9a9f2077165d2ba8dcad03b84a66b55f2f5ad8bbda97d28652f9199384a5fb5865bbc4dfae9648098966b2795615dad2bd0f27aed7cb8cf9b6519e37c80eabf4f1e2af6bf09bbd2d71344f866909aa566ef85585693446bd6b78d3558a8cbd7198c976d28aa87eb53334e463cc534721b236493364a52dedb529bd62b612ed95603cdbab60b01899aff7aaaa993f094e53e40401926d56e884dc643 (by decide +kernel)) (k 6 8 12 0x9cd10ade56221e27c99b1564ff017b7119b587395a7c6ee090c093921fe27b265f5a935478437e77583b584d0bd8aa8808d7a8cc10d37e655896abf7b12a99f34fbe4bb543cd73ac004d3e3773c80466090c6992d1e88146fe9bda03fae2683094000bb63590ea37a901d5c6f3a775f0c522c55360d602d643f032cddc605f560ba502edb4bb23301a9325b348bf54098ad6e628d705d98b59a60b9a7c98d176019f321b21c0369fbe0b0c81372d9205d18b59d6995a19a334bb7c5864bb1d056ab3941c646f3ac568de7cc79aa9b249d249b4238f96723598dde4274d486cd9369521f05998dbff9165db0190fcb (by decide +kernel))) (s 89 (k 6 8 14 0x6933c6a48d2a75276b4cf1a21a28b12063aed92e67e660cdd30cde74c8196356a6721b343421bd33acb2873a1ca1c86592127a1d88f3ccc19d24ebf51965368fc9021d6ca95d8b7a695b648e392ec47b5b25cce77f33066534bbe673bf934dc9bf734eba990ef3547cde9ba5b24703ceb3da43f47499163580d112abef3cdc19825dd2f3c90d7bc8663aa727a67953ed62b51e6a8e07a37afc239635de40bbcd25ac5c0ef2420b89a631232febe592ef432da7e19e8b (by decide +kernel)) (s 97 (k 6 8 12 0x1d3aa8132b465c6bec8d1939643bc983eecae7b25442bd719d2153cad926517b6da3ad739e191643426b9725c892e669a332cde5ab02cb2c912c09e2d8e1232faa539ecd4c92e8195910d643019669589144429e1e31bfd2b5e0018c8745de493e43539822360b73d57726471a6d72db23581779a21bf87d58a68912e5b66886b218a8b72265a64c11acdb8a9971a21a8e26f2ddadcb152b990a90edeb12feb (by decide +kernel)) (s 101 (k 6 8 11 0x227abb7719a17e0d8bd6830ab49733ce5c8c01603860b8e088d9af05aaf0dcb55c06a55d0395750674f8663f5bc76afec12feb44a5ec46bc7ccb176a6a55fc2493c3e56032cb1e024bb5fd9c21b344ca64b80d2bfad46435b90e562370f475a4ae1aa6583dcb25ad5e0f41c3fae8a4b55e3fdea9c1aa469867db8a499a532a1e49c658651d24ba706b02c929de3297e938ccd38e45a8ceb (by decide +kernel)) (s 91 (s 109 (k 6 5 7 0x795122f0e8b8d29aa40e436d9bd3a9b4c6a7a6c845833 (by decide +kernel)) (k 6 8 13 0x440f97dad2381eab849509287d2f573901a5335000c1c8764a5df03ce50b0febdfa435ba433c0fab4a65913f8b1e6c031966d3f8008f5ad7434e63932d4932d35928351b5a89a65b32719070654cf24a40ebfac533a77b200e060cc76fd0021c8b175e848bde034a68a2559a99a58a0e95fd009a68864872832f9993eca334a1a1643749d5805ac8690e30d84c6be5629aeb447e59ae898f07537084ccf2240cd704c7833269341c19538cccd5a6ae75a11d6dedeafeb34d97f4b9a6cbf7c6a68ad6037af871963e6b9306f89a05e6bf5a07b0dcbc34498f06299af872a60ad0ed1480f89ccd03d55c013c09b5aba716ba19ae1e569df8b6c954b40322f86f59ad03925c033e5ecbde600605c95b982e269d0e06c3 (by decide +kernel))) (k 6 8 13 0xe533d38c0b689689de880dd28c2077cd372cd699fcba5e6f21a54c920d0e069cc972806aaadc1334283be0d2654cd48f5c0cb57656ae4bb0749c937aceb61a6d32ec4f3c94cbf6589fd600d60ba04db01097b409049262c174a705fd7aacb244ad8bdcccdf27391ac07d5b9605cad62f24656a1167c723501d519a2c38374ef6b4cbbd321a458732ed691e47e19d66304094ddc912091da99167c24a20dccb6f479a659d6258d3 (by decide +kernel))))))) (k 6 8 14 0x2da6a65c8929e1c1bbad060965965a7cea6626be09adb37b5a9a1e599ab6e35f04cd86ef6e27298331a4a7c80bca50b06c3519254b831d364c025f641be244b9489e34d47ab7b686e796439f664af935e8b440835f9623c5e10f075f2e2bc551034da1c850aae42bd39a68cfb2a40df07b5f278ea5c95e68960ce53c7dacf26733c95ab833256afa47a73595689d2fa9a3953c5dad964bb2a25a991634e5297edfe5a931ca694d6ae658308f31ca6ebe1fe52d4c95eb865ab99735a3a5fb247326d5d4b2acb6bd31ca8b2024bd516539ed6641ac0b (by decide +kernel))))))) (s 125 (s 89 (s 95 (k 6 7 12 0xb54114a7b2a1f94a1a75e16e36aad267d568f56831421614eb28a042e18ab560873ac165682ab341ca5f8c92a715996a5893f515410e16855ffbac36baa96e4ed54fc054f1abd0feba7ea8a019a419a8c069975fe9dafac70cba4c19b2a9e6901c57c5bb365abce9740dc140649027593ae49767d5c53 (by decide +kernel)) (k 6 8 14 0xfc8571cab7e28a7436b21fa82d172418db24790f93082edd459203f7a3687f9066ede26e283060936ae13bb68f95c0d2e78b97b5614d470e5109e48d1ac7ca6ad4e391260b97f100420a7c324890c6857e2c7920cf0b1062770205301a05f948257d0b40660901c53c198cc6d70b8674a844bb56a31a74a0352f3a70715151a333c40700541ea4afb4f420fd4421c1824e1d2177f8f4286f7e946b46bca01bb36ae86d5eedc2914b4c1e06b56a3c1fa865028daf2532c4b83f799c29f0f6b (by decide +kernel))) (s 97 (s 96 (s 91 (k 6 7 12 0x10348695301b1c12e43489d997344d961fa521f893fa84d73f28ad73c94ae63f1c245b8a4b9f2588d5824485dc8fdcd3314d8616fe465b218ed8419f59b3d1fa8b722456ae6381a6cd86c925fc0d327b345bb5759367734cb6d31b990c723 (by decide +kernel)) (k 6 8 13 0x56747243608c53bc9922bb0dee633e4bcd61c0da1a7908a6acde68aee2c06c25060a74f1a280f6b1c8032f91e1275c0925ea6d3f7f80188c6be18aa9e5b528038bc1647641bb8c15cf85f8d975bd46f3e6409829b353c73a78a04ff99ed33da487897262449c392d120411d5391b0916694456ae672211b583345b6cf0b9aed2094df9e8c39b0dc501970ba8336ae1805b419c9629ca8389016b5705b5ddcb04ebe2cf009973dc80a66634cb7a3b9b4b037e45321cd629c2571e9a793e06ad0e5883932d9168c86cb5dbf86be26b2538454c3a60421e325b0e53f7f845cc8a72b20038a60ad72351566676bd48d73cdd6cd746553d188fcb (by decide +kernel))) (s 108 (k 6 7 14 0x2ce1f034ab9b33da43b44e2d5a2c559e649d39ac2ed2dcd027f380e1b5d6568dcd18b57034466cfa9a2a2800787b5c0de3cd9a33b4f9e6dc4fd5f5810140fe7a291e75d14ebf96e3727229d314bf331a1643 (by decide +kernel)) (s 84 (k 6 8 13 0x84397ddc6644ea36bc542e184e99536f42d9ba4a328d8acd1b8eb4068fd782160830976c470e57b5a3315dccd3b3fee4a9a9f2a9df8217a358be9ea4a321a2fa81c39cd4281db9c4dfe14d21d993abf7a9bfc41a17af8ce99511547a3c2e543875ca97910190ac3ba972a85ed4a997e168b3606c51da4a8845b5cf52d13b5faf851946c26833c7a831b9c3e30f420ca00eea5ed6cd3628f47d4d1516af5a05dbe1769a0d4b467f99a3095d150252cf65453d0ad687fc5bbb75a45b2926fa34a6a321893 (by decide +kernel)) (k 6 7 12 0x55741b8b076d46ca927caede2305bf5c586c5182a333da2744c97f596d2da99367c5cab1086d86259ee558854d4b2dba764c8d0bd1b8dc685962e6b13e4e97dae45a8c87098493384e1713626d9ee26953b3b823a97092125e7a25cf8b15ba056e813f968a748ca372dba311d8f6bcc91e4913d5e4f20c344e853f4ad40bc965ccb685e6c3a0add0235da0c661d7d387305e1ed624ccb (by decide +kernel))))) (s 101 (s 137 (k 6 6 10 0x1d4c3b75da6b55d3bbb7d0c33014db335cd469e275d50352b619a496d7fdc9c534c47630481e5224fd440301c2e120dc49820cd19d6a3 (by decide +kernel)) (s 161 (k 6 7 10 0x751aeb782e3e45d2e50adc9e8ed5397bdd3b0dcbdaa285761f1763054e307506e14d73a911988bfc4a7a8c3767e592f9e122792dd74fd58add1f427127ebf5ec7a44594e623f5ead3f57619d60a37984e00d4ca0f463e361853e1ca713ac4bc3b943d57a7766a3 (by decide +kernel)) (k 6 8 12 0x1ea34f233e06c512b0dbe7f00dbe7f025d8d6635166b8b2bf615d3428abfa4043a37261ced32b6ab65b3853b345c6c634cc80c29f97a9aaf54bb4380ad614e29c311a2606f9e895bd006d01a27461cc47889f4a12b79d60a2ddd9a8db3a34893a01265bb335ba514c286322d8695781a14f3f822497635f8db5074ee4c39e2498d9098e6ede5429f961b436cf3e188c76c66c370c16c50769d63b5d9c666967f2e1d4db992bb3ce4be78a7839594800e66032598a7ea75f0de6865d9f97a325f3b6500311401aa1ec3e6cc19a3c405ed066b5f9614d8773b (by decide +kernel)))) (s 91 (k 6 8 12 0x1ca140db0b17b3e2d7f8c49fd30da1b48760b6c7a75d8f6c780a7f4dc72b034eac77090ae9995aac2b9d58edc6234412e35449824184c766d5ca498edc4875e329818918829b6d262d04611de4a2dc94b9e9c29e2d7f9c87ae312634cb24726e8d57a901e9266b58a0cbde9871e8c29f96458ed21f9334f8253d499b87eaa97a305a5941a30640c1f9357197640deae5365dabbcd06e04f42dfe59d669d2b4e64b95cf4aa88768a6c6a669d22efa168d6f7ff5f16e50b321d92c0e5067aba36a7e5c2fc811901f2666b560b5492b21de2c792817126d4e6b0a6c3 (by decide +kernel)) (s 95 (k 6 8 14 0xc35c8e25357e11df14c3b84e76b7b7cbb9a9cf944be20c7e3b336633dc6be161471b97ca0b5d84391ba7c2cb6bb73a52d1549088f898a6748bb3e2d148f1434cad4af46a355bb3d1a75a978a023c50ea2690fdd9a17cbd5d461a75a3c2f19a204fcbf1d9e2629a650b08eb1adb2ca9df89d9a2a540deae29fac0c1dea348015f11d783c4e9fcad3e34572fd476a9e9cdc8ebac805a20f201ba098e0b3bf432e0312970f8d2beda37a6646a0cd2b5e254bc7968da9dadd3da4b9a2b77856805dc989321d96d7e0edb4dcec6bc09cc8614d861b487f63487e15c6b0da1b4a9a77c192487f83b63babf745727a70da35fc58d33ea94b1268b81954b7672374e09f1e174a0734813f06c45c2e2993371a67bb73622937e256616e36c7e2bd4e614dc623 (by decide +kernel)) (k 6 8 14 0x425d786a78a4524cf26f2477ed4c98c3c1ea89371a64473bcd829e4a733bf4b0714cb3eba73bf0785eaf4db1f91f0e4580d23e970c383e58f0c99b57618a4aba2480b3709cc29aed0af73db1ddc7579ac7bfde4ef19d66b2140dafde69e33dda04c222c368d32661b53bc0d8a69e1461b0d3669e741422f061952ebb6684a4c4e6a79d68b1c52470269346985372e6bc6586ce5c2ff2e7348ae26614c36f0cc601fea776cd50ad2075bb353d1d552715dd5c1d725ea5d60e8376eeba394a1db37c060f345fba23ce29b8d1ad190ed9247933eb906903c578a4e02adc68162204cc8b64b0d6b49a3dfef8c8772556763b4e38c29f9623 (by decide +kernel))))))) (s 109 (s 96 (s 115 (k 6 8 14 0x146a12dbe9c3ba8d91ed3ad8227a2223d3a8d126f5824831e4f136299332511a749a937430eea4604e18419a4d13c2638a62a4ac36bd1f0dd4f6dd65425d387751aa36a476cf954a576807ea699ada01b1da9ca914535c9d29429f3fa0664cd6b14d9ca6bd6adbffe8aad467b5866911fa94d9ef8dec7a2dc89469cc43adcae4d57f189331b0d053aea014ac19b288d192dd3b2fd284a066635add69d02b1206cc168314e958a6e8cb59a23455a4532d198c09b8d14d40769aadbd8e89176329bab349cc16916a329ac246df3478ecc9ccb89371a2e79a22cc703 (by decide +kernel)) (s 120 (k 6 7 13 0x15942e0c911935a4323c99390abad123e127b4cbbacc7a3accde891e534a6916a331aab5ab9162306f7631cbbcd67c20b1d666b6193355b5fa148b065d6ca7c06156fcd26fb77279bb7856c7b56393711ca6ef94c86198cab860a298e28dd5b68130939ca75845e0df3bd71cb1b2cf003ad9df367bee04e462a0ce6b94a5723c418dc70af9b4b0ec74975b1917aac0a888c703 (by decide +kernel)) (s 119 (k 6 7 10 0xcf53b99d46b9fbb53b98e99e6d4efb7b958c951723065836015bc12198c19917e90075f1aaf6f34adfb7c270a73a3c1db334ede09d78c9edd1d564cfe9e3c7d8fd3957f67027731b8d140957e1f4b87808a2901fa066b59ed33d95cbc4b81ffe021e246ff892cdd571902493d191623 (by decide +kernel)) (k 6 8 13 0x95b0fad1c40255af2b51b441c1980d36826720b4eb6a032e545263f4d81499d29e8c19e0cd40ec70a07374a4ef31bb4036a663e1d289c52a3b00aa2c18d192b9e273489d475b44193df63c2e5744ae16fcc5260528b0ec703452898e1122f33ab8495a77352045a8cd4859d8773596fd694446334851921f54c669c2c4783f1eadcd367a44294ce5581cc6b1d38e0cee4c35abf02aceb65aa765a63cdac2064bc3bc9871929d30f8a15695a2a79e01e17090980d3a440806a8c070361a0c5382482d70618e5255e0c8b757cc9d268374a6b5c677355c531529b8ff324a5300c381ca54bf829a1554a4536a939e16eaeb35b0d9155e8f06c801ac3539a56034238ec62a77a4d4a68b85a4d2ae1b0d854e3d71c30e311813 (by decide +kernel))))) (s 108 (s 131 (k 6 8 14 0x1a7e8e0d6af4e6094e1a4b6b165ccacf87433cd845f28a76b59b634cf41b1e146a873a273b4f9038c467e97556361824d2e3fafd936108cdb79571a569ce94d8795a766bf017f199b2316393a69cd2becad03721916a334ed39c13a5ec1a5c7f4d13548ba58241e190c8b12cd6970efb1ba5b1c130ba484f2fe48ef6bf352d9e4cebdda95a73454f49e490ceb35b6371925c9803f3e964598e1b38a6d6d56636917a94d5660b980c979528c2730a06ab048685f2904ae6b54400604cab (by decide +kernel)) (s 91 (k 6 8 13 0x46499193211eeb3cdd09fd9baee401a8363c485582d2bc16ed32a60344bd6d72e8212ad8b267d94bcaf63deb7e67b6dbe640f2a24c85d60b63375edbb17b79e74f7ac8b3530400e29239f04995703cc82d11a3e5e6596a5729b1f93305ab442c172f05a6ccd6a578591679d3ec7f194a626e9d84e6f5d640bd658b42791e6b27c9a624cf294e39a6d4e31e94424a56803bdbd98e624c14bcd82921f9689f3127cc2eb3e311d56e3 (by decide +kernel)) (s 101 (k 6 7 13 0x3e597af65cacd8c7f804e9d868a24bacf2c2d9d8cd267e54e6a9298063c4e246acb87b737bf17bcd80c0024d66b1763718240f6ac73ac56bdf093363c47c335c3cd49bad767753afd3d7e1f09deb5e811873 (by decide +kernel)) (k 6 8 14 0x10e32c73c6042caad5bceb2a31965145cfe1dd60f52ad63a70888e758a48f7598d96da5cfeada92a330500cbb182fdd14a43ba51b824322f864dcd2e312d941aad1aa02d36d5ed5c4b70e932748a48625c0016620655a1659549f3c4f9e4a035fb89624eebd563de8d959b6df89c624c5354b4ec679ea3ca4de2e19e5c6a4c466ccb26706f2479f3c4bf2eb12f56d74bee529b57994aed297ad315afddc6c0ed60bab7aa3a38ccbd5c6e9cec6134986c15b5dc8fea3e137e1ce6d6a899bf309aaddc6d9c08e9d538c469359559f1035b6398160da4cfb1c0c5274b4d569b4e9578176b5425bf32af0b (by decide +kernel))))) (s 120 (s 78 (k 6 8 15 0x26550b5295e01cc2c57b8ab654f9236180d366e9638aa0e1063a7462374fc31dbd5d8f235ad96c0d96c1d69ed6e9e12b03c2ed9c387a3a47404f4fe4a936eb5cd21dc4ee912fc3ab935702f0b7e67b50e07d25cbb4c110f846c11ba74f204be1933149d7023a70bd3d6418fcc46d57c3ba2d6a67b44f266f5c33db675aef503badc6a1fb4078e55bd8d369f20f9563608a98235341a8daacaa4bd3c2e113e694b7e629f6e7b44b31c32ac1414aaab9523fc88767b6ce9cc15f809ba101ccf6c1cd60fc59a8336db846c027634409e5c7395c3d0846f9fcb6b7ad56f918d1509d4eac15296f9ecad6840ce54d9cd6e3 (by decide +kernel)) (s 84 (k 6 8 14 0xeb85ecbb779379a69340bf0fdd126e9340f1e22c791ce6ef3da47ee489864cf461cdf2ea0539f19337e60371ba4e374ad9ba83eb66883366108c4899a4dd3dd7394025b7957c395ba2ab5ac73007dccb384e9ed6935fba8ef22454fc064852d6becd8f2504bb581f4f2196b979a0677b4bba539753e377b2d51e17e371d654565bbdee608b54e9cf6bb6f2a7b6ce2953a737270a6371fadf770f575fa8e5abab3da05cbd2d562a835195703 (by decide +kernel)) (k 6 7 14 0x2156f449171354e2b4468984e9344b571515b51bd26acdd37c6af0ba4ce6b57da6b5897f5e33a75382e9c39aa749c322c999edd2e9366982edeb58af49baa559bf32ac554fda864e4c2a1542d496bacbcddaca959b0dd54b0966b7723d476dc738dde6ab3da2ae06a9abc40a5bb884a53ade9cfd70fffc85027078e63b76f7aeb691c0612932d5198c5513007d1cd68a97d4779a066e3 (by decide +kernel)))) (s 126 (s 90 (k 6 8 13 0x3552f55b813b98e92c32a149371498dc89251f0214ed6c3cdba5c9363bc3fa6dc2e55abf655f0de6c1f47578d96e8b5a9d5779b0782d8bf1ad479b0782ca894026b4f57afbeeea4ac1d6c7784ef2c269e8d52f925c2693669e8c09a964972a53a59ec7ae59822e57e9d8dc1b449527224d8ed9a7395b6f07d1870261e26ce2534ea05d24095ff31b8db3bb76939b2dc4d92993f53da74db3a159da5e6c1c09976db994dc4ed556f4cab32c52c1974fb791e6b74ea4c3b67eac088999ed607b4a9bd0a7c8b36c7ec581099f0e14a898c7bf37cb0b6e4c75da6ebb4526eaea65bae5269e8f074378fbef0af59ed03c49439315b43400100bf4b938f0004d1d56490218dc623 (by decide +kernel)) (k 6 7 14 0x42ed42b9df987116cf83850e42cdee3c094f92c5d7b2dcadc68566b4bbc112d62cd99ed43b658b24a8dd27b4d4ce9d9cf3d7fd76ae4a34e924d381de599964bf792659f8c546d3351ad4c39a962984f5775090055f0e7380d3d5a1c689c0a5e132cd1b16eb5c30ebd96d918ea52b4d9a9375dad187385739ae0fc623 (by decide +kernel))) (k 6 8 14 0x7cb6d63c19de71225fd62529e962349b9f1f2a9267f5f0f133b2d118b0a80aa44a61dc17e8c8178b2da67122da23066c58a44f30c252f5c0855973c18a82986e64c03ead5f674498c14a09604d4b7500eba38faae9570673971acd06f540151f8240d8b7503f443a790442714c855008346c3b678b1c99873daf55553b8a755e9924560f82d9c8d2c91661c69cc19ea91c1bbcdaa6b4f541abf288b11b17abf434fd61edb92b71c69cf541b8822c09a8cb6a57fcb57554a7e561b5481c9b9570c93db499b824b0ca94b25c047d3a270756b4d0b (by decide +kernel)))))) (s 101 (s 115 (s 96 (k 6 8 13 0xaaa35812e674f7bd8715c8e7284054cbad3af04d3c06c326f23126890c81e0946c145f237af460b75cb044a0361c502ea958330512978dea364e233e7089ccf927a6934c654d6b64d8d480b6e349cd7361158ace0046608b81ac4b525b9ddf334e9ec68a3cf950b3ca2dd2c06c381a2a5f74f370ff4146a7059c2598edd140413322b35355ac172eccf1a3b1d865562b6a76cd16a53d623a503b135e634f2dc9262335b235e8659d78b570481ceb35a25f2b92c16ad004ad86098a00c499aa62d182cc82252d6088df1e9e24cc6e3 (by decide +kernel)) (s 90 (k 6 7 13 0x6c80051260e9cabad60a370212e596e7d1cdea1bc46d35ac99fd701ba00693333ec7b07a480dd9e22b34d921dc0b55adb6476ccaba65b90b77f9a49faa2919fd1335ad39c65b2d91268980b5cd3eae041901d5d6f7ad1b0d16b300f5378f063322bb49ad63816c549c5a9c63b7301bb394b779499fa3126e3 (by decide +kernel)) (k 6 8 13 0x19838e539a765a05c1c8b9cc1c0f05466f35efd1db315f119466044cd137582f879b27b0de6c81398727a771a26062dc839172b25a75a6355def01db3a546e044cc1e17580d72ef4dde177324327272936497a371b569991ba760030ca501eb7802a6aa016899ae479178085854ef6cf1baca9828dfe899c8ed51be9f0a3deab05ab8182e674f25e966708e7b093d1516c9f64d19f4234aaae56a552ad7263ab92d74a2600c0b25bc5c192048dcfe814c39766303668dab71bb3 (by decide +kernel)))) (s 119 (s 161 (k 6 8 11 0x72f2ff229ae4caead40f61da88c498ad0a02d13a326b964ef02d07158ad9502c14b2059d689b07514dd889bac3dab85382e46d065b0f893fe21dd4ebb2e5d808d0f15fe5a8952370fb1bada44675c170b5492506dfee1984cb126232cb087a84675f0f47899e25c142a599cd0db75c16734b2c0eb0db55f0db04e112fa387a8eb11f0d6b51a8dc9452c311a304ab18f035398178b2d02ec40dcbc478ccd56167cb805b0ceb51b89d77be29d9251922c468b47cc88feba2b1116630a603 (by decide +kernel)) (s 157 (k 6 8 14 0x29215035180853f0048b0514c466a179cd8be28178011e2924282361a22c7f4ed9aaea50b0b3535a188861ae675d85ac169aad719b1d6615ae861581e0aedc1eaa021ab8cd8fcb222c45675f2f8eaa06a6be3b1c53c1b0d136c45acf57c78c8b04e8ce69c0d2cc930678ee0325c19e2d989d8698c121fe2b0de1d8ed878307c180a72b337aa2bbb297a8b2b7a0dd60bae1d7eccd7a816996aa14d9275f3302c8b051bc644e05bb78c81e24d16b28482d140614eeb (by decide +kernel)) (k 6 8 12 0x7dbd830ca342479a0f73118166a0bd5c576a79a273af86abddc87e0fb7b043f03d54068dc9f2d564ac3f0d87cac7c505b045f73a4b1c5688f0815a914c113853e1d8eed692d44a14c076a77f56c90dab90a116636a6ab808829abb0dead16c85a99a8b56b3a70424977d3bb56994ee14c06238628001f5943c10011d8ed9c22745a2732ddbd27421e0b1a512e05c1006d5d67c410a694d9edc28468b04c0614eeb (by decide +kernel)))) (s 131 (s 137 (k 6 7 11 0x8530c132238531f782a78a6c59283753c0093f59563aab32bff40ab02f96d26bf6d9a19ad6bc066355ecbd184162b3381c2797099980c46eccd6f6ce4b98970be0e259652acec3c54a7bcd68f55a8c87b04d3dd98b29aa4ac2998e734a9c7bcc05365aa66eecc47e3 (by decide +kernel)) (s 89 (k 6 5 7 0x1050194d32d91e69981c5d6d7a152a71403767ebea3ce0e0c9c9295301893 (by decide +kernel)) (s 73 (k 6 7 11 0x59b139ebcc00c14065306c03630b9c99c0e5943824cf43c0deac6694ae29f8cd54f9ae8a9cb3d984498f3bd64b62548769c81da86df38065d3fcef5b53dc8005eac69ced989306bfef7826018f7260080116d902b608cd6c7e0a949cc16a5e8a8b6cd3b88debb1bb3 (by decide +kernel)) (k 6 8 14 0x4e436c52876a546a7a344bc581af5a8cf315c285b5d9d8ff357b11e448d5bcdf3853952a40766238cb647bbb38581a240ac4bac8224e165957a51b1e87b807662361a8a24ce685fdb44604eccd5dba9c16a2bb311bd7632dad90bc4ba1b9903caa578e299d16da39a9a953b1bb351d8ed39f29a8209b362e298240e99022a60981bb36cc0d6241ed989361be71215115ef51b0d4533f0b8536f0b7bad989381d8e544bc1f29e293e2ce0196ce00a9c0767435b2ecc36f8ed988f18acae14048303f3c5361a1483f9d88164b99fc304b2c93b6624c13f90054dd998c8b (by decide +kernel))))) (s 127 (s 96 (k 6 7 11 0x4a5ea72cdd009781a1e0bde25fc63912e8ac705b75953d75fb45638e44975a2b1fd6897badeb3563dd2298c3f6d4f1fae9cba627c9ad619f754dd70b41bacc685dafdf4b27f6d7a3180c32c749bf5dd2c331a57e3a1a65a84dd3b85e0a4d8a6c5ce672f37fb80b1db0c4681defbac06e176af4a60064cfc623 (by decide +kernel)) (s 108 (k 6 8 12 0x292a152a725d0a70c980fdb53b5e542c029e13e731d0c999ab50d7499a90ea8dad29cf2093762fafab4e7b942c74f9212600338a175695c2a0b2c5a11d6c3049e7abe5e5262b3619e7c7d75e359aa1217ccc90933c9d659facd51bfd2d3de035182d28c8c3cf5ff598c8b04b3497a4273901f8d736932c49dd78ea48bbac6d5064cc06a7d322c7e54f53d401eb2ca1f8b9d340248f3654601933f1d64948b252aedb5ebb1dccd5a5aa0c012f56ca4a4586ec99b1623 (by decide +kernel)) (k 6 8 12 0x1d489e92f304b6c23c99396eec3d2d52624b4caa499bd5d78850f2d7eb119ad53cc83cf59ca0d0b2af1adb41f25df14e1396e00a9d6dfabeed400f91029fafab7af299650bce4c00d0b39ae4bda8326e192ad26a1db375b2a1cab42df30a6c104cdebeb126d5b2d053373b5be030f86bacd3267190bcab5488fa13734ade5585ec471a17b110f84c5fd68b633f426e448cd970968ab42ceb (by decide +kernel)))) (k 6 8 14 0x2e572033a5535b944a602f3fceb6d56237ca7770f9b9dde4c0d69301a45d6dda7adf300694ae01c623b52bc14a9c74325a3aa832cc4761afca78583abd9366a3d52250554ae711ee48f018a6c6ccdf2ecc96bb70a6b3542afd7aa64c476675b17b90a3e4c51dab03a17cae56043de1b7d863351e09ec4ac2d8bdd9160bb913f9169ced9825d6ad1b8f569ca6e2d1e999ce558f4c473925d59f95a0f4ccdabbacd2629683574acdde895ea414a85db7a19655893 (by decide +kernel)))))) (s 97 (s 133 (k 6 8 12 0x15a54c943c863946010a8941ba1f0421c53c1b84295a6e48457066f9dca9cc6c98ae437ce5e1bba1a1614e58cab932f3c53b1ba6528cf06a8714f73040a01355b3a17d617eacb48f1ac06e1ff588d8af0437e108c525de7bb0d1be2ba1bb36492f1709525ca1655e64c9aac6c92223b521f430daf589302e7340b85991fe6ab2c96409e128e28a62b438bc0537caabd689548c46be50b82a1bb7966c9f3be5e993d7d0dd988c7239da65786dbe7dfea7c42e86e943d529df0b1bdeb127c3 (by decide +kernel)) (s 137 (k 6 8 12 0xc695771f825e806dca006347f19ef6db3127035c6a8127b4cc9c0dd3c0e0f70499977ad961387da74f21296ac06ecef309729e5b36af0933c8b0a7d9aae4703e0d607c33c09e9c1022930da6732f6c6aeb90a193960cc4982d33f1e3dab45d12571f7a9ee4c6ae14c461cfa6bd0c81119b7500b391151b8249f791117a3ccd21003366ecc178fc5af42f16bc4681732e4b5024c86e3edd18d5c4614fcb (by decide +kernel)) (s 149 (k 6 8 14 0x2b3a7957e682132790ac88eb38b0482ccb7678b142b4ab80c15b80b04d1e17594189776003126d5aa91ff57974ad5f702624de6b91b34f2db89733e093a56af41526422c6b01c4d748138285a7c01e260957b98fef5202bb827cc6b1185311b27a88be15af0182c1ea1320014d9a205e0b427e714d96c90de646488d94c8c911e9c09c299793824792464a4e64c11e08c6b8ac29a2140db15864a8d780d3247b399e89b342050a724fcc49f96b912e2b552c1200f210ecf1227e1f7942e2982dbc8901ee7f4cef224d4d1586c85600c47e414ce6c176a0a228573e7e34458fe46085713e2982d65aac11f97dcc768ed1da65bb31ce1088a60827dc49a2831591e48cbf968a8bbcc7b80118531ac26bb28e1b46b848961b7efccb6d12d099920036a22c36f9664d47c3 (by decide +kernel)) (k 6 8 11 0xaabc42702d142fea8ddaf01d24107b9b9743064b524714993a98580366237668a66103f0b5a6af120b0a1303c098599624e320c74c5625c1682da66cb44f0391664fb2240232508c94a45f05c8c2c869f75ae529344915f8900311853bca1f24190e623649fb9970a395134ca6a2206b7e714c1569c549d0424b31a473228dd98640eb5141c05dbb24c8b587764c8c4614fcb (by decide +kernel))))) (s 137 (s 85 (s 115 (k 6 8 14 0x3481dbba357ad3a4a3081334a76fcbd48cb51d72d57a3467290c4984d65d2126aba58a937666ce935b78b4613409908af0911ba3c4ed8ff8fb27298a26d127a0099d725a4d927d18d3be38ccc17672ad64b62f0204d34fb33a0183ede3874616b959efa3566990263f5f2ab0eb810f3a12b5af12dc521deccf8bb1d98d55bf7916291612adf3cc7f69cc3315ddc7ff3932e6961eccc6990eb3499731ab34ca6448acc99b530a69905ad5e2c73ad18a60b62b8b0f7d3956a0ae845ab78b0eb95bbd14ec776cd86bd6a3 (by decide +kernel)) (k 6 7 11 0x81b09cc9063e29b6dd659fd2b80767c5ce63915d8f51acdc3cef0a04db0aa00abd2e792233952737678355761e7cba4d4aecb05c9675a4d93e29d6d052b07f905fe5e6933fee018b79b8779a4cd29853653af5583b264a582d34c53367036ab120047f578aec9bacd03f0669ecb1452c77c5853b1873 (by decide +kernel))) (k 6 7 11 0x1b7bbe24a14d461b4d4880eecf20ae6355ee0254783ce14b1cd6c34c9034c8f5acd63e2bfaa5735a1bb381d24c1df8790d6532ef5929df0342d161800f077660ed7538939acab81b0347f6194bec457e2f76f1624cf125a81306e6b36ab8f4aec61ce26bb753d36c57366e936e095a497ead78fe95aa266ecc0bf2dcb (by decide +kernel))) (s 133 (s 89 (k 6 8 15 0x3ce17de77de5ef9481c8f0c712b53966c4e40635b167933d29d38a4301a1714f150f1c8aee97a457c2d32add4b866b91e96af6ae94d2ac21cad56ef4ccb42d13a71a946acd28a1f1cc72f599783126cb615ebb2e3950734bba542b177cc72f582f1f04a515b2d82767bfc82b5e0b55a8ee990f44e43d7ae16f5211a4845721da708b1aea688d2af5dd28b955b2c89ff990d2ee9424c002c5e4705b55a53c1c2b0dc9d90fc95399a9ae13be6c37abf54be2b0806ca40e6d5643d348aed2b42e86eccd5826d9233a55cd32cebc3e54e8153c53950014d8b7533d2af27dc800e2bc2ca40e7cc29ba4051c1864a475a17493bcd72fea20c3bba2c15982707c94aa3ca51339712a8645a8c06ece6b (by decide +kernel)) (k 6 8 14 0x6d3390e1ac4852d992dd0e6cd6c9b1d8161b6b214b672be7c570a6330db6cc64f3e203dd315dd874e92014e6b22e5436b1f397e63592539d0d85b6e082a3951ad8b8a679000a8ef73df4196836cf06ece570126d989322d929cc1b25397e0d6c368020bb37ad470bec1a06866b4d6ab31ab185322fcb118a640215c6f7ad92f7c811c2dcfc4877a2b7785d1c5389b7f8d6d8e9a636cde946cba79e649a64e8431ac29d8ce68edecca6c76035380d53b1617572ca50dea3470be70266a6583b1c5394e9c1d2dd9e2a2e79e5d80922cc6038542b1e36706dbeed8a6a663f2c29cd6c3 (by decide +kernel))) (k 6 6 11 0x163e2b8e4c82003b381a041264a881e2ba8e068900bcdaa01681664e6b5c8872aad0a27fe70bf5aab949f43249249365b4adb6ff1af82c06edd726487e0127c3 (by decide +kernel)))))))))) (s 96 (s 101 (s 83 (k 6 8 12 0x18a9b4469b449da59bbd0800d08160e81db81e0b3901d24abb53056e2538e7217d8fc78346af7a8af6ac43ee2049ce44b8662b9ae166bfc3526e830ada98f1324dd868f1eb01da497e8726e9350ec083d763f1cae1f1c3ae8a979d5566a8342f860b77bda4e84805ba51bb1079c3757a1d0900f9c8315d898f387eced3c5d36fb7761d71912607c2692ebecceb47d9f5d82566be3e82be1b53e1a240505a483b33aeb277893eb7bc8f3215f7c2508eb862bf8c24af8743d48ad03892d385ef3938ad038f02ad5f9a2967cc84c167c311913 (by decide +kernel)) (s 95 (k 6 8 12 0x534a393a681174b34b0d41d64e9f84ac2b1af0f9f289274e9554e9da50675b9350163b53274f1b90ed723ac16da50eecf1e3c75a81a74faf9403f2d2b61aa85eab70634b58aa2b5c19248b037fee4941e8fc79b74f9b62b4cc6dd1ad46d7e645c6486ce647158571363bc145fe901fa7cbe8d6987e5c23b6af4541e8f8643b489773c0d03eaaf2d58f2178f5f8f07cb40f24e5fe3b4e500c39c30c8fce2b40745d2d2b0f8b8ad603ce72bcc112679f490f46ea47c5a65ad699d1891d6baafcb4ca0a3eb3e77afd31ca58acf3f555a04563b6dee48debb1d8abdf29aad14f314d064cf8623 (by decide +kernel)) (s 71 (k 6 8 12 0x3945d981c488a17a2c146d018178a37f097a65320321dd61ce1239de6b49ea1d69901873157bdabce603652f41d0d0b51b693541a1624fead243c70a5e7dd1587b9d4c50066cd869900ec44221d17c3dcb651895a2516067dd2f0aeb8d9621deeccacd3a7f10469d3f0cd98e7abe9150e632959d674f16b5e74c3b49df1dc56019f55d26020dd37dccbbad4015c57a9f381dd69d78af96fb90d1e60206ecdd47325c191a85f8e36f11fba0c937e91ef1350baac15bd08ebd190fcb (by decide +kernel)) (s 103 (k 6 7 11 0x76c92e5a6a131222d3509892c9c0d0389309e2a1d8a2bbb0ebb1a47442bd4e51d593f2d86c3509a6a13127b7a5f6f84da6fb722c32d350baad8a11c0645f3372c936386baf0176f0324b13b1c62a3dc040d45fa5b77e556e3f2e66b6594b368a8ce06f8cac79a307cbc0703606c93ca71836dc56d672bf189069f330cf91769964b5db8920e0b469f0cad3699783bb7d5f18d2ab56623 (by decide +kernel)) (k 6 8 12 0x148d7220234d480226088dcbe2b2219311b4dc579b2873a5320efc0c9a678e55e251b28ea6965d1a53af86c3f2df30735e5bbcd8ed366bbaa30cb7988d3255c8c16b2c968a8b25a57cb4f259b33e324dc86c34b3e95aac5769a4cf1a2d5e8b040087159934582c3c3307ad601540782115c8c461cc722dd198405a44b4f8d2b47cb3533d1845c982b5f987f2d7efe4d86f348b8fe49a1ccc99a8f2c7f03118ed46f1455f0c2b (by decide +kernel)))))) (s 109 (s 91 (s 79 (k 6 7 12 0x14d50316f4215127859942e4813e4817222d6d348fc2d4988d5ef27c583a20a17caf0685d2ad7472a8707472b0604c131b6465f43038a8ad0d062b474a64444cd2d9c195e1714db315f570b6cb85e779d516607f2aadb2e30173d4e2c1e29e1117e3 (by decide +kernel)) (k 6 8 14 0x1dbaa04e52005c8b34813cbbcf37a6649cbc0bd8e29dedb005cd50b0b73c28583a55bc8ab334e9844d49ce5fbe291e693491765e69b0d21c74adabc7aec6e3358ae29c2eab07e3c4ad615644991f6905bcaa402e249cf8d2b456ac8b4582e50114dcba6759ace5ed5da5489590ac9b2d2a44ae9984d4bc8fa6e15b94d381ce6a84e497242db38093a3f1a2f4811aae2b81329a8ddcf0049f28ffe980903c108f960f74b37360fea600dcfa1de6146624c89c8f548685789121b724f812110864582d749704bf87e68bc942f045b8c5285eebc895a47b8c540e2409be9caf0ba191372c0b (by decide +kernel))) (s 79 (s 121 (k 6 7 11 0x163b2f0c540b85b97f64ef22e134ea9d694c19ce50e334cb5e62903ef9ad66366b966f5532d79a0d559bdc3950c3245816aa694ac3bf8f0b44fa439e2871ebc5e381e478b647495e11f18a47d2cac066a474a783454480f0a8b452bade05fb41acda294f0645c53 (by decide +kernel)) (s 131 (k 6 7 11 0x16d4a037ecb3334d1f610687d267b97794a53e582c39ca8b0c6b0e2755e355bca05e46ab4efd192d0e0100be502f090e60cd6bc1ea5fe7eca5f0325b0009e18785f641b9ae51d73521a0fb2a5fc98bfdd299580d66d2f13015b70bd5ac5c82533523c137cb57b2a484dda60ca1a0c09aad66cbfa3f9d66d9d907341b97f648bb169239712bf1c53 (by decide +kernel)) (s 126 (k 6 6 11 0x3178e05e322dd2a0839c6754099b208cb05b7fc1e946ae70bec7e3d502ed3c12f81c647f4f7924a0ee0d9e8b8a6e35cf44c3 (by decide +kernel)) (s 108 (k 6 7 10 0x11abdeff0116ac856801fcf81d8f7b88ba7bfddff74f1b6abdfe01ad2c745826abdfff4f47e304553bd496de7ba535ac39ce6841e8877dce328b19b25e8e7343d2f5410bcbc079b64f79c63d639a1a0dc6cf28f2b410b5a7c3 (by decide +kernel)) (k 6 8 14 0xe543c9d5bb1f8ecac1c6b4149d7355610cd50ec4d78293aec0eb81e26cee7f1b639cfe5f07542e4f0e4b13cb6154e8b41b4573647893bd2988ddc91ea9f96834ef82c39a25d6cb723668f2a9ab541b9d655e5aad82d56f882e55278f2f19dfec66cdfeb57d1e69027e58a8cdf2c67c3ee6ea05c19aca6c0ca6c1d72a403a3e5f92a4c09b8fcbbcca817f2c67c33497316dbaf00b34a93e1aa3b5798130e73cf470f9e478728eb44fd6893be142fb21cd49aada2f2951601039e53cc78ab60f71a2358bbd71fdf974be5d543b95645ab48270de98b33ac7faab4abecd0262cc55c7975599629700a453dc39816335b33cc7ff4b93f32ee3cf31abdfcfa2d59b0d6b (by decide +kernel)))))) (s 95 (k 6 8 12 0x3b6ab77a38d2195624a8cf7aeb9a4ab3cac268b7c1ba7f2c8645a0d2cc873a0ed1da3fb22c52678cde0c356b19b85e56acd86c802eadeab11da71bab2a9a816e131361b878ed55cad4876c1741f0c560a282ae79e604ccb14e2549f88caf79031b34966527816659d3a1732184d5bc26e1757d65c77186f1dc61f8cce9a56158a85e46e2b55b2817f0408b85a5c8748cf8a729c2c4a08a7e12b0af078945f944e0e9cd567db9d7c4a5f35f731ff9a406c1046a0d2f8a66b65f52f0c53c2d142eb26a179041d64e9f8f06c3 (by decide +kernel)) (k 6 8 14 0x9b4721a2364e24c9204c4759655678e0d86b9c26a5737ac947d2864e2bc82266b83c1b8376a2e0ec1f3722c26a32a34640397e67e909ab5bad7261664e4113166230e73990c1c6c9f80b186a5f27c6e454ccab55af9e1a2466f1d06442cc47e5d287296462c6cb4d91d3373c168022f454ddb3828a9bdd6c39af76912cb76fa70f93c8991629e5b59cbe864444ec9e0dacb175221704b500c89d3369b4dda6c8c1a6efc9af148bb8d1b9ad44006d34ebc1b0d56f670f59a04fbbb8d66a0c188c0b (by decide +kernel))))) (s 125 (s 95 (k 6 8 12 0x2254bc51068def199e95e9144dbe4a7a6d3beaa2804ccb4ce37561d333956e37ce8952f14ab56b15f3e17896dabddd80349ba40b9723c714f2ba55262d32c1563b32f01ac465c537a63b5c69d332c4da7280714eab31a3fb023311a2773e582f9e8af7f0ec689c823e37e7eccd4a6ed36592fa5a2c4e99829a4862cd18bfce8bdcc7f72942a562100278f92c6c3c32a0936252fd56f7e23a389a478cfd73ad064abdc07e5e27cbc5250ed61b59803f3d2fc635a2a285e457bf876443b1be77bc466306c3 (by decide +kernel)) (s 107 (k 6 7 11 0x1935dc807be99b0d945b9170eeea35ba699b963b75237c5450f9c4d74d96e5ba62f8a5d759d248322bb0d7af6fb326c370f23de8794cb9765af3227691dac93e645b922dfe61f59acd84dacfd33ac80627a644e06e974e17edb84c4eb287018d7890183acdf30b84dc3dc7334fb8f33c9261e4cd4ac2d89ba62bb0dc2c0644d8663 (by decide +kernel)) (k 6 8 13 0x236b4de66ab4c9c8e12b782b720eef089b0e3354f4d4b8cbde98cc58d922d13cab59102dc2efa2e5e95d56caa473bd332663a5362b29919b5a679d14955bd186c771ee858ccc70360fc715b14c270c1ccf9485da518031acab81a3df08d34068dda6c9c0f992065e40f32a614cf2d869915e434c914fbc8c18b64e1cce9c96d9426222e1f53a517873c7cb3262a2c7e0e4070f045321b668ff4c4b4ee48783f2d4e9fce1cd2b0cee72f4ac724792c1e38b4062c7e69796c31ad9640e7ce49b81ae932456397678ccaab4c9948d93e0f1e172943dd8e9449938acc8d7878c79c0d1ee37b25f9d6449e306c384e8d6e6c849f07ba1225800c524369a405bb137e60347bd2e9f5b479c4cbd284301e0e2998eeb (by decide +kernel)))) (s 121 (s 85 (k 6 8 17 0x265cf8afd416eeaeaeceab2221d22cafc3b0c9b7313012b7ac0e134f3fcdd69f00992da00c81c577198d751661c16fd38d15ebb2734fc6bf04fbda0772db224f584d127bf074cd5341d5782df06eabc74b1e2bf81e6e7824b98e25bd7c331b9b45bd0f32ddd29da4dbaa8500467f5da8b731a17fd624d132ee946e13406a787a97164f2bb5218b315a6ca58bdcbcc8cfecb8977c95a746da074663cdeb8a7232499d36b320b0531147803862590d21a3ff83d282b162ae1e0ad63c4a12c3992d20880c4f49af5c2369300e6a740ade825e1723bacd5b2ecdef71aa2ce692b528d8656a4316e635c09391ba72f8aea461b4a3cd19991aa6608cbc821c57555a32c2b0e61368e47af709a47c0d956f0ee4b44917a91c664f5263406249198fcb (by decide +kernel)) (s 77 (s 103 (k 6 8 15 0x3577341d9eb84ec61c0d8a7b93e7b97a1082dc9f322d09825d8e26813ccf670b65c2bb22ab85c602b568387cf13ddd29a66022c4e16c8c379c53a1d2fb22baa717e67b2d36a882ae30e4d71d98258be24b9c53a1e13ecc13045b75e85f16bc2a5218962714f26b0dafda315e8703a6619aaea3b2cbbc4d283f727cf0b27eba4c64229916036ce17f4c0626d942c1242948573451ae694c56830f16973149f301893 (by decide +kernel)) (k 6 8 15 0x60e47ca6cfa029a164e69dbf752bcf57570977b12e011f19b7c27a9229320754a17dcba6e2cb49aa4e512d32f4bcd16917e06c1c0a44f603cd86f845b03c274331a65523ce12513c076584dc2e27f0df0f4c35e52d77d03b3c0f3a1f0f94120305d989354c3a678ae757b57833f4ac064ac36d82dcc78f32d9be63c76784e872349b74c1ea2c56f3e6793498f4074212c1baec340f43818e4125b4cf4301c8e99c642691e84f528495a0d0ef2048562a99ea69ba8f53470618d48eb09b14679024c54389972fb98af0a8ce47ea9b4f9897eb030cb0e99e2c9d4929be5eeb3c4b74c57bdd67b0e29d586e4ee8f033180e6b (by decide +kernel))) (s 97 (k 6 7 13 0x125b1599e6f1499c1fa0e6ab52b12eb2078ed91aa4d42bf2f48013c8b0e68a008fc19531514b5e1dcc985e295ef2092d461a45993318a4934cc0e0e3ff8f4c557678449a6f23fadd224d9493c375a24e825625bd6434082f74ba40739a67204b2482d7ae9bb0d29af5d0ca6e029a85b9c26078af4322cc703 (by decide +kernel)) (k 6 8 15 0x7699c481699f0654d5b8049ef1da0b4836978940f54ced5f54cfe59935184dc1140901c57c2cbeb384cce0b58680e9b89e135492ff209a49fdce1624ec6ccdca6274a95c5701c2f9e64cc6f59a89f59a3a5f59cbc1959a180cc7039ad56a1785d285ca999380d99aec689fcb05ca00bbe742ad14c2bacc6439f2e0ca9926cf1975237186a17034c9dea901c573e30d4a79b6902558ae86943af9699593e59199bd007039acc739aceb305668ef5ce40f74e066a40d4121dd34517acc9d932db02683bf02c1451ef65c7f15026b1457c21ffa67c5937acc99e52f9ca939a6e0f018ae748594dc0097ae06d1ce90b1e72a1facc776c34ea73c93e457a1b72c80320d8270984d20498a6f370b248ffceb3270331a8c8b (by decide +kernel))))) (s 97 (s 133 (k 6 7 11 0xdc889065cab152f60a381a9509f10f127f4358ac50f189c920c48225e85896c961b4c238de244b4722c0e85aa4c21f47c024c0b54ba48b5a031868dec3f691f15cc74303e299d284b2325caa630c0eece6b (by decide +kernel)) (s 85 (k 6 7 12 0x21a2c33c0d003c12f8f8ad18dbe613548111f3924dd4466a9aac07598bc58cb87c178a0d823235f1c56164ceb317f835c0fbde03c1856ab8155ebada030f056b26e54c798732daab42b152ae2cfcb (by decide +kernel)) (s 149 (k 6 8 12 0x20e9fce95aa99e8a95a2b511e64c2b21a0c560e178cc6abf7e2449ea52b3532357c495352475e784ac8b248d5b316dcfc7774cc06258774593c0e8a7dc49b0d07c695b8d158a0efe99b0da198de6d051c3047c81bf7b131e3a52972ede47146ad7f8e280312f871b412c41be462ac389ac364604c8691c283bea48e37ea547238ac8691d2a2ba3158295e33204c8a06f61f0fcb (by decide +kernel)) (k 6 8 14 0xb30ebf825a071260b4a981fb90ca50dec34c78384b28f12b12d5255d9f036cf2591ba932cf855ee2cc4b6a7c35498d1812be27ce0b53a74ad11203a57c4cf879f354d9e02417536afd3a566a0d961e7dd28c60ea52fe189629123ee0f84ac2b5e6d4cd468d6af8a12e9265158798d336799e780c102d8ac6b6a6495a94c5416a90191654c39a2d0e3e62b4cdb716e5527650a0e6bcd92a24e8ade6a158732a7e5997 (by decide +kernel))))) (s 85 (k 6 8 14 0xb1ff4058f31a67e8fc76f674512f864aeddc7aaeb62f1267912c55192e0dd9c0d868b7049b926d9a28026efcc4bf5001360b35255262587e25c4145309a2b8cf55f05c9e8c99f6549e0cba670bc1d9679d000f34cee6f30c0aefb207b03cc192c9c5769f2de60aecd324aaece3983718161cd8681ed5445727e04b493007a1d2d51a4d3bce69f00a0429e8adcc65592ab734f05195f2381f6db6e692acd74ef5ba8b36506ab65aa7ee6903bd60d5ef4697e607b5e70afc7a61d8d3293459db7c4c08ef998ae16ab2ae476ad5e796a4cc39d2ade47bf3bba35781c104b36ecc99816134e864135947f645b64489932e77ad795da4c948f4e569ae333ae99f064ccaab31b8fcb (by decide +kernel)) (k 6 8 14 0x524d6eb98cc98939930641e4e86c00f58d6a97498eb2ec33e564b4cc0e0f571be0689759d0c4ec31a57c9ca5381ccfe5cd70aedd174c9f0b85c8ac7688dea2eba0d0b54d307f2235f2546ecc07598bd09d86049f2c500f29523bd2803b394a9f9528f9c36798d8699c8b03a1735b97034c99de9c1e40f214f4ddd26a75cb8077660b16638184d506734c5e67b2d124dccb9536533af784b0d3233c57234c8549ed78664deb5cd57039a669a9ecb82a7a662b4cd4f0daae6ba586e3391f04ac2be5c556ea00f14e13947517f061b54a7019d3d5be250bbc2f4eab29499a55b9966315e0c35a9869b3c26134e9140ae9512679f342c569a5499a54f734d99d3018d703f2cab (by decide +kernel)))))))) (s 108 (s 101 (s 119 (k 6 7 11 0x21bee7781e6b2792dd4ade83a4c1675d0c32402fa2f945bb968b97aaa0e119a39905e8702ceb1aed2f4350ae182cacd7c76943c30415b95aa1ceb6a02ec6aab455d5499f3795a69eca1096a0c0fcafd9d8c6691176f3369bc11b903262cd55bbf576543f8824678c52d70822185623 (by decide +kernel)) (s 127 (s 78 (k 6 7 11 0xea21768165e74a4db75639739f3ce449f5c2c588c06c11d76ee8a8306c3b1da4efa4b4dfafab84f5f09d6431acc6966fbe92759250e77b0cb3632ca3057eb2100461582d555522eccfebbbdeb9b0727790c4b (by decide +kernel)) (k 6 8 14 0x294a769bd5c2d56db50adb9ad62aae4b7eb22675b4d53895242b92cb209112f518a46f219aa3f58972b5dd4f0fd756379afd09663446d582828570a37842b12e93d5090c6b3ae93d7f6d218de592025925520573b351aa1b0e7247a8cb2334ef21856bb69241aba4b1d88147588d5998d03a529e48c6f570b0b25d56c92c8967961883af09d8ee17aaabcf2b97b5eb9ead8b85ea69b97c275d19aa706d580c121e9b353e644baa95cbcd8d59e7abfacb22a45da693303d3383018a72f63d69fa7affadd576b111119e02cfd6b34ab6833ae724ca0779a7c7e9fad46f534d6af969172ac7580c1626bed68293363ceb4190ea36598490e483242aba4df72485ef44609f49c0c3419173ad6b (by decide +kernel))) (s 95 (k 6 6 7 0x22b12f7c58f71c4dbbc568565961e28a8cc4745ce4686953dd0968a67fd71a0560ce4cff1ce5d8c467a0d8783 (by decide +kernel)) (s 103 (k 6 8 14 0x2cb2d523546415ccd93fa9cb048ea3a86bfad7207126c9500dd327ab92fa795c6405e7799175b46f61091c4b47b2838af158f8bbc12dc6c964fd7b3df0d12e0bc513f150ec3f4f50d6b59d79923c172f96b0cf2bc7e7ca6963c46e31a799ba05a55b4dfa5afd2d9b4d4075891146ec401896b9320709c0d19fff781b5ce06a0ceb5db65fdbe56c3348d75382d2ac8bc1ae54f25d4792ac9315408f23b500f148f2a3c8d675da5cfd3d72a3652ad94eb127b934c56f966f57be639b9c0316ca018824c4703 (by decide +kernel)) (k 6 7 10 0x521f4dc22f817689723c440d16a9dab9ab71fb88da6e0c4b46af72067294c8b88d5467ee1a822c996467e5946cf74334fde8c8486232c9a5ef11d9395b5ff6a60c4b91d2b5287a5b9f64ef8ca13004381abdeb6c8e0613eb45b6b6b8a736757d7137efc5439d64312c6b (by decide +kernel)))))) (s 109 (s 91 (s 79 (k 6 7 11 0x2332711a234bb9560f93d63b647caf7f8122108d620151b7ca53a1c0f136589e6e4543c4913d72089ca6958f6aceab6b1e04f1c963fc00c1acfd80c82c595b568b752ac597321dd46cd384c541367b03c9011542c88a4c80240e0962f2f35a4790dab1487e2075a5341b293278991ad783 (by decide +kernel)) (k 6 8 16 0x1e409b4f0478a79875aa91ed5a2e0cf2048ee791480e0983893ac89f2a203c1b4dc001f84780dc159f7e5560d2b1647b5643ba8dfed73ce87207026160aaf098a799843c9b723dab21e92492e3e6755a531da8dc6d087449b8c84aaef3ccaa11ad78935c1b6712e301b8321fd46c87a94d688fe49b0ab86cf3be0ee5d7ea67c9802944040cabecb92247b940e860d5e7447e2446e3e5cc8e56f219178302c73858092c5b5f0b8c0179d74ae955b82d623a65ddcee5c2c7bf7c4e270b71e0aaec75b5cec7c38ae7882260369a17e0c145c8eb44055604c3217b5e09e7c4720781c557ab8089a5384b9791155ad723 (by decide +kernel))) (s 79 (k 6 8 15 0x8955a51fb3fb2b477870b363d1837796764bd8fd68c8eb2181426405072ad0b55b04e336503940bf0e9277f2ab3b1fd907382c143bdd7538dc409c371aca51ba2ec65585c674fc4903acd6911de47e183d4f356f0ef20eb02c899ab5f4a6a45e31497721dd7d40350997d8d01d2f9792a2f4b654a48a3c0251560a0f2f0c9f0ad3c9d8edf34ddf34de87450d9683685158ed59e304e4f932f01e2569d8d41e1311a55eabd8d6e2d32da835adc6c941740235079332e52b487eada04342f9260f48b06644d299d6134e802afacf932b152e62ac4f94d72b3243f7395e4f72079a90efc1730aec783 (by decide +kernel)) (k 6 8 14 0x154f845e48cfccbe60ba6796b9d2440875917f2c4c9fca44f8775734ab0adc6c9e779ad3bc8bb8c10c9d7838c8022fa7f53962aadc47bb7548f10acd94811f832ac0b55be052c329c69d32a44f56e7d2b57694acd369a4f731fd8a42bb98cdf2acccb42f1357e24b2459d3b83fb8ce26a90425c3a665e3305abcb280172b4a3560ae70573f7302faa07f13951d332d59e17c9cbd89735e9fb72b3a1970d5fc9cadaf8508b865da4b895856ca5cf230f0763 (by decide +kernel)))) (s 97 (s 125 (k 6 7 12 0x2d66b1685ec0a8d42f6085b2bdec7c1d8e1254b92a71afc21a16f36ef3f774813157e10c8980d06f8830a8d9813ea57c63921be481ad2095dabb6e937e83e6a36acc2302e603c198df294d962e001c1a110c72c0ce958901be7c1f578a44892af913c0432e6e9ea2c90df385e032c6b (by decide +kernel)) (s 121 (k 6 7 11 0xa692f002651bcc4d7090212cc98a4768df82432593bcecf62a09157ec198cc995324d01bc19043699d922ebf60c1620e52916a019174331c0cd47ffc745a5902699e00b5085cd664305a030635a2686a40024bba662a6a37993bbd96478b94ae03c18978a5c4bc480010278b8ad5a5703e0c570e27914044cf327f598debb9b893198db1af799096624623 (by decide +kernel)) (k 6 8 15 0x192a0cbc9e16cb114942503454c143e086fdcd5012286f91bd70953d9e1217f84901bca312d324b77fb1891372591833c3047c835516305b0bf5897b4cc98ae1e23856542502592a1ea126e8d51896d4c53e41211d960b671498f92ca6cfefc3c4b5523d64098d68a8dc080b5197219a91e25f5a8debe1c2f9c968f540742cb2978d62a39eaa391ea32cd0fbc6be1e64c8af91878a4ce548588d02228d5603120d605c0c133e1e2225b1cd2a66b868168b51918ecbdc9905e079a90441faa8d97305a658d689d703c7bccdb3e82168cd00cc70345dc9042ca9d577cf671212e644bfacd4bb8de6a6356ea92ef84c07736e6b0cc19fe7b3892b69700735bd783 (by decide +kernel)))) (s 89 (k 6 8 14 0x94967864ecfcc9012f59da3bb32a70ac792d36fd5b5f0f767035c8526346ab1cb560364bb7623ac9616ab01b8742a8dc2b52533ca043ccb127d3457eac9ef036af5188e06aa6a6c01810133d9ef58385070b8503b17ca6703a17039adb2672572f5681732c14cf02e01ce8d47d5bdad56f55a3546515c0f56a51ceca04c04166cdd2ca6781e299effeade0e0342cd3a7810d315a66cb9573daa564556e36da24a64cdabe9923c58201cbb98e06a34ce64845fa505c9c105eb06e36aa6942c7357e13ae7031afcb6565218decb0731ba70b058e8b (by decide +kernel)) (s 85 (k 6 8 13 0x62049bcb2e20016935c034583a00935827a80bf27aa67a90d9b6408ab5cf000b92cd3e706440f1498236af7182e20605a26400d7bec4871f96a395b596a14d1fa8ac71b559f3ccb52936e6aa4984f7e5d74cc1200e7d95be09d267a522b01ca9932ca3663b2f722ae31541be4c4680aacf9813e51604d23f2f930ac3bf2bdf65f127dccf167ca5d83b98d2ef90c2b91a640417df793bc0998fcb05c464cbbde07c22a5838ceb5481def7299aa44a71f289ee7afdd3354bdfc345282cecbd72351913 (by decide +kernel)) (s 125 (k 6 6 9 0x74f53a58ee90051bb3c13ee04c8bb4d01a7b1f06633531d40e1739ebcc60f1f3d56d968a7cb3ecb98c96cf0185b9763 (by decide +kernel)) (s 77 (s 133 (k 6 7 12 0x21375c948b04ea99e2487d3884f574315e3e4d22e3589fe1289b662cf18ac569a2b732c80a1c831a2b7116d5765e13a0c86345ba06b0483724659e1bd7e5e24bb99c0e7df12842b593d4c068a3cc9a45c0be8b2a380cb9a8dd20b1ea38522675cd6ca45c11aed7b8cd50044eb2071af4b64b5757ab037798355a8c0b (by decide +kernel)) (k 6 8 17 0x44f026320ce1227dbeecb555a00f5c240985d1fa01d0f95efa665901e7aaa573bfc9098901bd789fac2f090200d7bd0c6b8ce1741b07a173983fab349a5d971b42f67e27ef2ee2cd06a17b3d88ddef67fee789fabdde27e9eb01dd354950176f6793345bf4f5f0e6681d32aca8cec4a10d2e6436e0204e478a77ade2aa7019656f82463732c80027cbf5ebfe99000977026630e597358363f056b2ee64aab51901e960c247bdef666fd30197351b27ebef1abab02dd713c5dd569bd74cb18a64eb11adcd155c8d52757bd7aa65d3ecdee9191353aade9a24a2dbc674f12070b97751d9ed9476fd00d2fa945eec89816e3 (by decide +kernel))) (k 6 8 14 0x1cb1932617daba7a8b36844932654cd6a50ef35a044a1df4381966b3b3362b4a1d607825abb382329402ceb3260a658a84112875c0e6be564aa933c07795332e4b35897334ce0780a938770491dde246f7e6534d6a530689247f6d598cc9e668f993201f83248eec8698ca99a5f9e2cbc4d1adc6a508e3b80b1c91c13a027472ae8347767844a60cc703cca54640f75e9990d2cda6d6fecc0c86b50075942edcc1afd832c8006e98131afb3d9b4fe0026268e5cd6bc218d13bd1427ab482d00dd68076fe9a8dfd7c37ad47897bc934aa5cc9925eb319246f64f03064c8699f0e54f970e041bf96c9e9724b24ef4a0274364f96f5a8d53ca6332e0b5569973aca98160e9f89ca3e64b197bc6ba3f240faad7a5735e2679bf11bdeb71e5a8e06c3 (by decide +kernel))))))))) (s 90 (s 101 (s 114 (k 6 8 14 0x44d1be196421790e8f61820856230ee33594c9832ae17a255c3899c1b0ec60a44c3896ab4cf2a7216e8da6c7e1c118a95615cad1eea334cc03264739aab17c0219d31ad5568049e94482a83b5ea734c106373555a5a49e542ad3d49a7158021b0fcb75a75e0ff58a3789e4375f2c562a060d469900935802bc1adf9aa8004970df0ade0186bcf53cc13cafb70a619530e7b943957c1f2d07cb63fa56f820035a233fe1a4cc1ec6a70d9fe8625913dcdd295e96dfaab26b98bc030f7215f8d12226ea2407c1b8e975257d2b3720f4326a2ab6223fc24d47f7304d59a82a22e668046fa94da64c4f55b104b1debd31bb13e691d478bb42395615da485f701b5d8835c0c0b (by decide +kernel)) (s 120 (k 6 8 14 0x1191afa7438063b2aade06788dcb1651bff0e68c3f2c56b02a938ad15b0313e2d4630f862b64e3b456a0c33a701adec30e6158a7d5282bf5f24089d3e01fd8ed73d4fb8eb338fe4c4d3a0d6b61d8ed4cf3ef2715aa7b0f8e2b72fc4e9e2c3f2dd7c889be589f3589c3818d7791a325e62f44a25070b9eace15ae468cd130a372a71c89816b6182990e8c2332345a8dd0fe18d40d46e93a313d42b7c85f190bf727cfeb7adf2a7d5019090a42621f3004cd26b1046d9e0a7e0cd327e1f78afd60c89896035781c49bc3c0490043506342444d72c4dc88e06896a449cd66ec5ccc4ec4ed2f45212cab60b1c4ed344b5aed4aba1d6f0eeead4f55bfd509953f4a0267c359b2c0660e338089a6d62e150332c0b (by decide +kernel)) (s 132 (k 6 8 14 0x19233693033489d8586ca8c69b17492489fabc35a9fb763fa46b02d4b226591bc8ba9c96f5f20b2234874781f0d0b7cc1e6bbe595c84280a81f0ec32f51d2d2c481a2d36e37563df621931aed37b4b30300e99920d36f0aae123a87a4572306d3a64004375a7494d572c6e72a648be582a83d1b6418c7f05cf578ac88892220e69b0ed3d78f61bfb2e7ecb9ec9c5f5788c16bd8605f971b50e67c505ee59b6b379e3b4872749b6cb8c3dff3c8e64c6b74c5e65c56f1c980db39185e23051602804c82857cced9d70936ce017d88bd10be46e9119b469e8d070c9e1be11e2b8747e5b0f150e19ae6cb2440bdfcb639a50fccb6fa943f30a988c7696df499e17af3418d605873 (by decide +kernel)) (k 6 7 11 0xc960c942ed4c0f75b3ba99ecad4ea654a20c4605d24898d3549174489d4428d3cd538812c89c160a2791752d9307a264b909e44e722a44f87d5fd62946e55c742d126785ee48946e35a24f8ca34f4f2b836190d8bc66c9fd5019fa30ac46aa802fb5a3b0fd2c433c6b21b20abf304605873 (by decide +kernel))))) (s 121 (s 103 (k 6 7 12 0xecc14df4712725a929c3b8b2e4bad66705aec23aad85a1df79034a999381bbc81897c94a4de536b87c04c50320b326ab704643b82dc19932a73358f09b5cddbf67b2cde09e8b5cd70399b37f66b9d1ef82409b249a63e535cc92c55cf265c5ac6998c8bf576ee7c065d53409b92fd568ae076664ca9c66cbf2daff9931a6c3 (by decide +kernel)) (s 91 (k 6 8 15 0x3b5198ae7e248b1cde707725af312e4d49f4dd2e349481d78e472fab1db35e2f13d974c8a452a4e281998f12a5fb20cead32e58d664ef334baf4dcc62910d703bc82d936cd8643c7b2106b61de6051c19c040977946324c19321abc73d49ba44b6179d573e99cd784e0318d40e944e2b5cb5da87848604fa56723126d991aae5e2a44d305ea1a68dc572b81314965cb4db84b1c9412c6a47d78590d5bef365a2f7e2dcbe1235b97d588d73ec9873945cf1aa1c0cd5b29790c4b059cb1d79b261691cc621840f078b07805490dcf91bb3 (by decide +kernel)) (k 6 7 11 0xab5b20b40998c578e8909b75d2b997600df06b798c69aad9a237a5ea1be99658ada6e3b486d2f567ce6bd9311a64cbaed6a57e5e6798aa0bdca364357851b0663052513d9625dcd90242aa788c546855484734f0b15cbc544624a928d80c624e6b (by decide +kernel)))) (s 109 (s 91 (k 6 7 11 0x1d2e7a37c0879248f10aaa4d55e96de96abad31da2981833467aab5f54ce4922c19f56c59a51b89cc36d34b7373ca606e5d2704022c099a9802ea5e46f560b5781659027e7d9abc0fc1e2549694923dcaf3b4e6ba528703c2e134c73e40ed73e46b9d6b815b63bcd39e048d1981093 (by decide +kernel)) (s 131 (k 6 7 11 0x25259a708b0cbd3964c928678196d2da67b1d82f9732df22129816cb00cf6086ab702d8729b232f202f152aca68704683653d4a4da6037cba969e12c4a25206664c7255233192e0fecf63d980b65db3d8f31953f2e4a5cc0b151c8728b460c3390d2ee059297752b1b0d6b (by decide +kernel)) (k 6 8 13 0x3a94d72d56a53e8c6f90546ec006593a39e2a2330c097eba2dd6ce04d4b15a2b4f9f52267a93a889942b616365b59e637e195689529165699677c8e34ab32cc685b295f6348e67b0b1cad56ec73231b8d71a942ccaf29ae5c664e2346e534a6b963b438230a15e1e7ea8124e2ccc66592aded970b43fb95b4a2ccceacd86a594db1a2dcc66792b0e4b1266b8dcaf09a1cef6e9c4ed92ae6b8408a5f138dc2fb4e5665b8d21a45f563fd61d8d1257aafd604c1b67952257804d49b8da284f0fab3cc1753056f347556fac42962ad02665e8df38bc38198ed4a8d34de7bc9e7973ab311b2e6d5ae4a325cd58537b2537b9d0e06eb5892bf777198f1227b2ee756ec302f0b (by decide +kernel)))) (s 125 (k 6 7 12 0x4a9342b131ad76aadc699217a37325ad92c9d08ccc90b2acf27df0f6c9852dcf6ce5f552b519c4d0165f0b92c0239ac57eb9815fae610bc231af43389744bb333c954bf6d91a6332d0bc2c0558ff7168d6c976f536ab856535ad11fc3424e26eb7c439c0d1fd8d217eb94c2fd729b9e1d960d8763 (by decide +kernel)) (s 133 (k 6 8 13 0xdda2c3593e370ad4f65b4985ad0b1c823db81a75f198d62054b365432571da41ea7f4ecd3322812b8c49c0dd5066005b8aade3d86b6182d9388d46a905a2782db6192473cc526451b8d63e0698f06e352b937fe83264f5920ac7699e86f919e79e33a1be4acc768d6b582c5ea7893454f920bfd4e9eb04ed36a2bb11dd73272b33cae7595cf0634eccab02e1703b724925d9ee58bc2f16c116546c7a13a51ba1f85b2557af1bd19bb372dd22c654aee6ad2f8c5e1f4930ac15a618c1bb38ce33019d0b2ae6b (by decide +kernel)) (k 6 8 12 0x22c04ba9e2ac133278cb0c49a8d52c039c0d21ac3a1ab7aabb331aa70fecc160c39f640fdca6db2625992a62a0f7675b54a480f5b70f03e0b0e72915a07918939ac5681c9692813f006b58ad6024d323fadb8924ea3f2e1486b0cf2edcf224cc6a9e1aa54f05b830e607aad3c8b01698f0735d96236488ecc5e79d66d5ca8edc94c8aa2376ee3c1f8d760904ee35db816629367bd02d7a7067a608f073596d3390d72e2f0549aece320365126e34ceed5623732126f5a9e8933d690b1c957721c99eec7ac6bf2cab (by decide +kernel))))))) (s 114 (s 72 (s 101 (k 6 8 14 0x44af93bad90599cdeaf241961f2d3208fb6b9e8d17930c59873b495e405369d2c398d7ea39238777e7746a9921f97237ca36bf321faad462ff5d18ad204c7e745e03262331a47cae8217e66b95e53a1078c394844c21bf30e60913a50ac510fcb8706c3b1f6db2e271581b24898963983b73ab909593c0f2cb69120592416d4163c1a8c3293446f97cc56b910f98a7182951535afcb8570734e6d73422d644c15c4aa10a9ea89fc74a3dd4e44e54aba0f060b7164ba514ed305b2cae6558a6826d126a339bb4462b7ce0c7bbe6d6bd3ef4a090c9df339b5ffa0f94a6e311c0c0b (by decide +kernel)) (s 89 (k 6 7 13 0x2a6c50de60c90a994a62305a54ecfb4ed18ab837d2977052b897ae70b447833ced714a6709d7310a381d0da480f0e0aadc133e0c7397da406a381cd62b7788c3f059e8b8583d142c1cb9cad148eef24b1f679258a440c160f80a9817c30481db2a4d32a5c99eada55834a20704fcb (by decide +kernel)) (s 91 (k 6 7 12 0x526f245c34517afcaeb450512d53437a6ee8a0a25f530513c8613415d5a985e03c7834503f51cf91924a9191501b9605913151545a19acd7a609f06c94a90432262a3dd101f9608e6cb250388c1cd62a25c782b84c039fd9621181703 (by decide +kernel)) (k 6 8 16 0x1aae7c97a44b22e1922e34e7c0d4bbac1f4a6b447f18d23a17844df12398c1bae295a9ee5d1f63acd9f59b3da990d5493304bb8d6f5d6612b792c244b019332a6a9153af2b27da76464dd5936791bd7c3f244abd89aee0ffd1566c70c857b942fa318ed464635d17499aa4ab712c66fd0b29294e13231ae0709f221ad405d264f153af47c0218d6634c84731dcd04d8408bfa2ee8fd0b312c89dd68980e25681524d9e16eb6781379ab0b3d172ac74a26e1ce36e8655e30040b71a2dd2fcb52f46a5729ba5c966b7b325dce6ce6a928354bb1e0c8823 (by decide +kernel))))) (s 78 (s 101 (k 6 8 12 0x2e1c4fd491f4f1be568d157e58edc485d637ccd1246704b347cbd3e482b470680bc461cd36e1f0754c1fe95ac8b82d81dd6ab44fe936117fae4bacc1fd224c195605a317ad02c4da8f950863cc55ef23b171315adaf482fad1d1c5eaa47bf762d79a255d7badf890828add44016161ce268961dafcb268be5fe82cc8ea3546bf31ace6f574622a374ad56af72ae430ac56a2f13a98f056f9f0b5e08e8b8daa7b0f4ff08f1b54f82d008e102f0763 (by decide +kernel)) (k 6 8 13 0xb224c032a5ce6f37f222fd5b96335ca6b1da8a9f8b50b086bdcbde63c9c7b2c1967aba25f885babf7c2dcba2ec75916e9547a9e6ae3029f679aeb21dc26d8eac19260989c65982c3c0c0bf22208c66d462a70d8c8772a64cdb344891e2ada2d265ce568a46a58af1e1303051af2e09aadf2c5af7c01105f8705828d2dfe78292811162346b848f72e097058cd19a358cd318948c898cdb0335b9fa40b2db65aa6c0d2ad2a6a92e795d83f56b3391fd785dd66b67dd59e86b9eb34dd2f81cd60a545510e3c3d64bb8e6bb3170302cb287ead52db205b660b89177baf87ea898244a962bbf5e2133d44b6acf56e2d72e84e09b304c6bf2cab (by decide +kernel))) (s 126 (k 6 6 10 0x1cd73e6ac28454509ae304c0e6b50ab492e324c0c0b1183945de0e0782c1e6b2ad56aa40f63722302d130bc7cacabbad336775c3a8dd70e25de46986e447437337f10b2b02f6b (by decide +kernel)) (k 6 8 14 0xc964c16d3447e78ed10d96388d2caa6b1cd1e22c74a24236bb8d7072bdb309ebc89b96ab8752118163b512c20bca578e1c1bdab379af4205439f913355adc200444eeb21af488a892c855a99937af2bac41acdf39f2c0a074963ce5b26431ce7864588226a31db22146b1dac71a0e6a34458dd40e0344bc0d140848104195ac89e06487302f6b2ccdf2bd4c402f0f49527189d06e1e6f2ca941796558662bca145448d43262072a2cb54a87af8775a8d8ee2b779529685828b79a030fe79ce0eac4a429c92c72ae13613d5b9605913446946d8fc9445e25ab17b25800c3355d924ce283986586501c898ad560930c1817b5f13 (by decide +kernel))))) (s 84 (s 120 (s 101 (k 6 7 11 0x10d13fa8280d860a8cc5a49ac8c3f2c76a30af1ae133c4e75ec74a898a23ce9da6b28783c56568cc548983d64b86c3518aa9e4405294f63ee6142ce98e773f59b3e18960828d21ea94b052232b1206878a5a1b3dccb354a853dd64865d65136741b133a68944ab371b55ee54a1c3d323cd5b80d68c31acac0b (by decide +kernel)) (s 91 (k 6 7 11 0x10d710c53517b997e3dd6534554f15f2dc6237502d5c1e702326ea8a64f0f20a9dcde10921a439188c89924a99223d728abf2c55b8db7ce8cfb3e7c1ea8508fad928dc54c990c89c2d1005c0d13573e1fe30244ce75d0f2ab4d302a56855d3ac91e9475cc6e381b65a6b4d11a33918d3 (by decide +kernel)) (k 6 8 15 0x7c92f97c3a9741b87966ab58f2973aadd54664962765a932a52c473782cdee724f9e8bb1b64db9033d4857b25efa9ae119b24cb2bd4bf2c927358fb94a787118e700e5cb2488e06058265dabd65524ceb265da988b2d33194bd066a037aeb317a93926702e33598ad324c02c7f654c26f966aadc4f32e20944952d4ccb885e63b5ebe1e28795f1e1f6aa5a1227a96aa5c21dcc61684c3a2e930395b2ecd9e2344f87ac958f45820dc3b9281654e9303c1dd62b55b877bbca82fac89ee6a8dd3a3159b0e6b7514947c85d7a46325d3a33ceca85d8fb3672ac3c0b1a64aa5c682b842462582a2730a4e6beca973207c6634cb90cce4912eeb1532fa7b1db225b644690d0f99b278200d1666977c07a5b9605913 (by decide +kernel)))) (s 109 (k 6 8 12 0xe3705a4932cc4629aeea5cab8649a6ee58877a6ea5c47734ab9ae56d31cf55b81c6cd72df140ea4d867b55773b5b9fc2b371b83118167b658e37ab85ae35c9e32b3da74c8be5a07b2e8f96af329becf27b9ebd8f09b5cd12c7f5fe3576f02f2b566233543c1297554065ee52bc1017694af18576371aa5d96c967b2c5251fbbc3bc2ade0ad2518cf2e763d1fd46d8caf319ab03bc0220167961d9c1ea57e339b6df85081e0cc6ab35d28e7bda5c2a10d4a783f3cada1979ad31f564915b430bc0b3ccd74a51e06a3 (by decide +kernel)) (s 121 (k 6 6 9 0x6e7efebc4f156e05e257584d15138d4d3464d60b8d521df9faba2a5e8990239c8a66980d1982af0146a2b0591fd6a32dac7a51bd86d659fbed20752754b372c0b (by decide +kernel)) (k 6 8 16 0x254d44b6c88adb877afc65b6ef2525f188f0ea35c688d0a060592d21a671054f5c4d4265dcc16eb4de461732159a6cb34fe7eaa74a7e311b8f53a7752aca6c50ae5745495e15c8aa8695fab13b38724d09198f19cd6a617623162381cd673468e688d0b72addc6b0c55460cb04b51a457b44763caf8305ea2ca506406a996644a97ab1a4dabc0f8502ee623ca74bd7a1784880685f0f6b1552f3e1cce0983cd04e493192f9eeb9af725c8bed39797189d5e5735304b67b974bc44bfc823f1d8e8b25b3d11e60ab87371bb9e6bece0b3c0b11f66cf21a4b1495ccbd96d4d56ce034fc9f3d9ccbe0deb49b6783a5c899594c9d97832a76bd5dd4ebb2a57a3a2e9265eded4c98b293e4e926cd06a64a9e0c4775d24103e85130fa693703c47b5873 (by decide +kernel))))) (s 101 (k 6 8 13 0x16d8271caf95b24c724833408c39c6d6129d3e011877158027e18578b74bd23dcdbf1cab1add27443aed3aec3b6d1ee30057e344e094d1fc305d729d3f976b2961e9d0695e20dd051f29d3a1c39c664e8c15d1f97092db0933d1c8e1a2f0c188ec6d35a6e0d76c0d26f1f04011f4daae3a6d4db558e4691ce06bb60e93786832ac0b25ebd25929a4cb20783d4a2e138c9f303c89d27e8394bdd384e598590d42ea6f5f7387f52abd282cef59d3dc8f1ef21ac4fac4639d2ad09f5264d305c1bd619fa6158e473d4ed50aab11a3ccd9f0c4b (by decide +kernel)) (s 89 (k 6 7 11 0x2e692ee3888da63878e610b9599a3797128d7ebe1dd70d9f8166ff7409b55b9f3252e687c0c0b41a6b204e834c6a7b8e6b15738d7a496c9fd237f0debd4c0cd5c6a5b25e9c326e3f0342fcba482f1c46f96634db4cb3810af3316ff0b3e3c031e33159beb36311be798c09598d3 (by decide +kernel)) (s 97 (k 6 8 17 0xa1de681429858c66f2486358287744d8e692b3532fc78025928d3f26f84a5e378970e53f7baa1752fd58e9483d4ea58ea5e8c39c96eb6af5e0d34eb5141de5478f78d38704de6caca81772f2acccc9bd70953c74f1232f658d0d4461dcd6cee932e35ce4fbc2f7a5625f0d1227c0dd46a6a12a3a877b2fe8c66ac9ea763a2f0b25a145346a7c47cb1adb2943e2252b12c89b4df08ba5bd401009123af046c83359ca60691061fa8374ac79a2a5ef782b3735067b5f93e461d168b478281654ec783 (by decide +kernel)) (k 6 8 13 0x153045f548ba9339b27d658e45c4b4b15ae7357392e0ecb757a12e57ab23227e4eae7d59044e66c97b9c1e1013d5c1a3529aad61cb311cd60973d52397491372e067344605aad63a2459e2ab7808f9255f31c96d34cfa5b4d023e634d1c4cd61c75feefc020730b55b8372f5c5a858435a29291f878389ae350b86e5eed91a7dd29848aaf06b90a8bcec6a33ce830b25f2f8311d164a14acb63034c9c8e05d29c66bc72dba7a2c56fd5aab721985ad799a47bf8c23a162b7540989d2b0b1a763 (by decide +kernel))))))))))))

end OMA.MixedProgression1

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H1 :=
  OMA.MixedProgression1.closed_to_case OMA.MixedProgression1.closed_root
