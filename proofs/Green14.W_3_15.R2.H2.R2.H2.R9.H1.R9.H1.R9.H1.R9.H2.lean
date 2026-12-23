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

namespace OMA.MixedProgression2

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

def initR : Nat := 0x200000000100000000000000000000000000
def initB : Nat := 0x8208228248208208000000000000000000

def palCh0 : Nat := 0xd7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c2c0bebcb5b2b08d87817b75716f69686663605d57514b43221615141312110d0c0b0a09080706050403020100c1bab8b6b41a18100f0ebfbb1ec3bdae17b9b11c192a21ac201f1d261bb3a8aaaf24b728292523ada930a22c4532aba527332d2ba7a031a6a1a45a9d9c3f3ca340362f97999f65383598643470616d2e9237393d905c5b8b6b968c599e6c6a949156869a5f3e727d4967475e4d79543b6e95629b4c7e93554e8458888377738580445074534f7842413a7c4a48767f898f8a7a8e465282
def palNc0 : Nat := 0xd7d6d5d2d0cecccac4c2bab5b28d87817b75716f696866635d57514b430d0806040200d4d3c6601c100a0701d1cbc8c00c0503c9b8b014cd18160e0bcfc509bc1e1ac7beb6b4131222bfc1b9170fc3bd112a1fae20b3bb261dac19aa15a8322c1bb730a228242125a6a9b1ada0af2927ab2d235aa4364070a7649245a52b33319c9da19838a3348697968c9e3c949f9a993e3f2e59352f906c6561563d376d5e5491726a5c6e6b958b8839804c627e4e5f9b5b504a44583a427c479377847d3b744d766779738583534f41497855488a8e7a898f467f5282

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
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h135 h75 h141 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hrx
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 141 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hrx) with rfl | rfl
    · exact h104
    · exact h141
  · intro x hx hbx
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 75 ∨ i.val = 81 ∨ i.val = 87 ∨ i.val = 93 ∨ i.val = 99 ∨ i.val = 102 ∨ i.val = 105 ∨ i.val = 111 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 123 ∨ i.val = 129 ∨ i.val = 135 := by decide +kernel
    rcases bits ⟨x,hx⟩ (by simpa [Bit, AtBit] using hbx) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 96 (s 69 (s 115 (s 97 (s 71 (k 6 6 9 0x4834a55d5e23ecb13b2564f251ce866421b85de4cbf04b4a38aeb2967988f09f3845400c9ab3 (by decide +kernel)) (s 63 (k 6 8 12 0x1bb4322cc7b8257c0bdd0b3ccc9d25b865b0a6f155274b0c7b838464d1990d23a9d6b993b307c1c79eb30660b4cb725b8199adc98001560dc05a03067e4d725360fcb4fbc09e6230c82bdd49ad20fc92ac79c2a97839519351a1733615861688f3c8168f3cacb54881e28cab05ac0ef5a03ac0260eb7922d1547ba2d3268b678233aecb5483381e8cf30763c20391a57c0527572eaba994180cc99d3 (by decide +kernel)) (k 6 8 12 0xe93187a2e8aacd63861d681e3ccaf35239a91f6babe3860f9c265c79493211d46eb78b8178342d547baa41b9d1f9aa8f703d547b90ea9d260f85a65c0bbf7019d78c81d9805e0ca982e1e890dc39d7326082d24fd16d55098f32a6b92ac067959205ea5165e210ab1e685aaaa8f345dad0faad0608f7047b953ec83378223b2a60ccd2270479a33050e040b33c40f423992d10300e6342c8b (by decide +kernel)))) (s 107 (k 6 8 13 0x133d1e3c35dbc0f5582d6ae2aa7355e763f254a9709d3b2bb76a5bfdf283d3d4603e1c2e93145c23cd93a7a9d2b9aaa4468d598a91d32d4e13e5d2549c6bcf860e9f8ef35cbfd289b59add2f781d569592d72ec70bc72bc1cb0c48e14ba1adc4509a8f2cd6955bd96eb6cb077a79e68f92b3c8bfcd76b3c2b84c925a4a1060346c293a508c3259adf36ffd3c2b8ecc754180eab256385ef9e3d8d22d58fb48bb0e36e658990d7e624dc296436127c72f65be559c6628436cb22d1ccb136510ecdf9fe68b0e72bb97323d30368d57f385b59fa2cecd0603c549d6af6190db241c72201dacf047e5f8c6b (by decide +kernel)) (s 137 (s 79 (k 6 7 12 0x2cb6dc651f4bd4a13783cd8b53a5e92e7fcbd3a3e96546358889aafe489aa98c870cce6c4dd260a55fa707b9bbf0b84e33499370b1af1f564a940aad16d34c9aaa575da65959e8c99ea7ce3c3074c46837922345983f5c2da9f25e8098f08888331a63735cf8bf5157b9cdbe9eac07a5a65810da380feb8b213c5d7259b88acd2b8182809243de606a368f922afd385fa40fa5b1723 (by decide +kernel)) (s 95 (k 6 7 13 0x4a98a49871e385825061cf9e21991f1ebf0fa3825cf83da61c4dc3f932a25c152a0f5e785ee583969709058a683d4ef7955e699827256703a1ad31556f545cc025c968bc6943395be0168f85e33dca0f1b9c2e0b84d1f4354fc2cc64be13698a2c07b523 (by decide +kernel)) (s 83 (k 6 7 12 0x55bd05289f26d467648fa8436ab4a12c399bc981c8df98cd3e725499d75e27551648d6b4640b6aef89f7c52ae0166d1739511308c8c4c870913c5266bd0140587a08c6b3202957e407f491a0e860a8dd002d9043c39d3 (by decide +kernel)) (k 6 8 13 0x21302bbad7468f1552eb4c556820c9cf3e48d137c546be4bb5ae64d27c99037d2cf92e6488de2723a2725a39364f91c32a9441b6570aa2cd4988fd94470d652e9583d48d6b4f59f6614af4cb940d6beb34db075ae2b23d5a2afcc473cf26c9e4bd1a3eb60f875a60b4590715d2f835afd4c56d0d81de60ec3a4c1d69bf364aaad7566b5aed155a7d919dab721a9357814d96f976261962f5cf0643fcad7ecc53fcb1d0b8d66441a1709975af2195190fcc16d0d83cc92206544342ce9a2cb816ba16947caa89d69210b4647137e68a571bd56048d6b45cfa94291a5e43467bd261bad040d73991a0eab (by decide +kernel))))) (s 127 (k 6 8 12 0x17355494bf3bc5741759d23274f1fa7c70aad5d5818ad5744fe9b2957a7840d1f19d71a60e119c788d268995f559320683cc46017db77344e9205bcdab42eda04f1f263214f095263bae86bce7297d5fd94bd1bd502d028dbebdb406bcd2b42e8663710480cc64c94c7795038b0c74394ba5872bb50393ba46bf977185775e3a5c010d625b1182e06401a0ca9520b754c849ba2de93b2acc36ed31e8bb391c0ce9dbf5d4c91cd95d98f0c6bb286d34e901a5067ec6fecc0afc783 (by decide +kernel)) (s 122 (k 6 8 14 0xf5a1370316979e56fd20a3ca13940734831ac1daa1ae991b16091e69e0782da4aeeb45932a3cf0659b1b81198acd33c95317c33a7f9d3d9ef9e1b50ae9d1bd9fca04df9fcd7dba35ac542a56fe46f6bcdf383bad955bd655bca46b8992ed078984c3725cf9d3f0aff233e1ad32e1c6b979993706344bb41ddee56ef41cdd7b8ad9e2b77816395af4734f269e557c909b9ad67374feb6f969078f869b5685647e7c10ae3cb0bbafabc4d777e467528301b285fa7c7b217c8f0775b1743 (by decide +kernel)) (s 132 (k 6 8 14 0xd295a5f338ca185e652f25d98da1e3474971be382f72b43592ea52be5038249b6e5dc18d27b973ee74bc0f0bdc893dc913e1cad10f2a8d2c9c3a56e71a54c1f4743fc9de74326b4cb24352fc39172b51897e205b52d42dd6f3c1cc0526adf4743dce9cb3406857467ccb215d566341766b40bb75a1acb3a72c8d7802bf183875a05ce3cce988fd68f79c074edb85213a03d123eeaa92b7198d4bc49be42f40f94a415cf73cb758107d580cc6d025d3451b47aa5a6a9c6f758937383dca07600e0659a3d508dc65d7e94bce98383f6da39d08b0a07e80b40f8341b1723 (by decide +kernel)) (k 6 8 16 0xa3546d963439ac4c0f75f3c56bb38095e27c68e0642cfaf8c6b0af13d7e9e3c03e6713d585639b6767a0daa1e01c68099d073ca1577b5c9160dc6fb3cc8d302d06f07da84a1e9f2b51bb551c79d6497f55a56e3a5039a5f203e19a56bafc601de000fd1d0f9496c00aac6b04e9cd33cb8d71bfce86c27463582cb01ea7b6dadb2c0f4315aad2b31ad4870ad8b551aec403d54b3ede06158acd1d01f590ac04d38cea9d057050c0b871355e900d724407e67c774158afb731ab75a5fa456ef12eeab4adc64be9a1c2ed61eef157669598d2202f19a3a55d643653a4f6789caf478e683f4e81af4e0ecb01be745de15b1723 (by decide +kernel)))))))) (s 107 (s 125 (k 6 8 14 0xa0aadc155bdcefe9825e94ebc7e644e382c152d22716fdef2d4c052c063f975582f15a6066a945658dda7634cb11d2df279b03aac884305a59d2da779e3cf3a5e46964b4ce07607cd2980d123800c066a9d489411ab364d515983b75adc3c884264b58087e6bcc105a61e80083e6091fc847177b50b44fba3c5953078fb48a23bdbc199ab332c06bcde391300f36c9c65979bc3d2eab1ac36887a19b01c516ead47e3d30dafc5ae92734015711a295dcbd0d1084e17cb8e6b015590da3f4b90d2278cbca5711b659bf97c31ac8b (by decide +kernel)) (s 121 (s 130 (s 83 (k 6 7 12 0x7b6f3f4d0f8a95f8f2368b576ef9e289df9de78eddf568bd57ef13427171fbef3d675ccc6c821bc5e948d3e7e3559c67c9597cf96a21cdf998d84d89586372c02ef868384911bbd7226a97828669775d22237305d917659e5096a7cd889baddc52d4527a5cf9957cf56f1c4967a6de39120845f35668d1722e7344fc37e7a3 (by decide +kernel)) (k 6 8 14 0x2da3df2043391e154aacc46193e51e4a8c1ceb73054f6b4e70e922b338b0a752af67a0f6fa595bc58ad15b65b4d42f666345a95c56ab322719ad4afa02b11d562930fbd12cde8a1ef9c5953c52a0e48904d6eb5f9b5c46d77d8f2a7c5dcee56e8ed5bb9505698e88411fcb686a1eab913164b63567659966b6bbbd591adb5f230acb2edf7835591dd423a395ba7923dbd54590da8d9f2cb0544c59e7cf077a5da6d68b72e8d46ecf22c66b159e05223d00d21de9ef9d6dee3658bd66e187f9a3daa8dcae9567ebb6f4b2c2b951064301ded247da9f39221a0b59809aedd66f4bb2d074357688c3244d94cf0e6d2184441a7cf96f0dfe20fcb31865f6996f5f17c3 (by decide +kernel))) (s 120 (k 6 6 14 0x230ce3dcf55fc6f8ec5124b2720936234d510df8fa58a7c697e50b2bce7cb97d170933ed72893c78f11bd347d66905dd72b62683 (by decide +kernel)) (s 80 (k 6 6 9 0xcd7aeeb25f55c76590639ed2a277367e50f2342be1aedceeec22fe3cae56bb33254b2c8bb852c3245a40aa5f8f4a44c478fcb (by decide +kernel)) (k 6 8 16 0x7983f2f821e60fcbe0955bd53ef8504626394efc0c849ce48fc282e23b48a54557a5b65f6bcd3cf1556c56bf189f0c89eaf1f735583ce185f812663456f970f4be57bc4bf1fe57370b4ad7c704c47a364e5fa35ef3533a0e0980d42e4c50e4f2ef2c5c493dc972f22ec5fe6b30938b8f13446f59adf06423cb7676b3c82fc445c48a999b04f1e2ce8c6c922e639619f97735f87962de846f4cc6a6486f9699d2cf9ea15a6df2e2f86192a7cb3445a2de1ea15917bca9f5d9899ae3eb4f0b7df9799c7fd7671f57ca4505d4b88288b92d126290a11da626f0cd6f1cc623cb1c9173e38e79a67881668e82b1ce5ef4f2c52e362ecbcca7311155de58bb872ed453f2976e9f04db2f4718c130aef2d471c5f0eb9e93 (by decide +kernel))))) (k 6 8 15 0x7ed20242208d5bd81d5162a2411a20c6d43c58b33a767754b5788e3d1221d64a997e6c301caede0b0c2f2ae2a0b1c2b2e68a3903b0c8990d15bb780dd2e901b0d16c755a737da61471fabb54a23cad5518a6a6b11064301a28a81e15bb7a53eef7d2c968b76945b283992e8b4e190548959b5ec9d6b855e55cf59dca765cae8c2b1180ceb47682f54d964bc42902ff369f8204b57092d130fab30ac06c30db5dc5586048ae147995600ec66ce5686906a7c7860aeb46e85686d2ef7a2c2b3541f0c069995f2f4ba672a8b874955ad6234000d7023e3e56d55d70210345178f12efcc548ec4da99ce56a9de9d106d624ade3a9c0683b1933 (by decide +kernel)))) (s 119 (s 91 (k 6 8 14 0x55e3d0d31c752c26f1e67d2267154b8b0ad188f321483d3e4c089920c2ef05202dd0b8510c1488513966291608209b6e98634c72a5cf214a58e47254a4d87a3a184d0ee7952c52f78d77da85bc40bcca88695bed25fd1340ab2d7a7e434c5691d84906bbe6e9968d3ea5e6e99ef25f4615996735d249a6b3cee4cb1579439167341cd55722df2b4884e6886eab931a5a96d378e79d3ca8c6e5435e81588cf227d2eabc109cd30c6b4572dc957d9a3a572e8c46b948e79f29e4aa4b99604d5554cfde7c30daf402332952b2f695c96d1f49e3b5a15c147bbd3deecc418d6a3 (by decide +kernel)) (k 6 8 14 0x355581a3026a1489eb2acfe68dea10685e2cd7aae274502ed5568b4ce9e7981950deb7d9aa0d8be1a64c826f56e44f089ecb1bccb42e728346fe878d3a38177b4980932c26d0d8b22ef6e650b1491e135088627263576951bacc09946bb17c33a68a8497d2ba647c44cc2693106d921613610bc4cc0b22c13c9e3d93031ae1cc55cf52e56a8f32c7a110c26f1e25edfa43f56396c3a1a2a2c9edf643f09a45dbf759b1f3b77b85fc0be1855d679a21ae37aaf921744eb45112cd5449271488c69d0f5453276025e16c9c4be10a8d761b96140be5cab9ec991e1e390a643a1dd7e3 (by decide +kernel))) (s 103 (s 121 (k 6 8 12 0x2357a57afaf01a60444aba0e134407b2c1208f3b3ea9ee5cbee509a2d438e5c15715a6341a2b789d51ebb2c075599749047bd966deabd4abe2f50d387a86b95007c9a2b06b4070d56d3c535a032a68301bc9766eb63a201a55c0698e8807659968abb4a37566713a0d8a08db2c4e65a2d5695a160963e136288099adb10962d262b5cf60135cc3f76590d3acef04c6c6928acb1a7e3 (by decide +kernel)) (k 6 8 13 0x29149568fa60b9075ae459b8dae15286d83a5d64b438a687824e941af652af2dc9bf268775b8daa6c5aab5e8555fa5a8e73bf11ae55f24960f1075d0fc7ea6dccbd6d22cf13c932ea9b178d9dd5086700678b3aaf1139de09138b3464383bc5865f8c2bd5d2e1deabae7c3e97757380e4760171470482e4838e464368e074208c59826734381a677cb9c47228f444cd9486ac1e603980cabd5104de116ee149540294ab8cc48c567927151660415c3f28d39cf56e311d0ceb878f0bd2870d176a843ccaf5c825ce2345aba49873c842ceb36605a2be5c769abdf267c9341b67b911426134cf7e6e331b69aa93810068421957697eee715c3f013aa68e3ca29a15c388dc605ce6f88cea7389ecb3ad2b (by decide +kernel))) (s 95 (k 6 7 11 0x5027e10e16983b5059897e491f1200586dc395716ec5d0c5267da753a9919900fb307c50353c390c59d56979ad90c79286d71ba98c392c130b0e64a34c3f0296993ac0b65c3ed6a7861b68b1593caa1f65e166b78e2b23c24182e03bad2c6a36daf372bd1a7463a1b8409d605b2f540d1bff1e46524d71e0d8b21933 (by decide +kernel)) (s 91 (s 109 (k 6 6 10 0x2e4a9156e87d8d4e39d58a28d8b358aec9d3dbed5b8e4aba5199aad0a506af823c7bd7440fa43e6e58166ad354ee5d8454e034e6b70061de9688d298d683 (by decide +kernel)) (k 6 8 14 0x119acd692ac76f1e800f692acc6291630b1e25801e6946de2b458f3547166585384f80a04ab82acdf215f80a7ab69aade901f940e04fb22352945633369b6386a3d54acab1db7dc14afd5c52074e6b9c3f8c098a41b055f2d7305861d0ff14351aede3d96bd11196b0cab4ac87ca1df96ce579976bb7877321055d29299ad90210f7495736484e68372b6f0ee2129a323c70992b3eb6d163e717e0cb01dcf5290fa4a737487735a234a66b6408f18a52bc97832d09eaa36355be7f7293c12bb0dcdf28d8c66ead16fb89598fb2210f33f664773a1d0d7a1f304ced345feacdad76cad318f30a6a3b4a5357f246400c2935a0c6b (by decide +kernel))) (k 6 8 15 0x25aa13154692b4af4ace9b1eea19438b72a01929d6c782681f7045b8214f8b440f442996e1941d0cab42c5245c12bf6b5511f03a6e36821e4cdab5c9de134af14d124b3e00c730790d11e10e4afa2c95c9b6a30966995743266b9253bc9406d5ea468476cb1ec9319b3039adb3be68b5195e74d93a5dabe2d5df2e70185681100673ef534cfc5e902d03f1e096a78355a83a563c968730adcb84968b1b335b218b89a1c33d161d4607a055933e18160f1c268a61b913118b5df1469f0c87e3 (by decide +kernel)))))))) (s 63 (s 107 (s 77 (k 6 8 13 0x2950b9f7e36722ea69cd5e6434be95d9dc3bc49ea23d2f0b7b845dd877d16e963dd74a45cefa522ec3018574a77dab0c0e0b5dece432dad4b0c01406959b346ef4ed7c973863ab8f2e1dac8d72624fd447a4e86d0d10e4dd22109a56299af2344bbae33da72689d76311a84a522e20eba2ed74bd16304bb67161b658517b580d8cc57fa25d80dc2e20a2a6037e82b88b988eeb74f1fa08b92dc6ebd023048248990d11986c1695772945d2917daa2aedf560b44547e680b5b9a351fd27f9f21145a2cdf46c5fa742375a79a74b45bd60902e4b78bd5da108389ac47488ecbb180c6b (by decide +kernel)) (s 89 (k 6 8 12 0xe4f3c59055b5439e2d3bd70d178f0a3180ed40f8c05ef0bcc60b4c4d77a01cd9824012c5e0fd2eec00159133afd23922f47da9574da17e8f860361c274549ae473db444dc4b98fad52a4a70212ea9c668a636a60a55fd20a5eb52e64e386d8651660076311a072ae89793d3682c3319e9332628a6ce395da2bbd180debe1aede3911b2d951f80a127458248ba8dd00391e0dd23b38e5c049136cd1692ea0b25b3e33c2c06e53670b4390d6e572e8e82b19ba4b388d76619c2c79c5d2f1e882f0cc338b0198c6b (by decide +kernel)) (s 97 (k 6 8 14 0x4b37a105b82d1135e7c271fae15b3cdaa20647c6a331246f9ee4ff3e741a303c2618a91e7339aac92d598eb3a376649ebccedc81a84d4237cce5b982b9e6f51b25953e1a0d71ab729c2d6e71992cae54fc7aa496acc9da8a8a60bb562324dee24b0b7fdf289fd20d13d99f8c5493196139de88a7db9b5df2cc15d8d63961f0f46039c89f68113991ab44c0ae9e1bcd3844ef4c06c1deb3230e1ca883bc1689e0b576c07ac3688de9b001b73c64966717e0a7c2ec64b44e79dac166f13c0f92c26f6e02d01b56ca4501e85509ceead4c03d304684e7cc16889af2d870d2b (by decide +kernel)) (s 109 (k 6 8 13 0x20da48a6ce3423c5daf46e9ebf968540d1bcdfbed60331028ec6d9ceea268d7afa3f4b69a83478b74a3c5e8c6baaf1552eacb542149e140c4b4c89ebce86d0d75b1a3a4d6773b2a0d60caa9313f146681c96b900ea4f084b51aed0488c6b2e7390fc793a1af51aacbb3006325755e75cb1ed32a08dd29526dcaa9f858e588c6eaf5dc8235e8a4cc00c4b872810ae8beac17610dce637e9f8b511766038bf5ca86d44e7580c2bc5444bf225a20ef1201c0f47c3 (by decide +kernel)) (s 121 (s 65 (k 6 8 14 0x39a028bba5bb82cd7f58e66f017cdd54024f98cdb3f162905dbc776036670dad85dab463c26098f3daf56957beecc75bc4c06e171216037cbeb11dd7636f7f234ebebbcd71bb80be609bbeed629f211ad7e39dad9ee78ae36a55e2352b95335c59acd7c99cd89daa8427976b5a85464b53cb1cd9e51f62603d5b05342b8abaa0019d2bd57081e68a9b4d0135e59e493a3fb21db474d5e4dd82c930aed49f562b54bb9c5224e570a86a93618e60998d7ca5250a9937ed5499801906c15a6e96d952821a9d18e15238da86be5e933c80e198a60894ec42e29b13580da4c338b5180d3af14cb0ad0a24d80c47c3 (by decide +kernel)) (k 6 7 11 0x4cf942676cd7a4dd4c369789a21c7b403074fa8eb8ccb90d11a56ea27b1ead7a9a2ae4246cd796ea23a2dd5b88b65d7bd517aae5ec72371bc8de389149882da4bb05af52461b95da99a23f2c4bc524809a779123a88e8b2a7e3 (by decide +kernel))) (k 6 5 8 0x5b4b6bd3f260a90e0812c57fbb53eb560e2582f97ab0713d800eab (by decide +kernel))))))) (s 97 (s 115 (s 83 (k 6 8 13 0x196fe47804dd8472552f923c02e47e221355fcb9fd4c58b8b1545841b21cb3e490623c93749064205b3ff1341a8d5416911899cd1676c358191dcb12c36e64342bdb0e68b33581d25a901c63519d6e996aef3e4c441b0f17ac6b375701cb9aeb337e337b0c66b9e019349ae1c85b60623a4cb08e559d6ab278cc1c86a9791c95240beb3aade327c83ad168b20b9265bdda05e52e3dae337971c976a9b42855d5c8e59ba468c819ea91caf5f252bb592d9181341a0d0cb9cc944e9689f4c16b17b3e59f5de7af9255aa76596e009b5603 (by decide +kernel)) (s 71 (k 6 7 12 0x14a6155545586dcc54af3af26ed638a04cc6aa673a72403a1c652854636ab1de0f9077a665b81099cf3953065babdc956e607a311aab04ca667b811013311e178a072bc163c0bc0d55c80bfab92025631af76f946fa1f2dce79993 (by decide +kernel)) (k 6 8 13 0x54cf75afd91e01792c5708c1975580b4c14eaa3a6701fac0e4b060f33c2b4e9325a334ac556bf252f0c80cc62ac14be16aae12f7294b852fb303919d34c8d29e546907c9fa824acce4a0c1f03dad0bec8652b6587683cf69423074ad0baaf167954b5f11660d3084f101a3745698aca51818137107c28df582ce6b4ae1055283e6b06398f73a6aa620f1ef2a604685a2d3075d083695ee116c0d2bbdbadd2f420db0100172aebb6c18ce980cc9e0c36ee5c866a844c596cc019f3f1b25e51966e032aedfaa77e22cc4bc067503dc89f7215e0fb5d57c96ae548926c281b94a6544127f0a06a5a249f83ba7eb0b61f8d1552627551e7b93ae49d4bce8ab6552fb924dc0cc980f07a3 (by decide +kernel)))) (s 125 (k 6 8 11 0xb91499375aa453557ee75299ad557255b6641f51806c582d9bce85407f58ade4b535ccf7256a655c21b5c789560b5a954e29aa9f7553a62a743e15217c92a41b1629a5ba26841df0354cd0801a00c67cfebe1ca8f286257993a499155c1df438a64b4afc4ebf5b19e496d16fd607490181375b69e1d5395b4a275d0c9695e3cf56a976e12d3acc9a1765be5eb9971077fd645ca65329de7837a794a7c9e94b6c05306d4c3337b9147240703d57aec7a20f96ad61f0df9956aa3df12230c857daf522df069560f572bf0273e1a0eab (by decide +kernel)) (s 109 (k 6 4 7 0x2f275f78ceae4e6ce03860b91ad8eab (by decide +kernel)) (s 121 (k 6 7 12 0xf9b3c8db3ece6792d1d888719b2f5b1fd7c391b19aefacfb6810a9b2d1db7cf554604a192d42370969d6036bbb2df2f93bcda04466cb60b41ac5ecb0a6f93bec7f5c65383b72995739a05eca54a985354c8da0cdbfcc37aa073a7481c09f568892a33910d12e541482e79ba40ec5d0d07e3e5be3a857004b809b2546cb7c27057eea15febb2dd215e329ceae3b6cb01a0eab (by decide +kernel)) (k 6 8 14 0x5e58b9dfc7b3fd5f36332d73f7b564bca7dc3283ea6c357c190ebe5e0642ac97abe24eb71a9c6a2acc63b711202c176cf195303bed0db6c61ca04c060b75bd71af9ce1dabf0d13248d227e33ad96de596d9edce1b6cff5cf6bf8ea947631db6919d81eb8d7ca92ed3ae32b2c175ddb9bed95aeec39ad16a1c5204ca1572ac301f8c29b2ed01c12bea6c6649e5b0166a4c145bb734494c99d6fb6d3193ccb3f1b5271000d8bc56007bcf9cebfac5207425ade3a8f550657da7cf03d27cf03a8c59f644191c6a831eaa0ceb42e8643 (by decide +kernel)))))) (s 109 (s 82 (s 79 (k 6 7 12 0x60dabecfb5c23e0d554ae45d4d4685ad6a40febd7e00e69301a3972d68aa8b02d554f2aa7c1baf372e2d60a2dce5e6b4abec02cb204bce66aaa30409b6a900ea3c1a16699af8a9ea953c0ca366925b075180d298960c2c1ca946278a600aaabd1cb62c7225ad6a9710af4e08035ef1284eb018255817a3 (by decide +kernel)) (k 6 8 14 0x1a81cced46a2584d54385fa75ea2eb34ad51cd6ebe2f15b689ea735dad1bd8dd489ea342daa8789ebc4f35b1d5639c6ce7403c56b8b54aa5c6e5dd705c668807a873c4aaf01aa74a3550c86db7e689547a90075ad0a507b3af6dbc58301a8146e5dd723c553c5714b9febbbcb6adf438cce68ec7a8dd507558d63354f7daa7b940f896f8583b173583a9625ba824135cdb6b13d607b2d51956c903c08a1cbb05b46baae1615a8d275e0fd4680edb58f72f4b24ad77002096799ae73ad6952b413dcb81e2e2e0cb2f4e66fb76212c2b2ca51aa09c5dd7a3 (by decide +kernel))) (s 72 (k 6 8 14 0x27347b550d0468d40f3562dcbc3d1775cab9e099e8bbbd399650fcce2d4dcfd2e6ba5c52674eee59500c0be1e66ead695f97f672f81ad6ab034eb7b1f54e14a895cf81a559aa70576c592b9fa5c28004823428019265f123d32afabbcb176a770e8969adaaeb17dccab8181629738de44d5599668a581ad7f5d0c940f35cae27a747a55380c86a0b1e817a2429ce86f5ef5a39a02c56aad16b9adb2cbaa00341a8dcb6481755d3d063d46b953a0c6baac1c3d1e09c39d341b3903a8c1d1c280daeab11ae14f722a34a2f5ec404d46a5420c07d3632a1031703a1aa748249a024afa9d4816859d106ad70970a981b6dfcb9655aa984ae0351f0c4b (by decide +kernel)) (s 92 (k 6 8 14 0x36d13caf83f1baa89eb4e5415a41e55b570b6088f80957079a4afd1e281f8b318a5059c0e24a595d1434e42d5cae0cab1e7342ba711bc5ca5920394c0e0bc583d555607a335b3f1755ed639bbf6f70b4543b4d60f87badcb553ae25e164ae459127a469a8095ebb9761938c73f15c719404b37b976007a4f53c424d498e58f73ec09094fb92c131ee58ed41630198f14d44f4ae599cb74a1f6781e166933e15882669339a4cef4c728340b12cd60fb19240872c59a86d62e0b01957c3 (by decide +kernel)) (s 62 (k 6 7 13 0x665aa1c583e8fd0a3bae56894e61a93992c073e14b3e45aabb1e8c78deb5aaaa607f970e5896234c7de378ab9777c29161b40b8d7142b540d6ba57025a96c98a41e69510912da9c64a35f11ab9f8a0643a1d2b9fe91ad546f63c796a57e9c9697498d745c2817e25cb1e806bdac574f35a8eab (by decide +kernel)) (k 6 8 13 0x6670f59c3d1f75c377a7354891cab2e463848b9cd51ca5489458a548635ae54570fd18974395d1c42940d43cd769a740d18c895982e8baacd501150d63d6bc45f3b00b87090f85c3d4604b425f0f32d4a9222a60b13c5387b970982c3cad730b22719660f1ae231d0d38494ae69624e70dcfc94a3ebce661b44f51a70d6128df150d0be1e670f89a1b876a73966e731c6a82e52638b858b8d743a4a73a1b39a3e932b49a2493749e51af100cc7c386643 (by decide +kernel)))))) (s 101 (s 115 (s 73 (k 6 8 14 0x50d83cc873459c00205ac5dcbc572e4db14e93783732ac16b572a81a8395eae94c88df738a8382d56d9b163354b9518256db433064d4633736951a98538c061ce558bcd3b25264b67437d42b71caad0d6ab5b039fe54e64cab861b8720fe06435b07f049b45a1b99341aed32e5580e868264c120269cfd582d5a70321baf93941f72d5d007732fc0062b0415f0a554be934db04b495eae6b71a9639dbe0f15d22d3a3bafac1679818f355b8edb0a3eb925db8d36e8e95ce1441b8cf3dc146e0bc2d521df86c3f59573a96e4c3269d371b6ef3a3992568b2ac93aa47507b9fd68e55f668e6472f6a0723 (by decide +kernel)) (k 6 8 16 0x4af5f2ac106c1f8523dae10ee4244a8b2f33523fa745e548b98759501ed7d5b56397480d806d52d556b9de00860b720f04af0e6a5f4e8b9ad87e99ad5a2a497604cd6b24af74c0d69d1351a6d63e1e0ed6e904d67d0975134eb526160a99d67879825db8c83aa4ba0dae0ebecdd18fb2036b82fb3b798167d5e6de2ec4fb60ff4e8ba658153cd7075a6605d7d5a2b072524163528a4fae04fcf13622ae33e9ead935de89c0d4723a18e5ca049c1155a62b23f5fca37527e5adf0b619e70f90a58ab1f6fbae5768c1102fbcc0d521dcab6af470bd517b561b242f40a5e6f19ac90185e64c958f0398c170b45a562c0fcb6c62c1f6c62d4655873052a64c0fa745c959255f177afcbd781a8e47c3 (by decide +kernel))) (k 6 8 12 0x836ca36e257d1d950fc1f0b2c8f4aef2e4451953820813c1e2e4a793d1fc7d358f6007c5a01ded58a8f91a8f86558176343ba9193ed22fe78ab1dcbe9af9029a655d0d726567856aac991e2b0e14ab4e65f0d6bb1b8f90a982619f9d1699645e561b81caff3ed7ea87fac8f1e3e7039cd3af67d586647ab569ce13a02c4efb1e351d0c12a1bba1210195e74aaaa7487d0d93472a4adabc1aabb2d36c5395f63b49de6962a3d9307980e7a932cab019a68bb91a588ab4af8643 (by decide +kernel))) (s 103 (s 77 (k 6 7 12 0x15344f7de0f54b742f934751fafdee5e5edfd344a35aef324112dcef79ab592da2167f7f257bd96158a5e6bf1c7ecd504b8cd4ab8a739021aaf386b562cb04b299387568b2491ae3753af07f5a5787d5adae094af7347c5345a07047b8223b1dd48d11aa32cf0aa78af40742e8bb2df2dcb1195a11a33baba8c1b2e8b62c6b (by decide +kernel)) (s 73 (k 6 8 13 0xc509a9c94813748407ecdd21396a3f502ed7a8219cd00aa2c51fad9e4bbd7c99263ba1097f2cfeb81ac54b486aa2c3aba5181302cc699cc6987e8b05b4425824122712d0b04a65409febc40951be609a1623bac6bacaac970e649122974349375a126913adc70340e1dcaf04a95ad2de103119d77cfd6695404904f0e65b4b6e73f1a85233bf46c53a9fb4c69317625b8fd7112d4beafd75411077fa89e415685d97551b51be38d668a749b2d0b9cc2679991c750168efecbbdd82dfa6836021f398a6ca87d97c312d470e8d719de1b40ea1085590d2b (by decide +kernel)) (k 6 8 12 0x249a40ba372db0bec25c2790026d5dd02a789f4992e27fad1e2405af339a244996607a5346196eb787349a77805e10d0b6490c5d2f0420d9a4481688904259a532492e2075b5744fd50fd54a69913fb74543e5884c5299e19a64694d6b6513fdbf1704f927467ea4388a7a16494a695aa617152ed34c60313e26884cb13aa012d723bafab15b67c50b3e4b6cf3ae969de2ca5a77b339cd564365b67c6784d28b8cbd304824b37396262cf1923004e0758176b6d6b133945aacd3b5ad47a70a7dd3345fe7f80b78617e5b16b5e31946e942ad26c093b96ca038505a0311a8dd2855c9d555602562ae5ad32cda277b4d81272ac16d1f2701fa64e59a25a6e5b13eccf730640416ad20723852bf0d4b12d4743 (by decide +kernel)))) (s 115 (s 85 (s 137 (s 79 (k 6 6 9 0x5543e7387f73fda5cc647325bfeb1713639b0e26c2c73c3cc2964a4484c0526c78688438660a014b991052c1e60ab0e6a911b79618005e9a0d06b1156c912fcaf4e0723 (by decide +kernel)) (s 72 (k 6 7 14 0xe5a2e937f3b48311ad4d6b69aabd4f95288325ac1c880375813e5a27c93ee93588f441f24ab5afab49a01c3d1f36ff166089058d4ed6eb7ae167abe4a549655c280a8f82b931349ac47a2d683e270b797a00f9201a9b4d055ad070badc172eac192cab62ec692f775ae96b171676b588b7c281362dd2b5fa882bbeb097c7a14bb7017ae245a767ab4a6836ebfa703 (by decide +kernel)) (s 68 (k 6 6 12 0x116125567bf481354d1e4704b0d898505691e130df168bc33a986b4b3dd258eb402659bec852123b05a313166aa1dd76ed62c0526c3d188d54e9f5b552c4d06c331a878ce96b4c6b (by decide +kernel)) (s 73 (k 6 7 13 0x12981f96182e72cf14c167be8d16035aaf66074b58b90c59fe4d6cf335a8cd2664c16e287184f74da2ccc885e8a260b789acece169157b222064bbc5520adc5526e3c51571e9335a23f28780c39e705ccd239f72a456903167f9808cf3d219342f459eed6d9e01a60f3cd183cf7d1f66882cd5404052e87993fa7c9860885a49b0f6199057f275ad3d10a1c1175813 (by decide +kernel)) (k 6 8 14 0x55d6e21a0f55ca6c785b3c11d8d2a5a68ad34030792d3262c8ca2a16e3e4b8b7fcf04fa33e74baca5d6eb4f26c1e2cd1d595663f1b478aad3c519fe4deaeb6cf341ccd99b6cc29c64af4a6575275e835369570169966e555729a0d526b40a0b3ec8534709c54ba6d9e6235a0d7b5fa473a23b25da1159307f972ac4f193cf495dd7279ee188a4e16b3bd42cfd9fc08e379ae441e592ca8f3f4c4dacdb96c4c83b47c1fbb588e321d28cd1ad4beaff233dd221f05e884a01ac4763408e982f2e57f2e20573218a81711fe60017f502fd5956b4f0b (by decide +kernel)))))) (s 127 (k 6 7 10 0x1cd4bcb3e009aab05498b673954a1fe371ca52ba126ddbe478c06592ca16cbe33be72ca95a46ad06c8f180e89cb3f521debaa94fc805f29d4b3c4e3fe53d485f2599f04af550789f16796f891e608f7426934eb026bcce6a1ecdc0f8da09d1935da65c16b57c4d060ae1b96350a38db59980e06c70ebc45884d2bfc81db6eb74af76e575a190a9ab02783 (by decide +kernel)) (s 147 (k 6 7 11 0x33e7b1d3237a577262a342ba3051037a56fcc86e3e664258fc36ab3e72fc19b658fb19a14fad56cfe1ea653a396e88d6ccd2b65651aeb264918341b2e9d9baab57535286b020c0980c167bb8166eda3d691c918ab9eca03026a973967c14c614160a2cc105a9a089b91f5242f53710391f56cae414a910a596d0bcf2e50361e8eeb (by decide +kernel)) (s 132 (k 6 8 14 0x7a7efe1d98af0af03bb8c556b993e189e2f23a26694a34a561e59bc4ef3105966ef54ddf2a140549f8e59c4d30a443812d2532ca572354a1e950e1253e1f56437cbf561e437dbf97b2f1ad250d65b7dbdde04ca832db77a0f6fe4f13ede59a560ef2c0b3c5c460a95936bb63c4273b5f9b2c91812e22eb9c89dce199af448360b62ea99261db0899d77fd8aff4cc96e836cb4a01a2fc9c89d8b9d601529b446b4bae07a3 (by decide +kernel)) (s 122 (k 6 8 13 0x1d34afcd55b992a370ac66a0e541e4d286f9cb560c733cd1f13d48215a33cc2d0192ec79834a8dc2bf50bc012e1e74a07d4e846763bbddeda2fea17801ee3364817d8f4734c9529d385e5c6d8dac4cfc83f3f89e4d43c6519eaa5e85f884f970d180e06a1784dbc4fbf868ceb8ceab93f3c099506594134d29ea657cfc2eebeac66bf096ebe9d59e5cbbf2e979fabf217caebd1825c8e73bdb939d0a4f0703 (by decide +kernel)) (k 6 7 12 0x7adb00807a9bf7c072ea6f5e059cda8f8afb34aeefa4a4becd2b05a159e46b7ccb00f8933bad72615db3d4780741ae5813fc81759f6e95b8c1f4cb32503812d49c5894fafe4ade01ca929b7eb03b9313d1cd31192b976ee57e36339a05e285fd895b952693ece940b81256ad93f295e620b41f57b9c532e7cea96f77b8cfb3719a6bbaec02967aabc41cd301873 (by decide +kernel))))))) (k 6 8 13 0xc9a4c9efce0a3d57bd4e0b17a58cd0019e0a381ba54fa45250d610cc36c0e4c023a8dad69bacacf38549daed61ce47005a814068c2bc1eac2587678112833d5a7f051ee506aeaa0d47831acd5f98b93eb35026273563ede7919bd7cf147a7def67935c2b11e8c6fc54b9351d7186d5e60a1b74fa8cbc71e7efab65c3f936b6e77071186d800471b17d3455ce2c42d460b57aa58ea4a28b8ca9e32a3abd3cd506231aeb22bf7b9ef7bf409d67a49e30fd9ccdd0e2431615e0eeb (by decide +kernel))) (s 95 (s 121 (k 6 8 15 0x16d2ef84bb4b3f67da977faccf4e66acdecf7cb1d0bc3d164a55c12c7fbcb9f8e3692d9623446c24c6b4d4be4b375af16788d11b24e16198046d16e3faccbc9bc9c3d139fefeacd5072399a659693344b8071d505b942debe8b1e1e5c16d9cf9596e5e16c3a1c27460e591966cf5daf5e301ae3eb32cb6f17a29cfd78ed7ce3c9e05389ae45b6cbcb99ac4d6b61ed66a822bd2d2c1617c565d1cd7968b0eac20e2be2986660275d978343e3365192af393aa1971062905723d2f9dabf35afc609da7a1cb87afe549618e68ba1ce4b20a25c977a7da8b209df38593f9f8babd182f912d72e88cb01b336c38c5983fac461b6c9cfd9dbd8e14eab (by decide +kernel)) (k 6 7 10 0xd4e26b40ed4167886d166fcf0e24cb6b9cef351dac58b32dae72da8507c60ed4c18b31262ae73bdcba1ea446a7520316755d285e67b2c1cf3ece2fef7db65c7cf18fa30db01fba8e86c914b0cabcd1978b0f31f58af549d4679da9062722325b87e505569b0f474772d6b (by decide +kernel))) (k 6 8 15 0x4121dd0054e6eb4ab4f03cd69d3965be5cba28deab32882aa2f48063368fe30539813bc98a2fb11e90d1e2066bd2877cc1a2cc4723330a02f81e0805a2f87674f838cb13a6df365667432ad468b08cd0c3681e4ec30657a562972ec78ed4af6e84f5335fd719f3a52a99e06f80260946e2942d99a8e7347539cd90aab4d541334e3308cd2bc1ee43685342004e64339a0410e961c874aac9731b2828842fe9ce528ccd47d923eab0cd4048d39a2b0654225f41d2b5c29a8e6b06835a (by decide +kernel))))))))) (s 95 (s 121 (s 73 (k 6 8 13 0x116d2e7b3ff1f1d28a7901323c26cf22897720264b609c335a148a65683f1a2ccc9b0911b45fe44bfab51c623de64346386b4798e144f0ac3d2dd6897a3dcb2b41a161b40b91edfa6b599a0f16aeeb5d6f8ee6830a7558ef5d4428d0f25eeee029e33b5cea5e9f39319d765d2dc5fd531fcf79a670a0cdb2d3d86336bfa04ec9c603dcd962fd4b0daf954f178a77b90b85a8fe9f67c2779a0e19e77b977d3c09a8c4bf56a7119d1a8eb8dc8cb14b9c5955cad70c3872cafeb (by decide +kernel)) (s 83 (k 6 8 12 0x16b096e437d1aed93a6482280fc9eb69ac715d8782a97d2ef5e8f870a0912e0932d940a43391a2d8649743ccf085e382449cd7195a2cc592cc54f7b89792cb9ba82424b45ac70da25a091c16088d52ed225f4a19aa74e8596daafc0b8f5927749a54370bf2c93579e56b54c8d2c1f252e3af361aa68e0b6bc71660b94104999683c66592c88ec49049cf2809bf0c01a4dfe3bd665ea9dfab5df8ff2725ac1739c5feb3cc91097bb904bd1eae3adc93e8b729cd7e35eb2e623 (by decide +kernel)) (s 78 (k 6 7 11 0x24e31e6a1e242344cb857ba6543d257cb40cac3aa78b909deba2b811e5b08448e48342d324aa312e860a0a0ce92c7f2a0bdfebcca8d202319e4bcd0b79b4712e72f915db2d0d07c3 (by decide +kernel)) (k 6 8 16 0x8dabc03f909e27d3a2af74ce5385accccf434c904cc2a7e8c8556795ee25dcd72ecb54d4edffe401aebfcf2c0692dbefe5e8d79833b5a29a9154a8d6ff9cd53c9a65ce01320cf2d79d96a35efa1a6301a5c919ed9ad07c325abe26b1de6df30521c4d3134bdfcb7541f1c94f2e077673d155833b5ae0f24b7caa9fe7cf00037b9a0f860decb32df22547b4d5709b9b0b568a32120298928e634cb41c96636d494b2d9e2694f48c7579964b515066711a8791d0ed6450d910c319e72f06e84679094cc6b9729a073198d719e5065705f0c950fb2c56a0b25ab79cda3a1694c47c592dee06f39b2d95b2c5fc8570332e7c729b6ab50c97702ceab32c8b (by decide +kernel))))) (s 109 (s 73 (k 6 8 12 0xcb4715a67f3e52ece0b21a2770f3509478882c544f1dcd6a1cf8a463e1ea888eef904a8f4b9180d26b11884ee7fc8a88df2c46213b8c0b8549b6c8df2c9b6d65278e623019d68b244f1cec68b2e1603404a8071b291e6a7cd8998cd641288dd9ea9ab1771ae40f0264724ef1cb34108cd3c752f4b848870a9110582278178cfb37551f0db6c8d8b72cd6a8478af658c6d72c0b1573e4f0ae30f82f83178d8faf2b (by decide +kernel)) (s 82 (k 6 7 12 0x878f0813d121dbad6247c4cd74005b25790b8b29a6800675c3047cd17dc681cb956bf81dfab6322f164b9c8677dab176a71d4f5aff3c771aa438258f13220ed440e5e176a25e03d1d5aac739c49d340f472f8b (by decide +kernel)) (k 6 8 14 0x114fbe8850ef2900e1e6f3321c170bc5ca9f7f54045c4030a0924629cbcce3cc46cab280cce7ccb2e5a5d16096be6b6512ee4593a14e6646e598e72e7ce5399e595cb84b8e878cd1788f27ccadb38f33d0d4e5c1785aed79ae7304321b2303824ac4ccee08e75c247525add673a5cc70a96e5e267840b03c9cb38df4b965eb9a01ae0018d4bca0486a002467f8740331b2d33b8dd72b219f33c985bd94cf34e5f165991a5e166b7ab553d8bade4aa772cc645a671c48675d26c69962e9922f2d6b15be595a29f7f2aae3fd0e45712d154217f96581a9d06e5e17c3 (by decide +kernel)))) (s 115 (s 85 (k 6 8 13 0xe4ad7955a42729d1649d73966ca41fa7c704787c48e0e57238b32ce00a69912725c28508e2aa479daec3e188d53ff3e4c315ae5e8e2682a9382e26e9e9910f37287cc662b5cb8e63c71e17c9710b40b72c4fbc2dd3e9e2301f270ed5d538027e84c183c5994c1e1198aecb5a98b365b1b409b8cf983c75e64315ba7e0a598c46ee71218b3c48e14d84a6531cc36a002f55c0d8e3579522cd5d88009647ccc60354ad046b25d8238e70a43f387e33fcbd046b5c65ceb4aae0723 (by decide +kernel)) (k 6 7 10 0xca2b0589c96bab8f0995856d00d471d166a0764b9746faae382c47a5c24486b549471c066a07166337548b64cb14353b3ed86525e6e331aa486807a266cf39399ae55fd1dfbb36281d9f457a98022fa7188e39e20795f5ae3c2c4feb4c65b54f8398c3f462b2725fbac876627f1cad108c275f3822de402e311c7345720063c19d3 (by decide +kernel))) (s 119 (k 6 8 13 0x3944e8d53c11667aa5191f2788c68c9fbbfe7287dda93916fa5f118c8719c6e0a85a3c3cc3e5898804c3f2f54b0e46e5ce70fd3e64f3c598db3c429f2e4b858523c5334e1996daa16683d161378f61c8c49d0c327952d3cf2d416e47523e699e2cc629cbc58d981c424e158723ccf24ce7cd9607c50b2751997558a4cb4149c4b8a91d8637851248f0b14e5e291273945f252f4b31d1cb6b1257c3 (by decide +kernel)) (k 6 8 13 0x2379335f81178a47b91d303f1118463ef845ba1747b4c9f85549dc19ca5ca52e33147950dae3119d321d6d63de8a93af5458c91a70fa32c13690db45d8f0624f924743e15b69de0302e1416a57605a8e3fe10d8bc3ea7eb11fa8b1021e1340ee588b08605ea6281b403290c599f18b54a29f3149f3c9e2e5080f07f5d0ed20c04ce3c1511ca99e570b9c8f32db8711b8ceb22d2b (by decide +kernel)))))) (s 107 (s 77 (k 6 8 13 0xa45c5449608b4be1e3c83091aedccf4423757966b227a4d6b09aec22e758574be705a8588d6ef67149179bf499e6c8f3c434dcb9d18d76e97d239bbdfc7a3e18ad0fd14aa051120a1a84bc9d649b2a7eb45d0d714378f4a6d374ba13aac6b25abf8fc498a2d045cebd56185f4a294ae1480a9a4df2f5f48c98ad0a7ca0e8ba5cc8eef3281e9865eb86d9410c61b4ceccf8baadf351f0c917a57aeabf18d603 (by decide +kernel)) (s 89 (k 6 6 10 0x289703f14998a4d3c73ae86b0c2b050bc178fbc8b1958615f0c178f666634c6d8c33b455c2f61a0c06292e5e7c64a4deceec65f380f940f87bda643432032a61b67b91742001a643 (by decide +kernel)) (s 83 (k 6 7 11 0x5aef740073bc96e6dac96f325ca60361c8db390d7be4a46d78ca0c06433cb1dd7161e110d22643bca2d29176271cea9d245dd980c4bb9bbddf283a3e323bf416780c49f225ab678d06f799b3fe6dbe223cad6258d033b4dde68a9ef32e6f9ce3701bee15a537bbe46fb7fb12f8e790552f95e7f0db3b59e728f2e5d89b02263372fe2126b5e8c6b (by decide +kernel)) (s 91 (k 6 7 10 0x36e9f2547b2e9f25b5d0d53d946b99f8b7cfd3132b5ac13b56324b083e48160f864fa2e960f92dac066cc960ba919da681ccfc59373cadfa7b0003c45ad960b5ed60a02f20a020be2ce6917ca6000f992d14c6721af97a76ff266a2d680f4be1e8c6b (by decide +kernel)) (k 6 8 14 0xce151ea9326a91205e2044f3e644e56123f10bdb263d0020b3ae92c354d8cd99e48f6ef63d4c7452a6701a2da24a9aedfa43f6db947ddb367c2d06a9326e72f9ac8b3ce326f32696db66b4ba2df2def458565cdd57b92d60d346bbb0011375072a0bf2f8b21be4c5f1d26c1b698018245f2b3e6ea01e6f960f9716f41e6964360f22f3549daf44c3d26cc11c30f287c9e9e93bcb1782d2b3e26df301857a31ad32b7d2d95bfc068d7b25e6036c90635ba5e9d2f4eb21b5896341bcd83da8a78978592d5aa1b34f5634cc13f2f5f2b31929ad33bd301baad697f2c8ba1ab7d0d3af2a54480615c3e437c23cf8b267c3 (by decide +kernel)))))) (s 91 (s 109 (s 71 (k 6 6 11 0xa5e290a5a7c254fa3f15cfc42972600942f62330daa8093d1fb525c3aaa5aa81e990ad3ad6137458e2c4694e526cc5e22bf2b86ab95214a8b044f85ae02fb188e0b (by decide +kernel)) (k 6 8 15 0x4ab444594057911281cf9e656907161cc56a372214ad659e241a9608d21f88b839d18f32ca01bcd22b56b41c59715456a971614b7e8c466755b7c15a763cd4af34e9c2b46eccd3254c72271ca96b5964bbc1e3483a2c9307965298a52bad7118ad80b7910a506a3354e71e858e58f2492529b642b66654ac9cd0a11ad7a3dacd2342b5cb0a85a3c491bb331ce9ca9914e5077b500e477f4797346ab8568d6b91928551f19249551ea3466aa9ccb259b7d54c9314d124c5781f0953d6b0af47434c329654bd2cd37b4932f2cb50caa18f4195685929676996469821c5212e3224aac4a4058e77ba92d7a3853480c4e7dc92b5a5e334a7c3 (by decide +kernel))) (s 121 (s 137 (k 6 7 13 0x84ab0eaaccd76edeabc463f1cbd9e2f14332f9596857d22a98e1d2357ae7acee6a324f32e2e0a85d0f0643e1ac4724cd7a64b4cecbe5ea9ded32da6e8cab5528f8f11d23d3f1864c42f4dd26226d5325be3d1e96b5c2679160f80c951f10f25acc5acc739204b598b5ed65991bad75a14c4b060e934bbbb25e9aa82f5f79f53b232d06592ad3b4d13f07c3 (by decide +kernel)) (k 6 8 15 0x4576f04f3c21c4afa16b84e5f0421e7026ab7cb813cfaab5a3b5166934a13a471996c9f00484a9f240bb592ddefb7f0d552e86ef730a7f110d7a05623d1b2d52614368698caf8869996b580d1392d61d1d0694dc9a2b2d33c9217855e24cd1496ab2461b5a5355922575261a3558789d5794c97f192d222ae233a53749892ccb5ad5555b9e9ccb07822b2f9557aba57f065adfca43027ca8aaa95d6bed60adc92e450f9241860f46d0d10c2876465a0d09b2986766ab0d8f21f90a3b723f9384f1ec7df732f5413a50963897a31cd1eca638e55a580d22ccbb2e36ae70e658a5c855c7f1b1ec973d1e06eb0cfd4f0f8e1fc6430268b40bf024b2599434a63bde14016460d0be1bc73e6f7a1aac7b32cb32d0603 (by decide +kernel))) (k 6 8 14 0x94b5eabe3421e7cfe5f132cd39f96182d7009c6580b2335cd0603654047050805a805028e4817833539a03d82dc2b32c8b19a84256a01d2d9e048cf139c84e03f190a3e1a1fa192e260587d4f170dacdc0b4a69b43f237c3b33c604c8719e591a0e87192395e85d945ba2d71f9dd3cae3e52e48dab96f89d1e20990ccc879d17cf0e508357834004c066cc4be4c8650e62953e4b922186d695dc9b4d13c10ad7a20e2e12340e0a52bad3dac14f2792cd81355e2e4b0552d18a507242b6a0295723426e9cc9f0c7a1d260af25a7cdb3e5ddde9a5ba7c604d55e82ad41270b3caa6448246a314d0d1252956e46e68b4be59512b4d5a7c5a13d5a1b25e86c97726dcc96f1ed3688384059a130ad73c2f6897a3c8f94ab46a332d6b (by decide +kernel)))) (s 103 (s 77 (k 6 8 15 0x6a10e829920b4eb161ab1e6b658d6ece723484f777243e4233932634719d6934682cc8ec9e4a1e645a091c8dccb6f93664b8d34260b458233b9d6235d8f485f262d46b5d0f545947f53a10c66897e3df2bdc59de443d4d70c2bf51aec7c34c92016c83aec1a8b3648ad719dec916615c315d0ff1abd5c26a52f9a862e1e3928b3253e7658d603054ee0ef6e1ae275d0c15ee8411a49918a5c92a3b1471ef343e46f7735fee037b98d7abdc1a6aab5e5bab97237cf39af4dc62b60b870af01d96736b9459d50800862a77a1249ba9dee3fad2b (by decide +kernel)) (s 71 (k 6 7 12 0x9520072bc153c41d72a9910e312c97ce07c6cf038b2c0578b8b34273200c0b05a6719fb70afc66f32e20eb4af97103cde2312cd9f2748ea47b1fa89d0fa4d73eb4acb685f890c07885392922e70189674cd2ede9220e9c007abaa23b1933 (by decide +kernel)) (s 79 (k 6 8 12 0x13367e2f264f430ac069d59e35ce6cf5c8b1281583214a8e25a0ce6b4d0ef2365fa297475ac26da957393bcc760db9281c3bfaa97ea03199281ce918db529c8e8605f2a12504fc39a61526dbe7918974351ae56f7cd53f9a35cfbbb0cf81e9d6a9817a357364b5d0da005a842c99bad53ef0225b0b8d94c00c3bea66b12d56c34302adcfd8ced40dfe935cb3cafa5a75cd1b7f552d433342d2b (by decide +kernel)) (s 83 (k 6 8 13 0x6282d6eecaddcabb06cd940ea2c0b032db64675d0cf2800e0e277d8ce982845080af39a005986486c8ceba190dc690d0127a19de09b7f53af27a18b30ad540f7252500a94531c89c59c8d93e93a5839a71e3eb1cd22afd638ec72f15147c4d980e4625ba64846c77250ad55c8dcc92810990d139d64bddc495729e9c289351c8d6bd4c8e9a54ee6d920b1e90143a812c6b (by decide +kernel)) (s 73 (k 6 8 14 0x5ca28d6b363fe91361de2ce49d0f3922301d864937d26ca0751a37f17d95f60b68b34c99e17201058b346c8f46b8ceba1816cae3eb81e0d1e86e563cfad2bc40e75d9458e00b064e3549a4d12f77f4e34ad3203483cbdd1b4590e90451247f4d4625a8d951ef279926a932407e5a279ad19a5689de97fdfc932f2407427266b02e92259d32a70aaeb371a673666a579ab83ac5943f1b09b3849ab9d89a02bcd4cb9d66a2ce8643353bd15cbe26ce938db84348e65e458d26ca6a779ab9664cc64cc68e6b9d037094c63344bb8b1c244370974885339933ae15b835a5749d2d2424784bb0459a323446b12d0b (by decide +kernel)) (k 6 8 13 0x2da0b49bfadd06592658f54316a345875f59d32ca863f73f59f31ceb17ec9562c12cb2292662c12dc9f73a32e23149914baa71370b24b316aaba9c98b5cd46fe04244953ad7aa694f6b7496615a255439be5632b6b82cb20933aa28ddaf8b2c815536859c966a6ae7a0caf4550a4b5937532b582a33ae12814b8b4515aa31674b47be4716f25e108dd2e3c86a9cd2c4c59ed6859074b2050b56825a5334eb0eb95325504a5796d7075c599d016a358fedbf5fb750b5967e92bdca1744eb8564d1364ad6b5d464b2b2580c4b46723 (by decide +kernel))))))) (s 115 (s 79 (k 6 8 14 0x55c269a57827ccd5268355b79aa771c7304fbd164a2b529a164304fba96635da4dbcf937cf1ce13848582cb1e83dd8eee3d2f09c2d543ba918d29e33352bd2b8e4f8392bcce94e8bc71eee57aafd705a6ddaf1dc49e2845185f8e46234d4abf5d3c6fec315a2b70b52f474a944caf349aa5240af12072004f16bc0e8e9c2bb2c7308910bebb1e03058a46c9038508c185d3c1b67f331e110d52a95e63340e674af8352d06aa2752c74f69b8595453400b9c2b35b51d0a03d25a9b8d4b0605fedd219c976b81c4722930798044720ab04b1eab1c0749a5a5342c1c26df310fee22574ce8d0b0b51933 (by decide +kernel)) (s 83 (k 6 8 15 0x42d15c0aa4d36a64eab2a3c67858ad53a136b4c82a136e1d4968aa58985ed4f50bc1546559ac0e47f973cb7d3e383e2eb5a91cf135a0e6391cf135a9196668a5b3305c3e9fc5c32b582a97178a60b65c5c6b05026eb4968770bf898285ea44b546b5c8d060e37dbe565bb7792ecfa84cc6dba587f6daccc09e0de6c659983e4d1016672ce46436db876bf53a966ed4e352e06f27528cd06434a98e5ab11d0d929aa2e37ff5667078df598e321ea63bc2bb3252bd0baab83ac2b919d3c9acb35b5ecb3437f21a6408864d6bdd6dbb372180d5488d7fab3796e0421f2556460741b138e7eaca342c9af922a04e400dd9f2536a2d5241f37e530182079cd8e01345aa41e832ac799b3 (by decide +kernel)) (k 6 8 13 0x15aa716f83ab294d12cb1059b82be974bacfaa9785b3384edef370f25d8ada3ed895cce2cc874903f949f848335439a9a92ee1538b321fad90473a6db44e3c36783a4a5e8ddd6b9c2fd2eea01d860464b95c799d32a72b59a54999514f69a1443a3cc2a76bc5c93793313ac00217986878988cff798cd62d299563919a94c992ae0ebc2c47c9e4ca807189c93708f329ca85e6349e0f9695676e6212afb262398313aaa03499c99cd6166cdab (by decide +kernel)))) (s 119 (k 6 7 13 0x4c82d1ae2c1d86d722ae960ed8fe24a70b0933993e241a2e970db67a185a674b2ae2b243df355c280b868e8784db2aa64b68eb9cbc69dedb2edf6b9b241b17c3844f55d288a65b4d238516d266d59d3 (by decide +kernel)) (s 79 (k 6 8 13 0xad42aa0ad9a8a76b40e57a0ce6b578407836ca277b1660fbd279263c1fd68b446c9e862b40895eb6016099545f8feb1ad57cf2ad4b3b65af7aa2d54d27cd05b0c6759a641a4168ff18d3762139ac49f745ad7e0ff2bc34cb0087cfc9878ff207957ae504180c569d1a509ce629b6daa79b7b8079a63d070350f1e5e4f8676e473c1a5643849463528dc463a3a1eb9c10d08a7a7ea40f03fca0f1fcd67ed6b16e00615aa5e8d4c969f725ad4f46bd38b25ad5f8aa9c27469f38a7834a98301aa96270bd341b2708c5b78224dcad88c97a615b97490eec48735a21e9a2dc181e83e6408514595605933 (by decide +kernel)) (k 6 8 12 0x381fb7d475cf131defd7a4a1704cd6eb25200604ca9a1db36a7cd5646ab47b2d137342719964675bd120ae615e6b21a0421a043e7e54961866686f324a8b339b97c72468301cab7095b935e090070ccf71ad4cd38db323a2ceb218e68eab599a375ca0dd43334c0400ca9ba800aebb4d98aa34202db5a737e981314dad026c580cab5caacf3912aead4b180719d6433a608e60f3af940e5583081cab95ce383ac464744ef4223273221c16e0c0607f2aab7742688b79af5227d4993bc8e5c65545b2b8a3fc67582d05a43b3489cc8835e2ed33997c192c66b98d07695363d99e30190cd98ed43c7307e0c273c9701971144559299d398164cdab (by decide +kernel))))))))))) (s 90 (s 89 (s 107 (s 69 (k 6 8 12 0x2b4a8fdd051c522dc1207b191e05ce48f3daaceea734454d16cd04bf91eda139a22a7958b345af48b5bb80ba2e6c37cdf0b974c3692fde8654ceb0ae76a014f97ddc00b7a4c92b30bc1d6c0113d061a22820c46c908d5664534ec6435ce51041e73da630b3e237f515aa4d152f672e6acdf6bedb4df1efb44e443e7497aa4e567cbee0b6b959f1f985708f7cbe1b1a0ca9b65fb80c3dab528a5d76d336ca6d2e2b3466d3ae7496ee3971629395a93b2ed68f6cb852e85c7995322c6b (by decide +kernel)) (s 57 (k 6 8 12 0xb87aa49baa4c420771e50f162cc8b3c91e83a69e78b16675ca8703d8f86a359a5dc684c050f4325148b306dbc9cc58c8b51a4a25c1709e176b6722c96b07a051a7c59f386058255bb26cb8609fef4b6b36833c827cb2b167caf462f25c0495361a44be6acc127c65b97913f2e19d6a34f6df7566b941c264a5c12ae342e6f5c3618562aa37098cc73c3cc9d7ae128bde7cb9477913fce3795b24030c81cc767b5a00ab9edbac59a0c3229318b7f2f9436e1fe149a6d92c2f05cde98643 (by decide +kernel)) (s 51 (k 6 8 13 0x511cb97c8f1cbd8f8592d9d52ca5ce216645e2e37914315c3d72b9e2c599d3f351e2e2a178a5cc986b70f11c45dc89469d61e54feb25c3e878a478d302cb69ed6c953be6c9b5cadf9b52d255ea85cb5a5cbaef6d095a5cd99de5ef61a67daf8f2b7e7c59ed95a07be6f956e5c6660bf3a00aa559da9577e644cf9b664f84adc86d1ed9c2cb99168c9f847932ed2c46203d8e9255f19fdd5324c4d73f4ff3672e74b6bb3d32c1e3cdf9e56831ae928793a2dacca585bed22f45ae65446192e50cac59a2d2e5e445f356e8dd779657a01bf33ad146ef61a3ffba7e65cd8695354951fbb2a0e86c3b5c2a269a61f7abaf23b583fca4b5c8f364b0d61d144d7afc94b044f42c9133df99f31ac2b (by decide +kernel)) (s 121 (k 6 8 14 0xd5a260235964857173c4bbd16c3ca79b6d3231708f369b058def3ab8cc484582db3d3e1c9856c378b7acf6892d6d5c9f1f088b19ac7b9ac56cec82b75a61f3562c79aa25f18f5c4df2f8ba4fa6bb310f2a9b247949126cb8cf39a0f2bb491754f0d52236daf40f1d49e333e69348f06ab5b1c935f8b7be26b50122e8b3da27ecf0c0e7cd96eb88d5da03e190d62417118640ef95198d0763 (by decide +kernel)) (k 6 8 13 0x166fd742e742a03c53ac53a2a6237085cfeb148b745a8d9ceed44260901d8c8b549e72f166c9801b78f166753b6c7c3518280df101ef04ed72e751d7bd0e0751d8d53f7af711a5cc3f840f2b2669350170c9842a658f0f6d167912e5c072b166c3489978ad9a52d9a71c440eab8900675e6d54a937a59b79ff22e6c30ac124decfaaf5dac338e2bf21d9926d7bcb9f2676d8f93ab35ec71cc1223499a92ce5cf54c2913714827839301b07ac36f9ceb05cbc5987bda7c961493ac368347a0d81ed324d305f59a79bbb1ced3a60f5953f5b18b8a75a935da2b25e591239ea98b382c37af4643 (by decide +kernel)))))) (s 95 (k 6 8 12 0xb816ed9c27b37ea69abd9a6eacd66d9362c2b8792d788f0b93440508b7dee85d932182a80226dfbece27d1c1025c04eb7201bf79d58e164c1795c8db6e1fa754e5f05b663bd5734d572e72385e94f9ce164702e1f5799b1242745a8b58f64e8c0b6ca8f0b256249b649443d00578aa3e1d332670e52225dc58c8f348adfaec823709f7ab309acb85e888ba665ce72042b7eb09ac5da546122b8131533e19a58966fd6c9c2b27834ad6688d32ecfa4c0d7abc8831e53cc78a5ea54ac7f59edb5e1a3732d5f2ea37ef8a27c5e1a9d067b54f3daa7912331dee832451b1a1cb9a8e29de7cb8fc5f6177549970d4e8347c8f237b4c99615d974cc6b (by decide +kernel)) (s 103 (s 57 (k 6 7 12 0x6e715668164a2dc8739c2e959291c5be11b9a134db39c264ac7d6db0cc78164a4316603c564bb1063c93e316a4c06b34522cdb9acd59ab354980c52e14b08dcc0b59a031c23734aeb9e2fdecb4725a380f66d33567062f93e359a07c5c221302d29a28ad7a0a6698b702d46f943f2f8486a091f0b182dc3cf6bd70cd5038d0a5202eca46e5933 (by decide +kernel)) (s 69 (k 6 7 10 0x6ce177c8223b7ccd30af95b8137ce037cfb39a328846635acd59ab344777cd0bacd13f24475f3018164b78f16e07c55db442cc2b2516e070da2ddf98d6c5f28f76216fc9e4b73427c9e4f240b45a09aa6c58cec0643 (by decide +kernel)) (k 6 8 13 0x28df611d17d8a5d2b19ee2d0c8eb36c25714d0f7db23669d8f456a97008cd2b4c881ad9509b384d3689c6b51d9699cab3c288e9a056b341b190e9385cf9612bfac1b3f805f8a2c0390e532704476cb9ef8dae604d1ae01ecb54e09023646b3518d6c58a66be5e8a2df0884c12c78b7019ed7a73c99da8a70f97e7309a280166a302d66acd7e6b3406b3566a1759a0302d13cb96130ae368d7596503c99ee4d395e13f6637bc5f87b5b9857a4fdf97e134bc9532fdf7984d53e298d68cc5223080db7e25ca0e4617dab9e4df1453271660302c113c835a95f06d9ae00b66334f2f469b73b25bc55cdc803026d90446d9daf23418d6c5b6456e1d0428b3abc5325be427f1c1b20eaead566ecde823c1a2de478362c6ba5bf9d48d67cd2b15ae78b00b51d33 (by decide +kernel)))) (k 6 8 13 0x10695795c5eaa3c8cef21b2b5028ef23b570bd12c9e62c69b5eab267466c3b573ec0736daa4d3c13253204fef403588e269d78e3d38db561c2f43483fab1e2a5e8eb9fa72e1463c6657236cc9e8be28772a6d97eebb6c6395c8d19c29ad2a605d658facb53a80c8ecea341d33ac9ad33f59e3d36607ebea7cd96d64f03cad8b502b416070aa4d4e1739273e05681453325ac70bc954b058f2b589cb3e7d58162abb4ceb47adb6ad75cc8f2b79a146b87c25a353b5510345b4107633492d8a0c5cadb0a9a1aa74b4685f5643e1933 (by decide +kernel))))) (s 101 (s 63 (s 127 (k 6 8 14 0x4e56f0ca90964900d5bad570a24741900e5b5c4a14eb867e394a5092edf1b2bf76e4d557f4e8b924932cdd65315c2cb73afc6eb748afae65c3152a45e294f12dab24fb001262baafabc62ff5cac66b2933c61bc2c8cc644b19252aab3205acc260ad02649c202e23b14e64c6d915ae3c2c32e59523a274351ce48b865ca0065130362e15ae05d0e528caaf17d8d94b17436ac56a266829d57a37553e46da66b8a26396b97380a5220428d5a9364a317285933cccd763ece9cfba25c9d5b814dab61de4d699153d0b942e06a1f4744e5346c5827b934b94271405a260eeb14e34ad6b3ab3e932d8a76af8c974194fb334d5c0b7573a072f135264d3533572e06ea396a28d81c8d95268576606e46e675153cc66cb09b803485409adc6a589783 (by decide +kernel)) (s 115 (s 73 (k 6 7 13 0x34cf058b05860da606e3ecb5703f149a8372d94cbd476e9c703519cd03c3b9906d61d25abb1c0946005992ba99f03baec370f8aea6cb74fcbf2e37077db51dfee8372e89bed8389731be5c532c1dcba18cdc6ec5c16b962be5dd08b89b75342dfb374dd4c9c2a9791b533cb127ba92d2dcc12b426675058a8b0070be964eb7dcd73526458142814d755dd6eb7a5015a66b81b8d4b (by decide +kernel)) (k 6 8 14 0x1cb4011ee2ccd6b0bbdcad9282e47b8b35ca022bbda3395c625282d14f0e2e58734f97998e58e2ac7b18ad085baed5ad70e2a428b2d445c00c85055cb41c8d4b058f4af0b35d8ac61993d1cd6c86afc2972ce89b2d1c3bf2e14061ae5c895f3375cd001660e378a822a32a97a269b64f55a8d73e1fea4a4ce474344a2549a260b6ad4bead16a2d52c7302e9c51e6530149d0faf32eb6c1dcf31b076a7997262769a1792a2a719c8ed2e7c173ccc6d03270a696a70b278a6fb409c2b8fcf851962658af432593b8aae07638433854322166a3 (by decide +kernel))) (k 6 8 12 0x835c3149c5bea5812b977782b9556cb57916836aff00a4ac3e9b161593344a6643e5cf6322e15c62fcd4f1662d4538b246c2ab4ac19a63e9c17ab06cea3abd120015e7d7e8e4f27ab51d0e9796828fd3cceabc823de8557a361933651c8061c28044b1c9982857759aa5266c62c261178302d06a0db3c2b6bd169970a7992ee423489037e6c926739bca9e1c61ac344c1dc765856298a9af7963a2d0e6158178d8f4b9f2bf4e5fc5e91601694e7919e5c8e6932e9c6a591783d4a3751ae7eacc8554fd0fdf322b5cb9a7a90aecba5c117a6499b9c549b8a99308afcb3ce64f303c18ae8df9b1639d3a270605d0d6b (by decide +kernel)))) (s 69 (s 115 (k 6 8 14 0x2f375e1b8841b1cc671368984dea23b54168a24441da7c3920bbcc8cb2bdf13e371c961b4894419b044067b5416fb5af83ad3293b60eb4ca393c4b910413ba7159662997c63341ad7c161348bc535f44f0be58e2d30da64d01eac79b11168348f34c040e423d57335802d81bed724d41dc6b5a6d93991d428a4ebdc63cfd3fdd04afb77260ae46a601c62d0045b1783c6afa2630d5288dc2690cc76991d505e374c6496c360fc640d21e731e1749ebd332322e92cde1bcd39d68a78266a18b421d25ab8061c22d91616088364c0e898660b4c91723c1d8e18211e7443698f0b048b86ce3c46e0bf9a629603abf4b10ce3c51834c23d8bc18b3 (by decide +kernel)) (s 127 (k 6 8 13 0xa98a828ae89314dd072b390502e2b2a777fa917f5418b508f988e93a79c9538adab9499f22cfdb5d6a9f12092e2814f2638f020f3b1a43900a80aa665d8d33c5fee3321f3aaf138b44fa7292c9f364e158cc6d13966c9cbd6fb034c8bc56157d52f6cd3ebe56cf5fd13dd528ef2c1ce243022151623afa9e28cd3ac94ebd7d96fba9cb365b00547f6a3da744ec69df34bdad9a6ec544d8634fc6298a11b45ade06eb762e182c3d0bbace6aed9ae9bb64c6e479a1645baa8d918cd42f0cd059db3273adb2c3f1fa416d9c3368460b4c5a1b60833354cdc70ce455783 (by decide +kernel)) (k 6 8 11 0x32d25f8e36561c2e5dde4ae7bed61d578e00ae47bed11d7dd43ed41818baad2b44c6d6393351b9798c1a8df1b2f2f5688d147515341aa7b9e83aae1596c68a10038166458162a95d784df1fcf938266f35f9a288dec5300cb1a62b501a4471734eab45bac9da25c16c882804cd0b05aaf0679c2e488e15f8a5e2d9a232c32cf319afcbee8c81fa5f24ccd3859cd2608e6bab71ea4539434d8b22d6b (by decide +kernel)))) (s 57 (s 71 (k 6 8 13 0xc916ed9fbf10ae45a56d37cf715798d4a5e5cb07f5c3e4e473669c64598df2217bc9d7799ac2b5ac32541c9df05f822f990a3aba7cb4482aafd413a3e623f5b3fa5ce7ccc729ca47b9866ce63442bf48ad20de52c397e901299adc783c61483683af1ca0a71590e56c72c142dc3c10ced28033a01b75e2b05b10e1e4499c1dd6748f80180dbaf159e7c02bdd92a7b9322c1965179a2653203c1a0d86ea6eb3a000af01c1d8e06f35cbdd78af0f63dbe561b8320eaf2ebc563356fe9b07de705c30599018b3a2de64abc2c2dd3c1c5189ac4b (by decide +kernel)) (s 83 (k 6 8 11 0x136c125740e5d092716fe9c5481e2c59a66c7e92a30c0b0db778e5a8ccc0128e649bab8c06b372273c8c369119bb0ec65b6ef1c91683d6c0da1e29a6b9cb0a9b0d52051c9f9826e306ccd4b12db387929114caf53c9ac56b0c66e375db833e6a406db71bde6f3558cfe98df58b0775aedc48b221f26bb192b919483f3437bbcb33257230d725bef1c3cb1c8ccd4b12e55d6e9cac9f67919d643 (by decide +kernel)) (s 91 (k 6 8 12 0x5921893714a5352f92a052b7b0f13ee43319ac2a37267044a4de4b91a8d6244a57666a34a9dd01f0be500e689f8b048650b88c2b5ac1355d121590f4639e1a192a68315a05eab8520219e4fbf15def3614fba664b41853735accb8ca9e99b1a6459fa58607fa629c46593d97273ccdb24dc67dd8609f4c971cd1787bb190c32a7a6529b0d12793e7b3434a38d09eed46e67dd6b5ce532c54581599bcd41a335ac54f2189783 (by decide +kernel)) (s 103 (k 6 8 11 0x6e5cea78e752b8b3ecc70928cd150b92c2f149884a36cf4cc4725478b659672198d86d9c3ba2d259659e9990e6be4e337a52c66ae5932144fa2eb5b942ebcfae1499a33c548286916761b24cca9c8d12cfdfc95a02ca9a8d5a34d9fd3edf5bad6c59a45bb9257d68cd46fd01ea36c10cb6d84ac1695769ae4cb6ee5c684e17121cd6b5d33c47b8ae5e65c9bb97d9310e167352b23d8d94e6f17e94adcd336638e15f295e9aafa543371a96b58b10b06459cf2195a38dcbadf391e6a589783 (by decide +kernel)) (k 6 8 13 0x22e1f0a7df8aa9c3c7a534ca173a0aef220f865e2a791712397c440910988d8021c8eb7cc1d8a98e7910ab5cc9933c1a2a2c51968d376605f8a9f035bd1a26295a9e43c1829943c215c9715293cb920bba167eba00a6a48c5483ab3371aed0135637566ed44c81d062cf0654c4b34e1ea9aae2326f8b50887eeb8b71b98c2cb38423aa64315b7d55e29194189f19439572db54c8665b2528545334d6b0da25c36c50b334dcbe480c0b6ce8d5ac0f440fc60e95191bda31405a3362e1e3d0b21b649bc5365cbfad94cfb3da5ab8b3e4c1625e0eeb (by decide +kernel)))))) (s 77 (k 6 8 12 0x1abde8c662b3eec309b55f40e6962b52c13e6d96cb57833af12134efbae13489c343f1babac9513d0a2ab353a9a75aadab07633553cd4d6cf03c2f133c8ad151659a4d23e26c634c2b4cc9f01ca5945ec6a8d065b7a8a7b5e2b3952c861980e51901d9c668ab95136629683c18962b7b5068a2f5592e0f6abe8c874abcfad52634f998de2e16e8c9e2d923c71a29f38ac69a649324cef9a8ac6ef92f57f3179bac9186c51118767b2daac69a2689f4441511e8c2b3cf505302f8845421a2d0ad92d7a264bd5634d32874cb0f59205ec2bfcb853e0625da8b02fe299ae04ff5cae07f5e0d6b (by decide +kernel)) (s 71 (k 6 7 10 0x2e44325c9922ce46957b4898f1ae8913e1d8ffac296b06d5138079a9719c163d4d9fd9a2418a53fe9a3b444d131a61900035c8e14f11e0d8b8ca0f61652b8d3043b965878346625a242f22449d092d10ee82a682a66f0e729729bcea47ebeb2c3e623a268d17f5009b60698cc350cf9c2a311688e2bd192628162f3a0501a24669d6a588c171c3c42d6241cf0643 (by decide +kernel)) (s 73 (k 6 8 14 0x129500faa2dbc52772b007e2a56459aa67dba8058b22e143a9ca9828462a919896b926e1942e05ce69379a71c8b1b664e75c8dc5ca92674c321b076c916c9bb9f0a4a4dcc72146b2409ff1d48b78a138676322e66c9556921f77573d9e19c8aad94ab9a802cf9d217634ab98d1e32d818522e4d0b52c4b21ce73245ab6a1372017159bc46a13326a3433079ae29c78fded97115b0e1984d64fd615999272e3372b12f99ca3191086e59926ee391c224f295719e5d5c64c122178a9e258acdee587351a479258f4213228723de01d68588d6b (by decide +kernel)) (k 6 7 10 0x1af7733e28779ac8fc523e6fcc98c87d9aac521c47c8ca9fa58f22400bf5a2da2e158290e1aeb9518170bd73784fb88fe6a8d9ab3c275d1391fafaa8f9ba277d1342c87e34489d10bc6f77dc56fbbcdbe7d68cd6f7504f982c5643abd92136f8c444d16a31889b8177359445531615a24c0f72cd570a93c470d530b21dd7a3 (by decide +kernel)))))))) (s 109 (s 79 (s 57 (s 103 (k 6 6 8 0x1e41bb24a6c133e20c6fcdbe97ad4f64a97e5ebf9033cad6b65b9de69f980a7ad6e405bad06e047962ca6d971b6c90b3ca003a96a3 (by decide +kernel)) (s 131 (k 6 8 13 0x57ce1395b8fd742c182c53d2c1528f963c5305058a6acfd20bb4ba4a6858381acdb9fa1e93739241a7334a2cd7bf38c1e843fd1857736ab4d7ce1de9344b60d982388e4d749b5df7bb08a7a5964836d8261ffc9a6e207a95a7f7c263aa70096d4d15a89340894fa60d06a584d6389c57b9fcd2eef5c48969d6d4cf69084473dc06bd3db8d18b72fd44e4b4b94b7f804d87090c072b606973324cd09b6515892d473719f3 (by decide +kernel)) (s 143 (k 6 7 12 0x8505788788c726073859afe58bbbd04c4ed3508cf870a01b85b976311a49c2920cd214961ff32e75b4495b6c5710f54dd76ce09a913ee808e5ff8031182bdd47f782396a5aa4f86352ba96795acb27dcb2ecf46af349b342b5791cc776430614058d4703 (by decide +kernel)) (k 6 8 15 0x1e6a52e75cd63bb21605b324c9321b1325174604d527b70f31b395670352e56c1d0f9ce14e707632186d73c36d811a6606a1557750362d470b606993558e4f825d96494273e16d618bc61ae524d4bd2d15cf19b6ddc10119f349b4cdef6554e7acd821185623656fd75e284a59ee5449d4c4f053e7e54b70d36579b8ee4a10ee999adad1208c25b342fd44924f79d6d59ba5c1557c35e88cf3c96b9fe5fcc96b8f36bd1899af731a3166b589e421b2e3c2597035ad52c70bd18a78d724e5450162f566990acb9a2e3e4b584d61badece88a6a75e2b7b1d290fd5b820a179cf161bcdb2f2f2b81833 (by decide +kernel))))) (s 63 (k 6 8 14 0xd3d464a5329a245ccd33462207ccb327061165659cbe814d43ad466c625a29edb5b1897ccd79ba8718f35a4321e8883c4fecc1c0b59bf37e6953c3d89316b592a6d1120ef19f8901685e0ff2e413d24b9d2d724f26bb5276b5169c0dd99963c79d913e060334830bbb25e9cba4bd311170b0b35f38037640f2b01a010ed431ad5d0396d921d840dcb980d938801ac483a9d00202d4066236c80dd6998d71c0ec6a3c51087abcd494884316b5a2b16b713f8ee7a95c45abad72f9592d8cb98331ac56cf0c68f3ec8ad6a4337ac1f206ea5fb224d66ad16680f206fd921c337ac16ab81d656ba97ecd562b40f155afb2a0870ddeb31b3c31b0331b6334b64870ddeb21db97ab4480a7cb155ded86ef5e2e29de031a86ea4c57d50b01af5b0b553ad41ec71cc47a3 (by decide +kernel)) (s 51 (k 6 8 14 0x2d7a844079ad28f882262f950029f1059321b4dbbc8c59b2deefa043e53221ecb91f99af305caa49f346e2b46731607fcdccf3763d29ad634c87ab5e43d46deca538af0bc02c0c969e5e8b4e4117497a766640603442e5698ae1625a960aca2106ea5dc8760ab96a20f0bb1a8de6b2529be5899234cd52823452e7e364a822ebfb418f20c9b1a0c6bcca9e6f86e22bfa2442551c9d913176b0de6f02f99e2c10d1a4070a04c3a49853ec07334a2d21d9148d7691f5bad17312552e0b11f8d9441a7a989224991a8d29965119c05b1f9b7f6b9e21b205f3321f8d90a4898b1a8d0b9562dae4724a8e9227a28d2280d819ec683b28583c4fb25af12531c4d35b05bd0314319f305cac0b46783 (by decide +kernel)) (k 6 8 15 0x206f9f9469a2f28d364da972b843f3e0e5992b132658436489f0a4b0321dd78a8b95af72566086cd9e458d60cf53a58dccbe534879f56ad37be19b6480a83382ca6af0688c7ce5e0dc8b8e6137041d03648b62d6b6db0796e47deecca9a341ce56c5817ccc926966e8cc92d911ccc6819b2852901e25872c817371a65356900d6c5a532c907c89edb3179f119daf9c296fb50bec68a7cc46534f32c06e8c4cb108d6b3cb03e10e066b4479d1487e7c0ac0bd1dab14003c2e481af7c01e733155af15c38364e16258cdada04e5a7c2c37f1bd6c5caf7b05da69666cb9c60c5e0e0795ca97772ed404cf044186d63a00510f5c0d92c04b0b89abb5eb829531f9c4818621c93fdc040da8c5e0ec6a3 (by decide +kernel))))) (s 91 (s 57 (k 6 8 12 0xcc83779a53506a315a590af46d923c73e7c1eb5a532c964b2c33e65953d066a4594d1c96506a5cad4ae0c8be942baca0d863ccc7e98295a7dc0f50e30546e7dcc01301b27d9d0e358aa81a02189cb9ec9ad60b242b5849e8ce1584124f5676fd80bb5ce15ad7a3118e41be292a33c5067259a8df04996601033f49a4d58659b73928d78aa706725ab38556ee48ca965953f4b64950d2acedfab59f305662b2f2a7ad615e8e8b052a5d3cd5acd25359bdd2128d59aed53e8fd2cd38b8772e50a72014b519174a995ac2b1dec2c1793d460ae4a75a52d0723 (by decide +kernel)) (s 69 (k 6 8 14 0x4cade5906e94d940f4642d6c903d6867634d33e217cf2310b7d1364b9ef963c18fc618ad73c36c37f3a24a98ad75b03566c302cf2e34918ad4fca72e89f39c89e0f0ad94422c3d84bb1cf94b019c0d6bd1be7320cf16197a92d60b61063594df3a214764f3050fe18b1e325123cf2b75ae7638f73e6caa7e52321cb6cb177e39385ad95c30e072b44f612b436e739a03795a2329aeb66bc97e24703acb9c4e7ce72271591a0ec6a3 (by decide +kernel)) (k 6 8 14 0x15a806f1384d1bd430c26b09acd64e87d13b1ad92525f1b0c1051989c94c73522c6a32e7ca8332a3300be791d0eb3140623e77c880ad8b6593e28f8eb42b2a66a392a6fcc172a2ff499cf9a3385520ccde232b49b32783751e3726536a8949bf964622067c29a15ad7a329b2c0512a6e0cc546999272ac125023391e28332e739a6e6791430529b6329b20a9ca89c19204b2ee43b51f2833e892bcd94f8e7b2b9f95e321865364f9a24a0f3c091d8d4744e134794ae42925e56b933f64467cdb3279a81b1d968e2b97bf30a44fb816e582dd03072eb6072cfef859e03015abc07e6a3b1e8da6b27c77de26c94d25747460cf334accca6c9f959f009bad2ae8b689e2b1fa384d0d468b2d8d0635ab3 (by decide +kernel)))) (s 83 (s 63 (s 121 (k 6 6 10 0xa546482dafcb9fa063a372e60b978532593b961b5724749b51f51b120c125b679d821abc6a44d726f5b129789d5111fe972833e623 (by decide +kernel)) (k 6 8 12 0x16b604fb24644f239736ca2d8e86536409eca54db694d52764cd69d30c6c7889649b38332e6a346556fd6f1b54f7588d538964bb65c6eca23f4e299ed6c48c4b25db264ecaa32a694cd28c2496673c128c56b00ef2a2321e2925059d460ccb9f3345b4dd959549d0d1c2ea6803a724418534877cc45062f3c54763126bb48e6b418259738cc9f41802d1e468b419e5744c46bd364198ae5f23359249fcb5e80b3ce5792ca06720eb0c86639e5eb98a3498ceb7a61c327c0864f0a6565344982c0cef5d8d36bd300e7aa91ea46e58cd19b3cd881819df0b497f050c523d6699eec501e8f9c2d820cd338e090b692fe1904f5d8c47a3 (by decide +kernel))) (s 69 (k 6 8 13 0xa0c05058e6059a4000d63dcb1262364e0c19a3cc4680938318bbc893f2470a11cf33c80819d68ccd82d146689d6bd190dbc90e50258280c19bd60352b8d723c856daeee5d6b1ad163d2576c7303dc68987bc8fa3323e49515ae9486f58f06b3e63912107127ac833ada17b91866ae4c35215ca48a6be64199cd8393a9aa22be64280c60e4c576c594d9591ca5b6ade45af70a724331e74be59906759f3d86f5d25cf74638282fa54643072381e5608372232d2ca962a3414c5a804f6d160cf3982e08e7cd12cc1246f3419d256946258e514c62b75ca697771e560bd6c34530c427858775c0689c131c10334608c48e1139ac5782c1066f5c2e7877908a033268aa2158b1ad0763 (by decide +kernel)) (s 73 (k 6 8 12 0x4a55cb6ad65b408d2e455d6b0e60354b2a4fa9b9ddcb2f22e4633598a7812de2363d183d9bb295702db29993b968b46b22d26b9e003bc8116741a8f1c4936e54994e54162ae5f96736ce83c72f6182cb54ff2d842db7338cd52d061cc7327d805c1f3616b6c0ae4449a6399a0452d0623859498b1b09190d146f4533823cd876ba782c4d7acc63c52d15422a81e68a7dd844d9a0546c91ad0663b19a5e9278c91d8795a33 (by decide +kernel)) (k 6 8 14 0xac83266a9f60bb9ed25dc32d56926b0dc94f15ac2b2935cb41d8c39c2c2a1d8028aef76971eb52d140680b60d20ec6234515ac172831bd2982d84cbd3c8f88ac3403597346663b1b8aa7c1b44c9428359736c97789a612b928d173466c391b236d9d17ac8d129828d2edcad76d8cb98339ac46d9ca6e563c6c90ec56d805cac7835966b284c5d65fbc303b8843a8eb2877ee2306c3321e282870a9833a2725c0d6cca48b79c16e4f7caa170b62e9068986182957a184d5bc8208563953a27238593eb2e41ce416d83ade2363c14ab97047a95702d94568b88d6b518672fb01963927ca995742a049e216b066cb4321daa376ccbd8feb61e84e7cc87a3 (by decide +kernel))))) (s 85 (k 6 8 13 0x874f8a11a236c6832cf3712e6b07410c8e727d93a57ee4153d78bf6cbd8d074cea6d51290754d84195305a53798943cb1e534a9a8e396475c261c0fd4b928e99e5645a674f6ff05b83408bcdf0e0b54625b6d93c199108d84dbff466b874064d6f35cbccb916db61314446311a236c799caf0b067d5ea51b9045d49aa37221031cf33220d123aa6c20c199a72f34b97608ba6685b6d654a684a71209f4b871079ca81f67e86b1232f5e342b7b387c81103d1c735acb2251df1c7b923839165605ab3 (by decide +kernel)) (s 95 (k 6 8 13 0x7953f4f0553f28685698c79d671b98c2c570f648563992b188f168de6984d538a656d9aaf59a66d93e18c79a24d31df19c142dd2ca3e18f0b54ce584576047d582bde5354f1ac5699c79b660edb506d5352457593194d82f0bbc9def4b7b95ab0c68d6d606156311ab3c54f4cb9f2bebdb307e2d6c926c15410a6e25d5c560bd7e243cca9794631e79903d5859849392ef2395bd4a0bb833a2db31c8a2af0a4952c4be336daa7e518cf397c1785d93b55bf0899c2656235c637d94ad5531242b5b1e548db305be6abb67eb1adb225e09b38523b276b8a25dc68c17eaf45945485c3ade992f4a3b1e548cd2693ae069dea4d66b003c73f7d9c46f5e8cf6a37aeea7d8fbc6b56783 (by decide +kernel)) (k 6 6 11 0x3658fc5ac7a2da620d29be51327d60b5284bcdd280b7aa184b70f4339995362d06a32e7ff5d335ad32cb4dccbe5605f8df1b6597f5665d0b (by decide +kernel))))))) (s 103 (s 73 (s 121 (k 6 8 15 0x106f9f94cf7dc0f60b364f3e2529294ce6995873a4f100dc8f73163e57c893cad26d46338f00e27e2d970f8c47caf94af2f91b8d0689f55aa27926cb6aeeb66f8e56f2b4d46777be5aa9e3d0f2f981369ad34382bbf498df024e4deb9da499a3f31e6eb5c895c92f7d55d7d5ad6a5baa5fbcdcdd39ce6a55d433aaf15cb8befe66d42605c956feaec9e32196783319532b4c4faa5665975467aa8813eaf5c8c970a9f8d961119256b24f0d9894e99a8f66d904dda71efddd79ba51c9ad7ca9453f89cb8a44eac6bc0604c46e5ee5f920341827c23092d9da694e4e4b4423b5b7c5bd98494afc3eac12ea8cd59a8d8b (by decide +kernel)) (s 125 (s 57 (k 6 7 14 0xa5b899acaf0b9666f85755bdc6d596529ef3a5b4b64f95e1714b4da6e14c235e0b9049b8d66b8327bcd0b05a87d978a170afe965ae32bc2605a2b80ae73446290ce6c8cbdc6b5d2da5ae3c27f5832410a3124d7780fcdb7f3915d46ca3ce0f5ea973f480cda94a2fddedab52c4b (by decide +kernel)) (k 6 8 13 0xd344e7342bd80e6d9a482f5aed9acaf09fad5aef9b67fbe107715b59fb084e5384be253b5cac2e032ce126b46788ad6e60268868f6dacc839ef5549fae1419ac4c2714e96e178af95c6d3e6a37573a1f8b515bdb384d0bbe6b3693956049acdba9a07c5ce15a13839584deb4678b6a8c68910b21d933daf459122c897d493c2223c71a9335b358cd038f77a91a14d6855ceb792df2faa4b8f09e568ad1f3be6290a2d5804f990d66d6dacca98a60b4f98962af5c7acecf313e7214cacf965ca6ab51ab3 (by decide +kernel))) (k 6 7 12 0x3a88d4a6e5c52a484cc6d934cfd59010d6a67c9a1739426dc5664a0732467082232c781d59b56259266892a7e11c213c6f84bc9b260462c0605c240f408365b816cd5af16a0e06813aaf134a034a086fd5cd600c9c214110e1335adde3203566d590e72404a7265ea96be4bd2724312a66594552493822d11b925690b566a3 (by decide +kernel)))) (s 85 (s 137 (k 6 8 12 0x454a1211a27fd3e5666235920464d944854dd7191e22fa39893c62b4cf55ad67906e047952c58bb50792d625c38529a7c8e737c97059b449bcc0906f70e162b5850b2a588d166ccd0b75bc3566ff2de94b5cbcde610b3ca96caa414cd2f5c59f24f99ed0219e6b554f918974cc931dc92959268b92409b2c77322d68cc46ade040b4cfc016f529f2312d29f240fd5b012b05a07ad62b48685ab3 (by decide +kernel)) (s 57 (k 6 8 13 0x12df2e3c5bce72f16f63c673669288597e1731a95fc58d067965b0b2ccfbf8f17c597c5de216832192de9a07b394d86765f820c14265f85dd6c78d700456779a0b342c0b25038979db678efab9fb9baf329a8567966058978fb14f126519d32224b5da25e470af5fc98856f90d33c8701887cb365cbc4bc31cd29b29815ae385c193127e426893caf97182364bf2dc9b73e554c73b2f0931d4d91c2a5e382b469c308d3e660b4f87906f95cb36e6db64a42534278c37cbf1cbcf8793e6b396e7906679ca419939ad6b75b3ecdc2e3fbcb59b60676aa5359ae2c4d70cc329412c169f3c544808dabcf2d28a5e1041042d2b (by decide +kernel)) (k 6 8 14 0x7dbc78b706f891a3173945e84b819cdd798d00b8596ed7f2a161354b7f2cd6c326fb3ce799c66cebcd064319a3df2f0a5875b07cd2b8cb6d25d831af8cb5f8925d830a6b135f2cf9994d43c180a497d829b8b5c9664bba9ac5b5744c4b7cb135f8be379a291660cf14e6805e78a34c0b3cf9dab122b699e2a17ccce683792e040259b89e6537b1a0d798d086798e14d3eed5a20c2085f2d5364198ad6e10cf2c5d1345c3ff9d168bd56044b7c98b1a6b594d40d9f2d16bcf9acdbbc796a37002f019b6d21f3742d2b05cbb20752c4989bbfe2d53ec690ebbda339a628335e625d939da27b5fb9c50268cd932dc28121b5e89c26254f12ef8412b9c991aa728ad5cb35ae89ab3 (by decide +kernel)))) (s 69 (s 125 (k 6 7 14 0x636706e490662d23c233f067ccd79a24c1e5c69912c7bfadc2fab2cd254f12c69d8d1aeab3f168bbadb9dd5da81f1b7fab31ff65dbf5f99cd7e352d4062b589b3319b97b37f2c6b066b340b1579be583795b1cbbc8c0640d81bf4e89bad06e8c1ae1f6e34e06d776a09b75a53ab52c4be1acd95a0cc6853689a2b81ac7bca5af42ac966f9a53257e257b188eab (by decide +kernel)) (k 6 8 14 0x497c89fc962dabcdb64d35c8a7896336bba9e79b5726832b62d6b6cf16367f95121314b9f18d942796dcd76d9d4bbd2d74db677aa2e26c0de2aa29324c16dc6afe6b37ecb1352f8cf28e60314bf0059f0f26d2236d526d3ae6eb609675212d29833ecade535368eed32e009b5694063315b5e5351283c458a4b5a531194d86454d755cedf9bd50e95bec570dee1373de602a47bd4b05c1f3067bcf4683744a0ec6d7362c3f59ec97e59e793e2d634e7689d17180d06e935c8b5a962580d3e2d0d729a3356f52c4b4a7e3 (by decide +kernel))) (k 6 7 11 0x197aa328b4198ad33e10170e6535150744eafc649623e52f13faf52f7227c4df2a661cd3227a8df237fde333146ff67b3189a97f4b170ac67e9bef64ccf2d06be54bb136ce7775b1e3341be5ab3067c3 (by decide +kernel))))) (s 95 (s 121 (s 63 (k 6 8 13 0x9b548f215c5be512ed76a9f0a0b14c9770aa4e17cbaa6d9c428e5632268b436e539ee0344f403cfe8923dfe94b7c94d4054c4836953ebb188f16082f8582c2fc42d578acf33dd4f73e48c7cb291e7f7d5603497030b362b9fab5410f33cc782cb1f588f47c943ef04688daa6cdecb75a24cbec0331c8104b3c8b0788d8feb7c8920d32048b2c08feb44d7113d5e558066d5a644e05ef22006d109fd51345f56a5d2587f5f8cb9e3614acfc6c42dea9ef61e94b33c4b4ca84c92ecaf45d56b36cfc512d330b45d5604d3227ad7c919b0413ce9d6b94f352fd68b39294e3b1fd783 (by decide +kernel)) (s 57 (s 73 (k 6 7 10 0x25f3acdaaf65e289729aac0b98d41646b6745cba9625f0fc6af74ce9699f5727a58783f709aec3354bde6b58a4538786f66372b1caaab1ef3fae12a7e17b3f1494bbd85232c4bb4df3eb6cb1c368a72bb0e3b9b64b4594a60452f154755b33 (by decide +kernel)) (k 6 8 13 0xe545b6ff5292d16a9e29d21a6e459aae4953e79c966345cbc13e4a5fd5571fd15a27c72fd65146c53e10397c34cc55aa37ca0d3c572fb214f1b7f924cf0c52d76d8e4baad53c495c32a9b1a0f14ab80db1c77afc62344ad26d1fcc77ae198d66f94d13f7b9629c20a6eb1794d2cd3752c89ded1e557258a5122dba6e294ae37ffac46034ea4f450a65b5cbf52ae23ddb0c1bf89f87e3d188db1948e514d92f8b3ca904f52d2d17eaab824b30b706107c8b741d338acb6b3706e24d5e2d8bc9497cfb025c4d4cf9767d33d2f875b44b880e21c480b80db3fd68b49d212db34dd07c3f1973 (by decide +kernel))) (k 6 8 12 0x10c5492267464b15da246822f325866f3358f6d4bec89e4832b35cb59ae7d76f2b30dca6564be020798651f1a57986f25a96f5aed93eaf94913e5ecc920c28476379acdecfd27cc5749451668d8d063bd0aef379aed8b0c3e3cbcc254b7ac3220896309dde4384a85c46890ec0bf8ed49beb4b3c9233919e8db243f851c2487fbdc87c32e7695dbe3abe0694d9be1986618a432e2b85ae52463b4c9ea7a2d8c8994d1e12747b9868bccbb49002fe32e779f202e336bbad749167cbbc2258c47a3 (by decide +kernel)))) (s 125 (s 73 (k 6 8 12 0x25c4a174b4efe388d42c6bf8d7bda886c5ea91c96c65e6049e27f2e14b25caf098161b548a425e33694670cb9eaeaa96f5c647b0779a6ac4b14e245999d6b2852d78a72bc27f588d158afef0b70bc59662bf354a37421a675bd3171b70bf5ec4400b0daa4745c7a12d93b5ccbe94e3d5764fd40f179a4ea56c624d920584c112efcd9300180a4d4f3a75ebd408322e6c99a0e356997ac4bc78b0bacdbe2cd02ec5a8a2eab448844e10b98a877e26ad66bd755f5ab3 (by decide +kernel)) (k 6 8 13 0x4433004ff55a2973e61edaae628cc692599ad6af331a6793eff5c685c13c925dc533554d68868fd729a5ce06a504f8ae34f87f5d5a0d502113f79735673921fb2dfc81f24167f5c67abced547134c7260b1a625a254e8903c69f277ba1f1790c48b9b4d29a2441799a62b9ed5ee259257ba021f562fd64a0d46c964816c94ae258d3e1a28f7322cf119e95e926443b1a61925d492e7950b6321ec7713d840d4755d93 (by decide +kernel))) (k 6 8 13 0x4cdc516663487f4dc4f64a27d4d9e49b940258aa67c34515018b01c38822092c604f1755ebc5a87aaec992506d57a91aff9c4b13ef02cb8a9f3abaae49b26aa8b5acb6ab715b2677eaaf7d5ca170468c68c3c699c06825ca913995b488e7bcc93abf98bcd96f643324c89d5fa3d509b8b0179d5764cb6d574579ab35ad66c81bfcac845a85e4c86cacaa5b1669d6f8c842edff3b599ad78b692cdc1221453e46cb69e667796d33deb5ad59e0c2b (by decide +kernel)))) (s 91 (s 121 (s 69 (k 6 8 13 0x849666f328aec02679a99f633e62b58eb7b4d45867e3e53e197b9238ad5af298d344a1dd7950ed515b0d76cdfb9d3a0d6ae2b218ad86f8b73dc91e2b32e927c8bcb3837541a8c298ad01ca818fc50065cd6590229f8425e56afab64997158ad5bdf27cb08351b9769022528c4d80aec58e40f7dc52ac6660cc1692cc06f95d841e6d448f3cbf1fe3ab96bb62b52d6b15a4473b77c71619cd7144392f12cf9f7250ae0f5622d77f193747369d017a9382d585350497bb515048527e301cadb4d841e2c2c314949f8d47ca47ecad7ca2c41eedebc9689b57159abad75b6306639f0290a16db168b5efa5a2cec524586b63d668385c98b9096b93d9f964342f167caa176d77eade9cbb852d6b4a623 (by decide +kernel)) (s 63 (k 6 8 12 0x4c6459aed1df83384fbc96f903a863ead73fac23978963ee62fc22862d26c5ea28f6a9a21853c5c4a95862e06c5ea1487dc8789c506fb952684df2e7f9293e7cf8e29059c57f588cb6d94258f8490d93bc12f18ad126ac09a52cd66e8ac32809a0d190c9be100264accd4743858c9ac37be6470a7b953dcf0a2d74c8073c29d5b5699000b35b9f0a05f46890ae95a26f7394a4098ad666a346783 (by decide +kernel)) (s 57 (s 88 (k 6 7 11 0x16915a67e062d132c0ccc735dcf27dc59f5e9fb267d9e0c1a78ad00b9f772f87aa6b6c42ec28bc129d02b7a9dcd1a66590e1699e4b93834184d33efb830a6e1e0ffb15adf3d99d9769e1ac79f71272e4809be7020dab (by decide +kernel)) (k 6 8 14 0x5359b94d09ac7fdf7ce32ccdab4ca670619121a197e39239a15dd4b11ad679c0d9a1a0c56f93d3efd3e2d5bc1834f864916e793e769f051b841b9f092a5c96bb74e47c20532cb514d0ae320c207cd3327853c75cdb9a3a73ef035a85265e0d32144c9011f8f951b850f3079101ba2817f3cf9c24452e4b6e7196bf82204f3c66b853c4fe3e4a2cc52c2bc78b5ad29ca6497295c46834268bdb7c68f9f8e2c75a6789765f0d73ff9ca54f870d73c435640582404f948f2479a2e1c4ccc19e2e0a127b9422de808d06038db69d25bc53c34a68bdb749c8b5f0f1bade1034862b56bc1b298fcb9f949344ac665ae6c60d06a3 (by decide +kernel))) (k 6 8 13 0x66ab86486d34682110a2d344a9f258f6ff6d5715a35c86d372f92cc36d36483261b85a1492aa64a4362e5324a47caae1354a469f321bd70b37a2e403e540a37bdd4c64b37c97631c90ecb9e2106d3407667d0cd4fbc93ab4db2328afef29b17824c8f9b33466eb152788ecd1f17cd4229f2dc91788ef982d1084661924c65a85ac1507de52bb54b88fc62b72b8d792c7c9a9478534da2bf7af3af0471590f476950e7866192106d3497e99d0d364b0c864c3649b32c66a06628d6b91a679674e5932ed2ccf29f2ee72be8e1ba25b86585344c8864964304c3209a6c96ea65856c314bcd4510deb44acd164d74a2ccac6ec789b97e134a661b25904aa0876346783 (by decide +kernel))))) (s 119 (s 69 (k 6 8 13 0x191af8c9179c8d05b034d33245e651b79b34d96e2c05e78bd981e8ff68dfff68fedbbf5705a258fd952ca3f0534c1ce78b4a944e17903e61367939eafc6bb50fc18df480d79ce0df9ea548924ddf2ea9e715a51f9242fab0c8f34cf9e24c23809ab37cbae7a97e7036e679721a2edd2f128d6786f25f679287c33c1cd743857127f1fa54a997144e2b19b8cd6d98ae064b74a2a00d3f5b8a898190f0695ced92ebc8a85f2707cfb29481acdf272808344e303c70695c2b83ee1910e4c46b912d71c0fce2b595c40f0679726620e86a3 (by decide +kernel)) (s 57 (k 6 8 12 0x92a7a579da47c7fba9684e5387dfae25f2fb2b9a9f242aa7c2fb14fceebb47fb05e8eb9b7394ca459f932d73ca5d9cd3c4cedc3ee9916794178b724bfe68c93eb426797125d787972707cc93d48c89f83e5ecd13c0e381b658bcf106a332db28a9667e4b0ddee391efb3352f060b978a42ff270a5c96d96581c28cd172f5292e127dcce4a470665f7930a5c975cdb9f659685e35cfbe3c598e4424be5a2345db1cd29c970b50f65466196e70347f253c1a13c77b9f7b1b27c8f1a674fc7cbef0f982d91ae381e0dd6a0d4743 (by decide +kernel)) (k 6 7 11 0x2168fd3df6e234d2bb6d86fc50b45d0737de57ba5392dd6cf05b03fb192416441a6897592c87bf59134615ccd93e8ba1cf88a25fde9409d4f095fd71c0d4665ba8650991f164bb962e5c58cd819968b22f2eb6752ef2c3bc8d74aee3bc987c26a579ab1c93c52bbed9270332c2b1515b25e889415c40c4b4a32d4783 (by decide +kernel)))) (s 115 (k 6 8 13 0xafea9ec6a01ef25eac568a35e2f1662b4cd58bc5965c69ecdc594db22fc5b990dd692fb301f5615eac6d15aea54b1a0e89bed2019a6f6741d9345e1a83ead4665a2a2b57e5d2acbf291d7bd33b2d7c942c0f3c8d59d139ca30cbc5a45681301f291e32648cdb9e2d462b129f564b4c9c9f723d9320ec971fc3390fb2f8813a8c7cb23566a3a1c640f4c9cab381ad582da6078b4c8d4b41ecd03dd549073372bb5794b93e53e604c86f9ebccf02564ad6aed3675cd819b24cc01a968344a100f39b6252a5a0c86159cd9e4a69335b5323f2d32d88550f75fa70366b876444e335a37566a5a578a5190f021ed8067ce519d841f0b49f721e2f1c8464fb91e87d5e291ec9a2812d12b1b3fed81a5216acd4783 (by decide +kernel)) (k 6 7 10 0xd22b6cbf510f088ba7e5d38d08f4cc1ead86ca07b26cd7e7280e6b66a0c864a0a1fab9da474164d476375c55e62b469b290ef40647ffd584d06cb8d094bbc945fd5b0c2b32d1e3f4efde132443148678f6ac3243b261b7884f240b0305f2fa10b26acd2b (by decide +kernel))))) (s 107 (s 77 (s 145 (k 6 8 14 0x47cf45c6f0ae51bf942a8bbf32a75944bf18e19a2f7c16615b562b6a837f9714db37bde628f9fad15b22986bcd269d090b31807cc56b0c2b05f190c56c07522e22286ba489d12443e615ad7eba47ce20a148518eb37953c2b7aca3f1b7c68d0acb9acde3cf68b22b149ed8aec0d7793db15f063ea8b30adabe51bf542b2a62b6a837f975c9122b82f3c5b0910f967b59a44fa6840a7df7bf0c2b24b0f190c526793ec124ce793be68899f35afab (by decide +kernel)) (s 121 (k 6 8 12 0x17b6811da836ded3e717ab3bda8b6fb856ebe38a418a2b5f854c17ce4305ca41d3375aec8953e79babd60d8d5992b534d218b8a3fb41d33c515a2fb13ecb544895c52b36665ccb2d348bdd1162b6ac46ef1339ddc3779afe654d14b825d32794a649d9ac89bad9ee9a2c574cf15d59844ec9faf6dba15324fd333f845c485cc92096670c2e456ace4be563c1b61d67b74456594a7ca77a51efb26a9e5a5c6ad59b4d01b6c418a52bf801bc72a20ec980d7085c5282c806acec623 (by decide +kernel)) (k 6 8 13 0x72ff0bb8815b37c0f988d9fb8bcf411c56c015127920cf3ede0ff7ad60a7c2ef242ff154192f90978e5bfad9fb8bcc87d5a2cb745aafa3a5e2bdb2cc8f64cf227f27eb9c9ed9be2aa990edfeeb4bbf1c55125cdab8a7d5a285d73c1b9cd4511d79a27af448821a3c345e1aaa42db15a266beacb9ab34ad15ef5602f4d21f568b2dec8b916f79439061f568ac795a59f3af4779fa75eb5a26c88716f798a61f2712a5f92d7fce4b05a9a27ad30d0cb5e44d86a5be581d75f2595c93fce70f877ae4efcad125b4f917b6d3e45f7fb6afd5d7b27cebe2bbfdf0df8c3aee893021fe742f1724479b159f35ae06098649186951e7eb2b24d5d93e5bea3cd59d2605372e54d5cd375e6d5de5294a24037acf988c2b (by decide +kernel)))) (s 85 (s 69 (s 138 (k 6 6 11 0xbc4d9d1a2adf84122c85e256b65b90eb99257bbf36e6c3493e5e126b2523cb7b380c56d2dcbc0e83c26a9012c46ad6a359ab3669bcd13d899a5a9b664ff00344b287b130afc8eb (by decide +kernel)) (k 6 8 16 0x874bc09e246cf9d52bcc863923a29f348154f0adab1c8932c891f056b9c482b483500ec6ccf298a4829c6a122c3515aa2498aee79b670b8b48281921f3e39374f88cca9cbfdf282b5c643eaf13a7827cd4b92456cb721c935dba7b106f43fe46f3e624ccec65cfd78b0993e3ac873d5168d63ccf98a6b200f9ce7946b41d8c46399bfaff3d17afb195a2e5e87aed6e233acb70a9c731222a2b32591cc784b7cf5ac1cad1508b354d054c2b3ad1578358adc01b67cef342b3adab92dd5491668e97983a59cd850f1600f8ba9a471245e64b7ca01a0fd78f2ad59290cac2b25bc7e928c0b (by decide +kernel))) (s 51 (k 6 8 14 0xad7db14c31234e53648ea342d168ad6043d1e2977a2e3942cb6812b3e7d64f9893334660a0db752fe4a58e40b2bfcfe449a203b1e2a3702e35a0e725df08d3c5c5227d6290b03faf3c5a23170220e95133dc79d5a10b0ae97c6433192583570512818502f16d923b1fc6490a200e1180d6568f9ec68391aa7421e7b68996df3cf82443dd034fcd198e472fcc736cca9d6467b2ce8879614a7cc87649d2153e714bcc1804415f2d878c54fbd28d10b0ac866913c28d205c87d7a29778144db2eb4064146d9b617766e35a0e6b15a1360b4a280ba4c0f3e1f3b0f16259e002cb34498d19f321c262b6b913101088cf98d62b454ef47b30361d13bcd644e7cd14606c3fad1e3f9ba344d0b0ad1748291908508d157b817ea41f90312dab (by decide +kernel)) (s 55 (k 6 5 7 0x226f2d52fa7c2ef3e20a470346976e11f0c9de628f959b1bccb9cd6592e0e71506b424e4b (by decide +kernel)) (k 6 8 13 0x1ea95f194a243214681b6d0a648b77a6c010a20cc6241816db71be0d3c8b22b3e60d8669735f30b9b6d1bec336c927fcbc61774039f23be4f1a2d67b66f3cc775e0bfe4b1592c3c1fb05baa5cc6f67b493f37b664bf3d9990fc6eba7e1225120599ca360b66f3194cf2b49904ebf562f9590e3b8924b42fd5e88782c4078d30c4a138ce59263481e5b246b8de7cc1f514fd34a4c8d7e586d720d267cb58bcc4b6662b78a4f1bc57eb1a565c87ce281e5ad6db5c171e698e2848f6cdfa7c22c8ade699e4b0cf8fcb752ee6405ae78a68d05b8380f6bccc67cc866912610d339e0cc5180c32c96259d998d6d96c9ed82cc6d9f125cd7971979b198a501fbb7d86dc3cf9c7549f7ee78a7c62e638ade64341a33 (by decide +kernel))))) (k 6 8 13 0xc1c80abdeacc522b52bb56f427040bc553ab72e78a51cb92546020764d369f7b3a6d1ef2a77f67410fe0949bd6092e17c563b26c9b0c93e634e136f887eeb506f9417c0aff3fcd3d4bd9d529b74b41be5f3bcc77370405764d36a666bebda6d8c53d7b9cf3a5a674fe2caff2027861a187ced68baffcc8e196366621599731acb294ea45a2bfea564965964fd7636c609928616d5dbc3b1ab311a2d7cf1ef84107f3d1a34e328a344c08fcd13e23e5b021b640b95741d33d503f920dfbca995be5f2f596d215ce06cf352ec7f74db5dd3695312adaec62257b188d5997324a9f6aa48375989373bc989acbbeaad187bc06a1ec623b27e3 (by decide +kernel)))) (s 71 (k 6 8 14 0x4ed7e7dfeb672381364a578501877a482d2511da966b42b2f34660b979c2815eea7c0e47b9f5160139610e89c2c00a2d7bdb95f76c1665824703dc839ca88c154a9361099a6000e54eb8a46783dcfdf2ab5c656aef6992ca9f5ccc3584cd70c37b3467493e227c83c52ec1963352bef3c8872026c58d7eb148916f5cd13e186c78eb2dec68c0f7307f67a91c88d1214f15cb91b878199689a23e50080a0d70b6dccf0e08c1b160a8317d9c2799a24c3581acd6d24599ad616302f137ebc1a33848e79bf0e1287a2689026eb29e6f15cb3eda07a37bb35b44e5409cad394c4013c190e9992a9e08118b4583288bbd828844a5e02c7b3466699a63994e297ef3a20f321af3dca66ef68c448531635d93 (by decide +kernel)) (s 51 (k 6 8 12 0x456251a94bf5265c0bd91468ceb2fdc0ba9d29c2d80a5f72cc1278bf475e1dd6fd524fbb26c604f1506359975963fe6b25298adebc6919a562b7af1a2ee893ca0dcb25ebe0665b4dc3cbba0dc3ec3964b1b588a5c0d47f35a6f56898095d4605f0fd50e8de128721ba91e5992bae121e5708bbcb321d1349a4785e18915205f560b517e6ac1562e65c867dfd40a2b89ac4b1072e080285a43c2d476983d8dc897b49363ad5983601327b9c553bf3400475a33dc814de02160591470a0420eb21e0d0b (by decide +kernel)) (s 69 (k 6 8 12 0xacb2c7751a2b128353e4734ac54e868b8caa71a8e7a903c7bb3dd8ac4051993466696da978aad751eb3849f1e6a05af15a33e1ea678a7d8d4d881c9c554bca9d62375a99e188d3a4cf96b5f56fb7cb8117be021b28ac9fa9c28ac9fa9f0c1604adb1bf3acab741f258b90ed6ff1c8e2ce23446eb3ead06c811035ad47e345c599f27ab2c89759a64f062b5160b0da5c166a96e610c9a8d0b (by decide +kernel)) (s 63 (k 6 8 12 0xdcb17f2a2e694a5aeaf94b21432c40d61911aaa5a36351834902d53012f52e06a85ae59c3a832ec769e06a6b0752ccf82d530054cac7233af1b0a467d24cf907c0a699f388c6b5265b796c7bb4d3c34503c069dea5c8fabc553059a63303b3c8f828f1e513c2d82496a592a8b18d71cd36aa4c373c66a6a35a3385b2dfcf3addb2dd49a8a49d372125987963954b526359969930d60cf1bf17a8f402f8bc351a532e719b3e2b9e67c269a2b94f85b1c091d13e5b601c20a34d72d8b1af148ecb502970214093303019a601d7833cb5215ab9a5c8b22bb9e6c4a5e215dc8f9ea646324b86d02cd6c8c639763d499fbb497ee5675a76356a26d8e470351993 (by decide +kernel)) (k 6 6 9 0x46501ed3a21b6d12329d6b5f250be552e244db37c81240dc8d71b98528ee2402cd26acc358a681198ad32d146f437f21bec37c67e32e7c3 (by decide +kernel))))))))))))) (s 108 (s 69 (s 115 (s 97 (s 131 (k 6 7 12 0x2e1d8098f1253454eb6aa57ace6a89e6ecc1a6e097305eb3188c1305448e4f7559ee638ad36cf10f2a337057b90ce6806ace6c6406831380dfaf8e90510b04c7b5d56eb559e96b37b532bd12a26ad74657c0d1257c13a5aafc9d16c30cf350d3119e802603448f313913e17a8031953718f3 (by decide +kernel)) (s 137 (k 6 7 10 0x85312b6cf0a7b7c3b78666ba1dac2cf399b04b3e0715fa7f2e02884e8b99a77928d74a85b5c2f5a2d15b18b8a3fb92e78acecbfcc9723a13118a95ee94209dc634f98392d723892c060c131e78b6a475211da853fce94f77a72f0b (by decide +kernel)) (s 149 (k 6 7 11 0x32d718aa6ef62704c54cf04c176ae2f31b09f2e05d6e5e2d0c88e113d16eb746e98a868bbac1222cf760274b6ac564f139965359bbf1009f135df6baacc6bad22927aacdb801a65fa599a31e603466b1bbf1a8d98c10a3b375a2858ae97008d89f24293dde8cb94edf4a85c4755d28b03265a0060da446e31e643 (by decide +kernel)) (k 6 8 15 0x196d2c17b1da857c59980ef2eddc886b929693407e4d139a279a2254646688927b13926891203b321a271af2d52a590dccb32d980c18260cf32cc55703de09da5a88ba97991dfcadf26e9cce8e1dde2bd0f3c9dd619bbea8e983865d9041e6acf476b05ccbb5f2f27a0d7a0a68377bab08b21b99ea79dd89036ac060359ba24019608214e562f826d5da74a13b5d55d6e5d97499088f059dbf68b26dbecbde24576baac57f8471e6198223d5fa4b8ccb7dc075bb5558645b91c041079e2ec77679feef4a5bfc81e9e04bd02606c5ea811e725f2602a91028c4dca7982478078a43d32d5c13f2689113201eb1e626ab6a0727f26011dca79b281dca0999683 (by decide +kernel))))) (s 91 (k 6 8 13 0x15d393703e088350ab2d5ba747e006590be97af02e820d8bfcf1aeb3592c8defd98e56f0201756e3a569a37a0d12b78570e9c0b9a623d58a05ab4e4166834d5bc6b2cbd40d188d4b79bd459d1e0d45c6e5fcf52b54389fb3c7ca49333018d60cfd20b529f2f5ebdf970605e32bcd1d0c872362a4bb821b79eade94b75a8007298177804428dc011435a2a36c41d92d7562ae2e88e34c2b32e73b780d3272739a238768890c238660033bc8a99391cad85b2d0823a1c2442df0acaac11a0c6bb3eadf74036cefcce690e161264114cd07e9400350473b281996a3 (by decide +kernel)) (s 95 (k 6 8 17 0xf2c1301b4384c97a5827340aef3c79db5cd522f0391de70b92678abcf0d2b549df43ead4bada2cc2221ed9ae821fc42072225ff4c1fa62687a35ca0d023380d96913751c91381c6429af3151a7c9840614c190fe691e1f2eac33eb5af81e8ff247e67e99e605e5e989af34ac198a91e4979bcbd7b434ef260f2636b7a1a05665d240a12225e6581ebc4192a658a857948f391ed6a3 (by decide +kernel)) (k 6 8 14 0xe4c12b334118ada459c114b44c81e1820c8c19ae083e791b8f864cc069a92d1be6bf2f1c4f9393f1d0cce000cb20c70879cd70d585ee4335e9a29669c65c6031546e9592d3266f578eb324acd4623a1e978921a713c367c708f848f62ea58371af13f975a03858ba960ce153e1fcc7339abcc57a9298334af87eb5af042928474b8991f52975941b91bdf98af0c55ab067b90269c7265da97990eb3c5df841150b65566a3a1d64c3f59d0f5f540d53054a275e340a65ae02fb552df361e8063591665913 (by decide +kernel))))) (s 107 (s 125 (k 6 6 12 0x7a555b235d295f078841a6301877baa5848f11234c3331ac89f0c562b9172bdd648f2e5d88ccc407088358a82d838732210d06e248b95e420603756bf283b91743 (by decide +kernel)) (s 85 (s 121 (k 6 8 13 0x14da07d2e92a5e6b84898addf4be6eea43c8974f018132e78ad96067a5c2e6691328dccdb14cc73e4f4c7924f9496c9f73746159abd700f903dded26da62ae2ae661b3c852abb37daf4e79a2d761ae82a3d31e60b823c25f98283b188e133dd5479fe6783ccdaa5e3c5e55978f124d9ac8c632bb1b6dd3eaab863466e9662c60366639662367bca89e683050bdd995c5ebb82cf37e66a87c44e54c79a73 (by decide +kernel)) (s 127 (k 6 8 13 0xcc99f2f9c812ab227e417f9de447e99a81e8c17f3c93dac4cc755bf52acaee60ac5c06a9fc98ec64342fd1e2dccede6362eaaecc964bb332bbcd80668ab611cf1daca1e604cd9f258408c9cd2af1caba3afb982c054fa88e6989d8d79c204bcb173ac55860b02ab75b728a956e5ec4d56c0d526410e3b1a277bb3adbc5235525ccc821c6ea559edbacadb2649be07dcf3277e67ab25f0455cd135a63b19295f0301cb331a57f77e1aabdddd8c4c5924ff2ccff3336c38c4663588219803bca35599206a3 (by decide +kernel)) (k 6 7 13 0x367d7cb85384a44c5889843a2fcd130ccec6031562e07825ad000c1366655aaad6fb5d6cb7daf4f6f30fb5eb88dd203e3df3dc75310c01180ceb1586ab78916e62cbfca97dbcc087a6fb6ab450f303b7ab01b0c196f7fa66c95feb2c56f327d97c335ae9066bf9c96ab50b88fa6c9306692442e9cd065598d7ae2b7cee663659e85ac2b (by decide +kernel)))) (s 95 (k 6 6 10 0x434781e93493adc6635ce9cd45e78e434c5170c305dcc5bb01e78acb58785832782c0ccb218267c254864cb8644e162625a98034a736b053bedf55b0c2b (by decide +kernel)) (s 130 (k 6 8 15 0x10e81cad08820c07344f6bdf6a630e6f913e97e3d5daa5a50af15c7cb6b6d8e95eb3188eab86ce2746cfa591106c02205665864ca1daa57be4f028044d76d9685ae196a8e15f05980e7c34da391cd96436c3127d495ccc37192bcea06aac1eb4dae90add69df037ad19ed30cf463a9a4751b5ff32b6b995385acdea9a375aadcc765631182a6d30de64c58ff287b90ef8190d0a30f5d166ceb26544393be0ef56ba33dac41bccb1ca292abb19eda532ca4e018d2a70a431b94ec63960f595311d6503f38b8e519bed01ac77bfa82b2a7b5a73 (by decide +kernel)) (k 6 8 15 0x951ef49aaeb255c3b4f0d53ac6889aade4eb0bed243b9bebc31ac47ab25f948b9170911a2885665fa99611a4ef1e7ea233666384471f4816e9331f2cc2109726dcd08a0455637e65d3978d69ccd6c8a8a5e0f35b2d041d2a6f595f6a631ee73555c3514785d2bde636b055211c090bd2b9c08eb49b01c28c466cec7ab0b177611d55db8160a5415da957b5318f33668b4728dca98cc8bd42f11d672f6cbed7a615ed69ce8b (by decide +kernel)))))) (s 91 (s 127 (s 85 (k 6 6 10 0xe4f879a83e4ddf8f298c072cc09a91a01257133b0c580b5b9cb3f485fa35af120702e35a3e784c98340cb500d6a3 (by decide +kernel)) (s 95 (k 6 6 11 0xd5ae372f5af186fb78572258dd3948244eae8dadf69b006f5e23c5a76b15335c0d709a6cc79c2d43e398996cdba8d1b598d872bc25704578bd185a177ecc0c798b3 (by decide +kernel)) (s 65 (k 6 8 13 0x10a65ea6ed78344e05ce80b769b9b938c9b02872236cc17bb4cf058ad361b8d81c57495660e1bd46e971ae96e6e4e17b2c38115d64e6a93acd17e2b318d385d2f58d2a8d02ede6410a4d098ab11b9ba441b71a51d8ff24444bdf95da957797228558ae066a15e01adac565588dd9a355d588c9eabebdf59a2442d345ab0532748f02b88468b153de3c66604da6ad146358668beac748802e55c3633a603 (by decide +kernel)) (k 6 8 13 0x5664b9e409da7c49771b8d5ae532026c4dc6d64c8e2bbb737262fd158e6ab700d2ad1a0fdd73d4c646bb4e01aae7b4e2ba4c0152be8b6b305a6c1ac3d735182d91ae4e9222b8a395aeedcaced38af32c5d06d56cafb5621a9508c6b31bb371ae3643a5a8c859a26743f2b5755be1e013fc886628c6bea70c1706075cd50f326a3666a35d7301e26a2773a13464ee2b2e0c603eaecae1f6c1dc1933af49a9a65b51b399a6470a31aae76394993133850cb22c9a437891202599966cd96e7721a65a2dc72e335d945a2b45cbbb1d6df28b6635ac6b05a8ed292298e6344853fcbf28b19ec00ce98d3 (by decide +kernel))))) (s 121 (k 6 8 13 0x4d04cf66604e525dd56bb50b7109a0d3115c8d30f5600665d970947cb19b958cdf2a2da26d6b9786689b3da88b934489cabf2f36c9746bbc330aed6c37a4d53077814614c72d931877525079e3c569d13e798c2846ece46f5fa70223e784b3306a3a1ad769223c88f95f26745a8a9b4db7df566a8953050e0831bd63b4af557ac4181e60374f2b542eb303bdf194a756230503c50f399bb7c3bcee0f351853066b89db20039aa99e3b5ca464b446a3b1a36785ee4f38479a9e8683 (by decide +kernel)) (s 119 (k 6 8 14 0x21bbde971d4faf3c954d3051034d06e3c789ec7e98487184ed1190fc69ce7597b57874c146ba53eacc709f3dad16b0e931b0d4932edc47a3266137a9d254a5208688f4708777e453a6ebc1856999af0f8d82c3b8e5ca478305ad90e70ac31034c14f2a5b2991cb8498bbd32210b450bf8dc68a1e85c2bead3255e50a375e372fd215e8e874acb5cfe4c0f2c69be6eba97bbed63ba7d30cdc634d12cc8ad3d18566582887ef6705a21d98ab8b3dd39e6582d2af265323970888488f3f9385c1b8e86a3 (by decide +kernel)) (k 6 8 11 0x86490d9ee333c96c9c08ece2cf4f9705a21cb05ba04eec8bf15d8cdd4655ba5d3c0c66de1638f75a70e0e01cf937c41c046035504a839a90822c0b2505bbcdbcb7b2c16f9a325ad5dc6d3add3ab28b00dd377f01aef9663a68b6ac0198d103ba68bfd798dcbe593f0b7ef06668d13109b044d37665581669fcd0b3dd680d860b60f3ca3b960b2710879c99793c1d8087e76351933 (by decide +kernel))))) (s 131 (s 97 (k 6 8 13 0x18d28d1125c7a6d4e1a201ccdd1b58261c0f73add689cbc47bd8723a60ae00408bc540380531d162b1901b81e64375a2a4d15576d8210980b1d240b81cab073b8a954f3551ee04e18446e33ac8b468867e398dae32bbac13ac99b87ff2e54d18ad1bb704dd6090190c132dc86c5746882bd19336ae11cb52ce84e12db48113b3aed8230d5f698775aa8f7b523913c68fd14a63119d7d9d22222dd023f571ba2c663ece5e3dd54474a472274a637ac07c3 (by decide +kernel)) (k 6 8 14 0x10a2a022f2210d2fbbfb221cf2ac384d65ac7c175a27c643062f1ae57fa70eabf4f12aca1a68980190f8674c5402920d71c562ea9561cceba2549541ba31e145700e6ea1de284695825483883555082c41a3cdd9faab304856234e645b8d65a235a07daf99b2cd6ade34cc7892bc3be8fc6834c69e0a35cce0039f0cd6bdfaa8cf13abb50325de9ed5d60ef48cf07ede1426cad1e525e8c7a3449ad71ccd31f0c1b0e69e36bc3bc87279d4daacc7ca2232daacc73180d1b2d715dd8e0016078321e3478f2170ba4c6d7195c572b44e7b6749c7490198fab056a66b96a9a21e38d4775933 (by decide +kernel))) (s 83 (k 6 7 11 0x15cb8f910b47327134896772bac163882210d001cc8681e299dc6ba24d6e36332dda877326e744d9011c0ee63b2c8b1ad11ae7b5e8ce1cd72d931ae46915916835ceca4cdcaeb5ac16c1e101fe5c09ece44d561ba2e3b501da98c268de44f06a0da18d22b22f546bea716b9a234cc99d344bdf0ba9867c98ae6b8563e37c2c141ca51ac330d8f146bd663225d643 (by decide +kernel)) (s 103 (s 155 (k 6 7 12 0x13294343933c89ba64ee7521bd13bc2b4e63b414ee3cf15af7533deb03a2444ee758566cd33178a655af7187355a99e2ef221aff536fb5c8d12a78b39510b42c6bfd3b5a29deef2e6c1b33adc615b2a9e95a2d33e1ebe2b451f67ab44e8ce66bd1969cf144853b533c066039e2ed27732316931458253680c799b31ad0b (by decide +kernel)) (k 6 8 14 0x71a6c4e2248e75d3854c683b4850c5456ab74971f154d3aa38b323dd779048852eb285d56f8fcee688a0030e6b903912e886958ab9eef265009a543067d053dc724d9857534e9c933d11b7ae6091e194a4e9e02a6e3469d24b34152647c43363bff0c0f716775fa56aa68b3a190c76c9d2b2509bd782479996094e63b52b1ad0b35b14892a675e92ecca72165d61353b8d7491a0a3add2f306f9ae40e44ba218ed1a52d2b25261d2b8437015314bb2eb25a1c267aadeae54c76950697cc6b44a925685c53 (by decide +kernel))) (s 119 (k 6 6 10 0x35a87ae416053039d9fc3559ce1d173ecfe1993857bda86fe654c428ace99ed26e8921f9709ba16a34d69371cd0d0bb2eeb (by decide +kernel)) (k 6 8 14 0x10ac0147be8d0af967c2a142d377e715e16173d0bb2d470b798aea77ee85a5753714565bef3a6e0996f2932e5227d6729a2ae609dee6454c1e4cd72de86859b321a8a1073c5a55faa920d33d1c5674c2699e4c1562e0704cf4434ce990dd3a502954ccebc53e1aad9274c531c890371a14ef2e5cae1f4514137870a148bc89d5ca580b0cf7932dd80ae4146276fbe49724868141e60bc7b4b5763c5729dadd6864481ef31ca0a2267279234e00522b227e5ce17d0e1e291042cc182d11328492e62b6889037498e4c56740a68358bb1db345b9714c57402f54071c30e0d2859c5fc9a2e9455c62ca1e2752b0cadaa4d9698c59b8d739d04d4a166148ade68b74aa18f3de685dd643 (by decide +kernel))))))))) (s 63 (s 95 (s 73 (k 6 8 14 0x62bf78af0a02ce0b0d8b14aad8a60983c06d31c1307db362c2b150480ed64e1cb18aa73403b5ede47c4eb64901c6c3fac9ba0d6aa3e2b6a954a41d68364396ca9dc8bc76a2f6385e0901a0d5af17d139674c0b0491ee5646b68ecac793342d968f26e05825d343fad12c70a32991130ad6b85a2de2f4e7de0348b4cc5ec95cc8ceb600384ad3072d2b5ce9e0901a9c10e6634540552d3320e68ed2a982e1ce0b548524689ebcc9af41b17bd697da99f4403166e9e4d170a0585b8c4b (by decide +kernel)) (s 89 (k 6 6 14 0x5a4f6c3319673a91aa64e05f669545b1cee58c41b55a0b61e1f2b45aa54bc331808a6ab39ed406c37282e464cc154fd6a152a98bd86158332db87912a6860b1e0fb48b38ad2b (by decide +kernel)) (s 97 (k 6 8 15 0x2b27c83da6365f1da99689f13580d7be54efd2e6b56977abf13acf6bd6631e7499aacd19f2eab6be522ee9c2d9597688980ec709326be54892ba5ed7347901ad5e16e589f7b50acfedb8f1357f5bac1d8e0cc2b749d32d22f856365a3dda819af0897eb6b61ba66b970b72c99fe60ba276a0627cad07562f15bad90c932c79fe76b01bae11d796e5c9608dcbb8676b3382c96df85f266f8bf09abfad2b (by decide +kernel)) (k 6 8 13 0xccba7a6f57d354607d5675e66ad011c6dea713c93179134e15ee78bf502f7ed09ea322ccb94c9ccad3637499396e98591b05ad940ee5793da637252d52993191e24e569c231e5ad65b48849c92bead96afda85124af12e02ed6b5a8e86c95c917310376b54cd39727bcd9c39aa66a2f2da8de4bb2678e70005b918fb217f65a9c1c163c1318162ae5ed6c3d1bad9d53b5a75a6b9cbe0095e60e02c6a972e468985daf4f40b8c351e260814e8a49143c64f97a25876a079d65625ce07b0cc63ce1408cee72db42470b273561c1745e6416d4c70b5605b9617d5933 (by decide +kernel))))) (s 91 (s 121 (s 137 (k 6 8 12 0x10ba70a63631213a8d75b63b214e5395ca649e8f6b05c3713bd9c48329c7229a8b24c47a391a254252a7566c94895f0102e43c5667a33192d6231f7c058884fc8576190c1bcc84b260ccc96a1d1bb2d8589a1654d04ce564eb425ac7b0d12e4e0469ce8b9cd90cd5ae0766fd90ae43d18960ff26794b9cc01375b0992e1991c976fa26c98d860b488e7c9272470b14bef0a49f66624eb5cf3340bb30c6439495391e920c1e649a0c4743 (by decide +kernel)) (s 143 (k 6 6 9 0x68f068f61e2c9046098563f2b03c8d1681f06c904fb414fb6f9e259b305104cd46c9076c924688cd02643a4c93298743 (by decide +kernel)) (s 155 (k 6 7 13 0x1d26ddaf5cf8f55cfec8852fa7b3375a25e8d102eeb7460ce5488a4938863c32a4138334e6094da9deb3a149df2b1da071db95b93a5bce395b9004e75ce174e0b539b8b1c8f176f367aba74e0336e63b44ec0d83b48b990f22306684f1215f6f8c98f1383d4857ecd169cc141aa5820ce1586eb418eb54bca49fedebfeb11e8e2b (by decide +kernel)) (k 6 8 15 0xab7ef04d84cb6e7900ecc161b1eab6dbea5e8c3faef9a20b0d1058643b5daa44e729fac86850010d5693114e63b7eb2a6a3414e69961f596d21d0c17ef058e8bb3d3d021f93f1a4daee0712f2f8ad905665f7ae6034e619dbc45e754464344ea4d0982769b9aab08af46c6df263b6f9ba64abbe23bf13df7b67c4ccc07a30665372f45308aa545a2508237670a22168f108cc12e7c9086ad1f1a2db9ae4caeb89ce92a4d3c261a2f4f25e2a4fe69c4643876bdf7aeed7916cb7df6bd774ee0cc0609117c051117fd60b2ddbfb3831115834590d38ab476b1643c614f949bca598e4c76c9c400ee6fd6335090c9e0310d347ffe30cc87606406d590e86eb5d6f9625813 (by decide +kernel))))) (s 115 (k 6 8 12 0xe5939a409d5a2d404043ba90802f47d985a4c0e14b8fcd048da6e811a8e56483bc8fa32f9fab458242986f17aa4bcb7f183659e5b8840c987c0647027a374c64c7d791c133873a5c48be84852bb973ce964b1182d45e9e3d12351d0d96b6947c8f60f68524806630cf9c1924672a1901a169900d5c65426649e8c462bc93390e73a2964739d12580c79ca544a6c39413c1b5ce95cf927b59b355aab556e8ecb453635013c480173905a47d08a85d0d4783 (by decide +kernel)) (s 109 (k 6 8 15 0xda07f1c3baad4e00dd1d2a8e465b74e2335339ad0aa51eea391da81e6046eced74ee29506b27476cc0f64db70ac468b593a351d174126a207e8e66a8e8f8c972a68104749d3a325d10e6469cf36a8419a89f5539b166bd99054f36b14d008a0c6e910f5da97c71c2d506fdfb598f4605aadc4aba8f54c01ec5a36660361a4dd01427ecd1e6bb5d282769466335309b5eabb81fa31180e1ee50dcba564a739620474f22fba77843b9b01646936d78b11cb3fad1a0cc01b27ea73c04ce4493a4d7a4928e234182ae446fcd4763 (by decide +kernel)) (k 6 8 13 0x7ad948d6b0c3cf8919dd7321a14f2f2cf3ed3465857bb70501f9d192763a4570530260ad7d284d9c282bb51e8c554f4b07766096c953d7aba74aec731a6dd4d0f441cc9d8c132360fdaf6bbed04e1e576b30a3a1d8d6e39774b9c08c78af4614dd2c781b5f10ae628739e004d180f574ee9c195ee5a963c5684d499df2b5e191d1657a4da3dcb51ba74ee931d5b1dd34ac721827526351ad3d4f66e3fc30e60302ce9c64e695e00e9be4ebf25afa2909cc2bc565a2d3b829df0605be6451ecb47a732be06a115f4721a8c8b04e5e17a327eae8c0eeb40e6a05be5080e15d1655824121581d869b78e5c1381c151d8e944e578674f4a27da0ad86cb6a4711e9cc15eecdd28b1c06dcd3e2e901b3751d8cd9833 (by decide +kernel))))) (s 89 (s 107 (k 6 7 10 0x3d42ffce1e238e35b2c136d5a6ab17e9debe3995a8d44d32153be4b0524fc9ef59531180f336a0753a2db50392d9621311fad9fc30acab041e1da95f158cd20f926b562c0e231ae8b54a9d52044582aa05f0cd7f2f7971483780c4763 (by decide +kernel)) (s 131 (k 6 6 8 0x2d44e57a322d74ed5a0d458be180fb2c781defe3d170a018b8e74fd703701058f91b266823b1a295aaa4d5395f05c9c16d9f6cb52bd4623a2c8b (by decide +kernel)) (k 6 8 14 0x2a7f222c6a910f495b2dab5f456a23b59181d526de40a44763fad9487151726cff30dc8be108fcb77b1aa6405336ff58d7e36503950a64f635cb128df682dc70be145ea2901c8c47d60eb75cb5fe4f1405f362c19383978b3b11364f8973d8119d765857398ae435124cb6614948244757d6f29ae6030268b7226b124e20298345a8d8bb4c5f0ae1477de93147911c89e6c97a45a3cc06ca001bbf88ec70a598cbb240f14f5d17658d7f943ff23f8dbda44216fcfd40030044a4c92710c4d46882d462296099184641511825fb956aa6410c4d4685c533ce1651ad6551956091e26d919ad90558250f7ac066b7aa0f54f0ed653d505a9246c4ff2897242d4e64e54c94317ea11d96a944b17001cd12f79d7a9918988feb4ac8b (by decide +kernel)))) (s 97 (s 115 (s 83 (k 6 8 16 0x2ae983f135241a337af627a7bada9ad5c65a8ec99b24deb2ae46cd6d49e21452436d9ec09d251bc93167235d65985335c4a6ddac09d4d7e751afda926e3748f78190e33088739d62b476594cb3d093409f57b5a20dc592971a28ded804e035603643ade2e7b58bdbfc06b33fac19ca443e5988cd36877a9bd5cd3166835488369359949a0d32da9b466eb6d98137ac07496e4d7f24f0a46506a1d09d908d128ffd2964a49ff2c6b74917d251bb7e264293119ae16cb35b2c1796f35149348be132c1351a6d6be08037adcb (by decide +kernel)) (s 77 (k 6 7 12 0x74d2609c2d1e52599c9779952a1e69351903599a108ceb54aaa9e16c17018f30e7afa8f3b10126a178a778c6e52f7ed21e043a9e62320daa64a55af0e6dce55cad8c78f3130394a5e8850870b5690415dcb45dbe073ce16ad0182e09c56aa3de00a872f76b335a3c92e6b (by decide +kernel)) (s 71 (k 6 8 11 0x7b6cf2921c285e692b01a0917b941b3c21853f5a45ca804acb728fb25eafffa3826e5c0d0a1969be0715fed23a93a91d4bf9a8dc2cd6cd19c2884c172027d32b94dff78aeecb85fbf899349768b3c96133d1d2b90307b94002633607d70a85a5623050fc60861a07d70bf5a3859ef0441aa957e0fe4a378231884af150bc2c56e9318a93c64413c593a2b8e4b01cb3e482630cb96960a25cb2260d9f3350988e1220890302743 (by decide +kernel)) (k 6 7 11 0x24ec074fd0cee4facc9e88f00bc9ea34663fd1bcc4a502203459a8f6b42e18e064c48052f11a930c99f1720cd2adc0a608ceb8432e4206b1566e048c80d4053daf4749751ee20547bba88f59d24069067bc39a334ad1158be564b90dca7996d011796db00079c134cc100fa139d70b178536bd1c3044bf1efb911ed21783 (by decide +kernel))))) (s 107 (k 6 8 12 0x2db6a35fce4fa523b3381e735a4503865b786af13acb170136f024eb0debf5b24d7bd18ed78e54c47ab69ecf1c4654fd44e5cf3b518d55193348ed42c99a473aee6f01ac47a3766aaddf0fdad5501cd57688e85e1da518f3b9b6dc09ab6581e33caf455c86e8d8884ff267739d64375aa311d8c14cfbb70b81a6732d35ead81c5eea3fdfbf4660462b7de79048bccb057a13f0d2b (by decide +kernel)) (s 83 (k 6 8 15 0x54d8ca30259d73749811a3b3fde7b40b857b20cc832c070a153d554d4664c539604e86cb5b35df458d969d7970250fb688fec052cbfac6be4e92ab83bc4701c97283695eb11ba4ab13ae4b0ca6d11d1f1315b4f427920edd46d1756e7c9e23192813466034519184a3fca3adeab74ad5a2449277931834472cc99de4c32d9639c4675c25861e2a44e12c2a3f1962fa48ccc6dcec6aaa931a7e515173acb97d3c04cda6f2c7a2ac47036cf03766e90ced3d397ce312328cea6d46dd3c7bf3527892242f9617c963e002d8f6b6e7034ced50b76b8af138376be3e6b0a643 (by decide +kernel)) (s 79 (k 6 7 10 0x10b1703d9ef932c691a167e9c6ffad1d3817a580ecc96d349d1c974a2301ce64f72a190d191b3527b9029de238a62a6b40727b9529de2362d143dd60f080ecb22d36c9f9933a1f430e3ad2a977ac669d623fad2b (by decide +kernel)) (k 6 8 13 0x57602a572a14e55bb9976983f516d9e615cb6857ae6c9fa3a057d18a8a857de2170b018b19a2cfc956c60530103eb4ae2b94a1f0f53a9a15cf699c29d4f59a6d44946c14cb7034c695a8d06ce2bf026c9c5fac57257a311e29b42774481bdf16b37a20118b954485372e499cab4966b54bead520c6cc936d1311ee4cf2433fca68582c74414018d2b19bf9b3f930447604feba1ce673437481763fd68f15d0b32e320b1e05fa9eb2a696d027436adf289a2f47fbe5bfa89e8596d5e2d9e8799615e2a1f678367f8d43d9815cc59e236ac6b549d7a3fa88e562f94fb1548b68c8211a160ed51c435f4dce6b111905143ca085ef394992a687f9118a801efaced34172578f365464108d0bb2e530b1313fa89f06e990d90063c2f511d0feb4ac8b (by decide +kernel)))))) (s 101 (k 6 8 12 0x367266e5d4cb2af0fc983c14888f392bf296b31d0f72008eea4781c2b7a511799dccdeea67c1e82ac3257e9d16ad79da63c180c0be18256f4a2cea40b2af57042979911729a2fe25791e14626a066bf1440e86435cbf1966b7cf851b9664f72478a95f19152add982a571923c078b74ed7fedfae55faff185321b658816d345d962a67e9c16c1f06ecd9295ad60e143039a7e382544563a56b58302e2b (by decide +kernel)) (s 85 (s 103 (k 6 6 12 0x2c997856fcac169851a4901c163996e54b427300a972641744dab460a0885e5738034ae143ccba8e1459c9974afab74a1e4b4cba28b305a87f5665a8e2b (by decide +kernel)) (k 6 8 12 0xf55bf0faba3506b25864ea3243f41b5f566a5de46edf8c81a2b9e098525e2ddc16a8e8f72e46b9f8901e5332f736c4602d622d78719a9477e254803d19e5d6d9f197180c6b3db2bb592d24f8df25c66799914623c4f8c4c968fa88f8b2db6ea5801bccb05af918e712a5da5a806378275a31182d33c322301af491a8c89caa9e16ca60b85bf4e53334478306082b9cd9ee23d1b5729dce53e9ee42be511727a3462b0733608a33261cf13b50a63a55125b074adfd5967dbc168a6028072e2dad151409832490d1b56c99e79c6b11867ab1327c8f169de59e3f53a086d588c89c3f792fc14872a471392409e0c928893021e8c39933 (by decide +kernel))) (k 6 8 15 0x23d4075213c8b9771bf144e2449227abc45209c113913d1f8c1138deeb44f44068a237f5146ed60f7600d185644ccb24f5e7344e15df227b1a0d6bc52f5f0018d64913a8c93d78347837daf33410660412d26a0d0a78a951602cb1ac13678aed4f3aa0825a8d15b235ccd7ee0350f8a62accb2d468b7ab4ae2bdc967544f4afabdc80d32ef425a8c3999e8d9e87e29963780d13ed2fc6ee79822137cc4d3195c09ac93838c23734bd416037cbe60b51a561cf0645d4d6bece1de962818ee07873e1c28d09e8f01a6a3403653bdd998d19025c2c2410d1211e8c549325e2df76be1bc969c4644d14bb8a79b97751c3090f6bb5f44c92404ed783ec13debd1873f1933 (by decide +kernel)))))))) (s 57 (s 95 (s 109 (k 6 8 12 0x76b541f47833514c744e5669a3cc7c304bde098e654d6d973d1e9c83f4b34ad65e00f68130e562997b974798cb23b56b2ba391391a2754ef8af2cadefc4c376cb2b8e0bd2d13a76a9ac95e80f45a591b83ad96e205b0d17c9c32c91c1d6cb58bd6d9238d879598c79b2713a21dae4874924b64b1fef4e6297bf286980dc6a3f6cfcc9e0bcac8b01b9517fad17dc749d26a605ae6dff1464d951f2f8e6ea07e5e61ab72f0b (by decide +kernel)) (s 119 (k 6 7 10 0x6a52fe523ed6116e958975465a6d9bfcf6cb823b031ba85115cb2f0a3031c8dc6b5026894a916e3860b323471f96e585d0df3278a8d7e3998dcae4fab874ad172fc245f24a53bd665913 (by decide +kernel)) (s 115 (k 6 6 11 0x75038b7f38345c25d4c51723e4baf8dd4c68c79a2bdf0ad5e17c9c3c06e1f834ae1549d6099f928ae404e4755d0dd5ef4bf8e6b5ef4bcbbee649a2853d4a5f0354b9604ccb (by decide +kernel)) (s 125 (k 6 7 13 0x211e5054a1066b571af0c9361c08ac88ab61914334bd60e3683076b176a60ef8a02f86035481e99ceec48a67791779e38f30a2bf97993ce1f43548bffcbd022e1828b1af9a8aed78f347444d958e7b459b52e78663c4e1facbce1ea98ae3982ab459f27830cc783fadb6b1dafc3dcb (by decide +kernel)) (k 6 8 14 0x10e270f3a71eabde030539aa669ab07af0e55b6f0f0f4e645d24dbd502e1cbc60b872c19d303e26cde2ddd45b813f3de7872a0a033145fad1f0a03c723ec81f8f2a2dc0f23925db05a39a3da2df57430cc63cf52621638171df97ef34f0f5769bd60a14d515db57859b7c5b97cdf5b64bd517187e58e033367d1a6e33acc7c90533911cb2b84eb91d2c835c5866372858e619871cac8b3af0ba1ca64225ebc544b0e6b65b979df8cf00a483dd8663449de1465b17b0f0b3a643 (by decide +kernel)))))) (s 89 (k 6 8 16 0x553c4db3f7f0d56bde55fce079d31cb1ee92a6ca83440e07b56f9b38090c78285f228f02f864cd940f62164eca0351ae6af45a145488a1ae64e03faf54459e80a7bbe247992c8c06c5ba488c471671645224cf5479c99180d1b3b280cebb2c2be4c9f897adb8a90e0323650388ec60590d621de6b878894c173cf88d4c9fe44264ef6eef5f0c36be589c2b738daa345caf6fe699c160391a5645824afe9b272be86a90045aaedf67352be8ba5daa2e38278f2301816892bdefe3b2b2e3239c74057b0c2e860a9350b95745d2910c826f1f42a953dac14958bf72c8aba2ef3796e7a3560f0552745c8c0615833 (by decide +kernel)) (s 91 (s 72 (s 109 (k 6 7 11 0x247347f0c1205cb9433234e005ded2241992e6a34670aa7439d381bb4a242d10bc0f45cadf053160963800bfa854e1446f786499688edf755c36b12f2e35274c930ad6bd1c2dd3c7360484e8a9661b464b04d9eaa179531282dab (by decide +kernel)) (k 6 8 15 0xac90af22028cd1c1bd2f8366434af3a6435cca95e179960412ef307bc98cad4a172e14c1d37495e6433c2b5aca6ad1642b21a437285855af461972026358648a11bdc152d60b74888437270ad7ead1ed5a5e78532ef9da7c350137cb5e654107696bd722a65a0c4b2da17ba42fbeed5d6787aa6dcca820c19e2492a5e39e3474653502204c6b8cc644b2502033a190d72644580f946f04b9e37df35585b2a035a4d6249018199e25a0e15819e4a45f2bd498426496f81cba1ad60ba44472e8b8d54882188ecc036d12d1fcc0018fb2572fecc5639b0a190ff28de7fd91c5be875901916a3 (by decide +kernel))) (s 84 (k 6 8 12 0x2d73d9c1619b423464787f2535866721d0eb359338532cf158ac8531190d0211c41561348f0901aeb294d8684c8699dd3a9026473ae14c4b13a71ae2bd4c905115292788c150f0211c156b31d1c3fa47469b9065ad36adfc433d0e5388570531ad645831ad464a44335cf60ebea81fe100139409a336643e502e47406dc968625c287a3a5785b87f19aa204c8fa38ce86ac6b018a44e2963ade0a8331c24a675182b833ad65ce1461a4ce94f8639503463aa85fd42a669e1f67199b240acc6c714d57c42b11ad7a33499c0e089e297163119281d86d5933 (by decide +kernel)) (s 109 (k 6 6 10 0x1768431e548cb1e8f19a612bd502846b582adf4797385856190d52cc90b4a037612f1157ec6990107896236acb308164983daf026995bc0b47c3 (by decide +kernel)) (s 115 (k 6 6 10 0x14b5340847f1c64af0a464069b4078d150bc6406236ae32d7ca77badfd4355bdab59e8c6bd5acc5ed5ad28c194d2c952a85109b73012972372150e031aeb3a92a22405ac828ccb (by decide +kernel)) (k 6 8 13 0xc4d5740fc71678e53e7aee04c14aa53b7b738ae501e8e9793e72a68066a8a5a2953064ec6899ee88132bdd9c2e461c519d180c8674c15014679166976f6457d1f8bb5d285011a468c3b14784ddac060a0732c19ba554a32d19695f3b64814d09ea4cbd73b2dcd1a8ccb05a8bb3a23a6b596700d75dad7c227da5af4799e2216735bc5091087e434d5596d57fcb0a7cb81288a09da5ae1787a3e50ae04eb9b7345131bb7bca4d11d8f930a9615459e429a1385116705dbd96e8b232df3830a70b93e4cba2d470bc7d3a2ecd174e34e2b8533ca97dfb2679166a4394f0d72c8acf6af326783386c8cf41c2ff0a80992e51190ed28344e704fc350396d5813e5200ce58c90d008f86d9e04b4a0dcbe180c6b (by decide +kernel)))))) (s 83 (k 6 8 14 0x74cd39e4490ca8a03d52e4a4cbc23ca173cbdedcd4000e71435d022ef3203245e46ae9e89ca725a309ba7a2493a5bd65cc6b3dba04b0f3dba5c50de65833040bf0defd34abd911789fae5367b666fa24db37a4d2bf29eb1ee032a629f29bd090b97c8e8683b503cb723c86d942809660f57026d5c2708799365923850268312ed40eea5780764670a6879e909605824abed3410de4ed762cab6135c88bc731572e27edf1913c89e968bb70a2214b3da6da2dca470b4e949a7a2792044db4580deb24d14d63cc13f9924664837b04b160ae3144b6bf22239374f92136e64994890dec12c5cd78590cd982e1edde5335808a6519ae414ec19304c914059d3 (by decide +kernel)) (s 79 (k 6 8 13 0x1799217780e4134b987d1c26aac9069879731bc39da6b385c009a37a51732260ce4698bc89659c1b7963cb825a0c925dc199ad8ac1658d70c833ff385348486182e4e030e71495b2877a1916abeae9b246634e947b9de0206535a88b35a8fd60b1706e8467b3c8b1ae06ede35c26a042da8142f808c6a0268c868a1f15f138323c6dc03dd1bb94277cd08feb7513b1e836da45deb1385b77556ef39b2fa3ac018f130b1cc3940c4d645a5609d0578295ee0c788298d09a2d9c98f400c10e6aa6108f7c254e0eb118166cda68de1dd0f4ac781721ae71323519c39ad74a47c7400c7bcac90bb886bc398960b74fb533dad1f0a33049d1568c799b3952bc4fec8f701aab000630e605933 (by decide +kernel)) (s 71 (k 6 8 12 0x18af91ae56084442f2adc3135d24069587724e109e1826efd3508061cf92278f22bdce1e47c5e0cccb45b801821a68b9579545ca48f2902e94af39a14cab60928fc30c62334e9e69fe3b3cc8159739fa20a340b0ac4f232da1796d4acb6c5e43dc8773daeccca5715833c66843e436fd717422571581689a43b90d11f1334f90776e68a15c40124d49ac5b11cb8acf215e2f224d625c29002267859b37cfd0522d94956cc681cc8f0886c94a2a552619d6b0e7b9a52bddba505087159d3 (by decide +kernel)) (s 77 (k 6 6 11 0x524e9597bc16953bdcea1dd6f35bacd5265f5854d8b44b299722f1565d53b5c56b2a0778a12d14169131cc2f78d6241cf931dcc83c8ad0b22c92e95cd3321fa9579064227b923c7915833 (by decide +kernel)) (k 6 8 13 0x8b936d22674aced6addbc4e44c2c4b6ca972a6dbb594dd3a39209b4dc8ee946e830e18c16c71b2a535f4d0bd0eb56b7440d31ed10e49ba4d84492ff27445dd2e2cfee942f4b23de56b1a785ba95e00abc0dc61882001ce972facdb732655c89c8c198a458592e737a325ee5c1ada64f1c417c42c01b14779adcac1998f733794d2ef37e22c42e2b32616a3547d15372e54cdc69b305a59fa3da64c618626e32b001ce4645ae528cb9d735a6c12dd52f4da6742e729788ed5560bb5ca01b07a57391acc74372a41be180147ac47334af7007ad12540d72aa74af0b0e7b9c56f11913fcb911ceb965c83927a1d6488697a162d391d331baeb7348be35b379d6b38531f7a53a66bb5c8c1110b4acc991783 (by decide +kernel))))))))) (s 84 (s 97 (s 115 (k 6 7 10 0x205c18228d13be72a707cb6919973a1a248f40548e050c12480775e8cc68205d1b816198e1512b01acdc0e55f466a8a4bb955269e20c0b12b42f07e94bf92548981a277b8c86e9b3c130c80ccb (by decide +kernel)) (s 95 (k 6 7 13 0x1140b9a786cb60f6ceee0189b5e9614a91d8ba2c574a05d140b860319ac495eeee323e9675ca9ed73c1f23b5e1e14ac96471668b078054e8d1201eba523807bed3a169caa2bd6b42e7b5b0c72c5d728ba301a2ae51787a3574146c69d2e531cf8adad401a302f9401a499a517361ae45357973d04716663 (by decide +kernel)) (k 6 8 14 0x297d42f904342f23e8e876b4a27823ae28cb7da35f7c2cc3a01709de190efd47d189b68b018272fd2c230ecc1257828031e10d321f8e949ba2d1ac14f698f153d8f94ceecfabf28d3440bc2d5a106c0e4362bd190eab04ed75503d55a987a565cc1255c0ef7e0d2a0d11680cc7e36da5c93827791cebaa804ad421e63a190d33aa4eb812c744ab0883ac0b84ef2a4af0645da983bc86e2e932fc0d33bd16bde631721df259d709a8507bd2d0cb09be30190f946b2642a4b3a175570673af0699c06f298df3f36a9d16f5c327f658e74e1f1953018170885488153bd08c482c03d116aa60ef45af403c1a57c3 (by decide +kernel)))) (s 91 (k 6 8 13 0x60da211f8f5933a57e3933048de19f1a731da8dd9414940663519372e6db4b92745538de5c31d0fb2c19bb1e4dc48184960a09ba33c51c83312bad11a47c912668cc19291037a8d6b21a27ec99c425751c50640b80c133d652b88e860a8411751400e990f470b1e84c4b263518de24591da3780cb2a391a2540dec30542ee340709d7864560b2969a6369ba31ae0685016063a1a8c8783 (by decide +kernel)) (s 95 (k 6 7 11 0x35473b7b5171398ed32a53585a0119a332c87159acd0536f33c4b0503a5e1358e0dc2b94af1442d82e07d18970a1f1b636813e10d9ff80d321d84d3a2a6186e15a1604d190e87cb62801c133b8c387b5b20346a31501c750e931a321cad009ad5e096bc57892e2ed26fe168e9782d3dae06ad3c35257a05c09a8df466361933 (by decide +kernel)) (k 6 8 12 0x3aa12d51bc100d43aadf290004e552bc60ad8a31af0e47e2ea416a3e69c38d11998c3bf8e06e1f4f454ae67955a1801873e19333da8dd442d790e123b5e4ce546a16cd35625b666f6c98c19877c4ba9978906a11931174e8aa46ac19e9743441406476be324703b8c3d9c8b39a6933b1c99f64c00f87b9c3930c984d0391c2691d86b5159d3c5004dfcf8b21ce0884bd19ae76f829501c9eb21903d8c46c5a3278528a84a5c807810405b2710c4d2b5191609d14019a73 (by decide +kernel))))) (s 72 (s 91 (k 6 8 14 0x1726c4e7274b89c9e210e04248f635c891258b29b47849b3b1bf36e659a074050bccfa034f148bed1d11687a3249b34e5d73933e9603127322461b1a2ecd12a0274a454321ae7ce1902e47d1c2f1c09ca157cc324332dd6e9c3265833c55ca308813c362d39eac3676ee65d0418d6b9c1e9762e609fa48013d1dac172e3949067840ccb12c06fb4968e55c24423a72af5274cc9d6c1caf614321aaad60b95e48ab99f8badf06436d4068b6311a3853388a18d60de6b2da1a84e3678260016deddac040ccb45722581997a1ae44625a8ec6e0df4a7342c76f0fd2b48b4428cb98e797a854f176fbadd221198be751ad7a345ba7a1933 (by decide +kernel)) (s 85 (s 115 (k 6 7 11 0x252555b428037107a20dcc945b37205af8cc642b81f6bbaeb3c362fd6537580d7210a39e688177391c2af205ed97941a4d40a4c97860350536e9028827639490d6bcc8d9a334edc29d63905b95b1af22703 (by decide +kernel)) (k 6 8 14 0xd9308dfef1af3c8d3ada79c73bddabc49d3bcb5e4cc86c972a52670b97de5c7892ee414b1cf3928c1a5ef40814db2e5b172983d48d7ed6542e51138190eeb14cb78551ba9d1d78cdd6db68bb578b1204f057c6a32190d5057e502d05bfc767952b1ce06d98380e140366c6d98e40f798a8031898e41d56d8d89e57d6958ed053bfd69350316159168b1f000ff445eb0d8d4bc100e9b60855a8db3081d83b2b6f714be56c4b182cf3552219017b995c0c86089c13387355c3c427325ad3503173c22635a20088cb4ab051da3595316aac279828ed2ae0615833 (by decide +kernel))) (s 89 (k 6 7 10 0x4a8d62c12379d3ebe3c8dc4e8c9bbed1df93100d7e399ac4c9001585734850844076335627602edc0b6481c2ba2db2dc458b9d6d97a01c8d8e2abb351a5645e660f1147d648ac799a5dac894b4463dd814230183389ac782e1ab2e01ea921cd7b1e1591f2b87bed43f831e4bc763c0b8551ed64ceeb (by decide +kernel)) (k 6 8 14 0xa992e0b52b6da3444f0e47c28cd2f382603bf0c99ea4c8d2e2ce638669b1a43339928dc19933a6492219f8c1e60071fe6a57d1e326775a2dc6ce1482daf956a23dafa60bb60012ccb85b307b5745c2478e40e43776d961475931ab11b8d2ae34fa22044f089feb04fd11695e244e9360580e60702fd48e940793c8872d4016702db6e139775f0d1693126d115e05fe5ce27ba1a3b3d214ecffea2af455d164304e84cf490dcb3545d1a36745d985217a8e00ca98a5cbefb2c6bf19b3 (by decide +kernel))))) (s 78 (s 95 (k 6 7 13 0x19963c87371afc73aecb49b91e558ac0efc1428e5c4c14cfb59349905b97336ac143681f256372e19b385687485abed31c1649e2e56e46cf478b8ab4c9baad4ac189ce26e8854adc698d06cc76ba4699507243460ce870a141b4cf052a35d8f8ae1a5027430c8d08990c32e43412ccb (by decide +kernel)) (s 97 (k 6 8 14 0x1b9a0435401f0e54712bc1a2d75a434747449960cd553691e55c6b0289b6784b045a347ac26d46a272ec5b7309aec526438523d9c99f8e5589bb9a4d2c5c568a0517d16892afa02808588b25e7ba258b1add994d21a729a537eb4486f97e6a4e182daf5b7dc89b73b1f288239331da44b50610526fdca6815e486899f1678c4feb42695b566934bb371a47476a0ad805d8e26d0ef23b70edddf9e65b6e0fef0242695f0d16e1cc9121a1dc8688d17e6a4d26c10776e69365bb9e053de0915c2811336ac4b (by decide +kernel)) (k 6 8 16 0x1aa495bd4365efbee03509a84ac3be0cd68299c417210ed67bb6077b1f9d16ce1df864cd928a259104f43c40ace9469b39aa561cf72f7d86250b4c8f4e7aa648a5afb96bf152b0647c8d2becea34c7c30e708512a808e9555c60f7234e199026c57408674f948e75e1441104b32cf6bb7d20e69f727b4a834c8b996e9c60a71ba91fba8118de890f4ff5446994c5913a184d03d72ec8e5ad723f14be564a5432c6b45a4547fab0c6ec5430ad39833 (by decide +kernel)))) (s 77 (k 6 8 15 0x721c667091a83abcd613dc46e21d9864066a14da6df069ca7cfd40cf9f466b5af4ae103e77139138f337c634cd9ea4cbb91882f511d289ea838033a64385b96b50984d42e15a835b5474d6bbce296480d3846f0a01d574b6494089c88471a66cc19967cfbcade15824ce0a0be3dac143905f25ab99f9394ca0a41600d7942869b1f6baac7329a8fc11b3d51a644c8775ea81c285606bf35a99a4351a4d0bc4e949a0045c19e2546244e75b70d980d076f366e951a2d177904c705091001730e70ed11069f0bac4b (by decide +kernel)) (s 97 (s 79 (k 6 7 13 0x4348fe7dae09f391ca9839df6a3877de5d9f9c8e34f974a8ffbc6fb2e1285e882689d8e546374d8dcaa2ef2f96be884663018160bb79104d8019da6430da44bc980181775fa5b69171154ef267ca22f131dc8be960d2b (by decide +kernel)) (k 6 8 14 0x189c4896091f4f57d298f072d28c55dc6d57d1d2956c3bbb972e358abdcbf1c8a5c29ee5874a95cb5499d006636ac47a929b7cb39a90f4f558285e39066240b5790f4f75ed799f491fd32a8a84d47e9824002e0312eaf2e6392ae6a3b91200e8045154c8757e8c92a4553ae5274a2e6007083442ac9304f2a2bba6ae8ba5b203bedba01b67fac99ca7ef059ee34c0425cb874590178679956059ede4f5346ceec0a10d0a66fea36e455da2ca9aacf75592c291952e6364b01de67bbb3d198d74b1e798b00975faca612afd2c4aa61cf3052a06634c8619101901bb028d5a7f5928477ea4ca98d7e3 (by decide +kernel))) (k 6 8 14 0x22d1a037e01340037948061e28021ded23d16bb648a80a8b182a22886232ca244f0c21a246995e4a18a1197019f8c6fd1a3a731ba7dbeebf4824796469b507309b5781cce23c5ba443843b35ba435973349033877c49011e8fc7e91a10fc6b864cd96d572389ee9144e592115b5669f9a35c4e43f1a289c6b90ffd28b148b758d3e66ea47048f55c5513e19d3046fabd128944856893a755e2d5ec3867793a08e1821a608ece101e2ca5196c8446359ac1e212b22f3274e521352ba1140031c3228e955873c1fa49bedf158bb7c5433ccd1fe9cca8f6b04dd22d6bd4be1ad3cc85735d5267ab6c03b1e45d8c7247931ab11e257681da86ff1a8d31a35e0c39bed03aa8167b40f9435825df1815d1e0811ed3da54c0e3582ddf4b134b980c2bdac19a73 (by decide +kernel)))))))))) (s 114 (s 69 (s 115 (s 97 (s 130 (k 6 7 12 0x526d47bbb0474992c86b5223c92f122744c98f36acf5670301afdceb80d32ea3bac1e240bce4ebcad763570bd76589dc6d9f1c5ae05fb6d94131e64586db3f8640bb5633609c56c953dc6b53d48767b4c992c4e8350f32abdeb6833846ae2b0da57c538dc199371be49a2cd9a7133543eeb8baf3b489c06b147722e8b799ba3291be493e8953567d9ecab34cab75e7224b1e683 (by decide +kernel)) (k 6 8 13 0x199454f14837ccdea96ae1389c2df9ea70aebf4aa5ab8ad523dc44520e56ad774ab7d2c323dc420d46c37c9d2d6b8dacde53ccd67c66c93a51aed37498035232513d2d0d09aa990402d321aea6895f01f9a2c106a354b1eeb357ca8726b369345b41f0d74a1361c5704c168892455bb0dc68315bdd356166b741b5fbb0f0688d1166be982e2b67b56c38add506a5ea5abaa6dbc2d3117c93f26935d4af9260ce93e95e787a2734e6cd724cabb3eda6498655bb976ae2b026cb5e69267be4fb4edeec79b2dea68bde64626a3b4ce5eb6a8bed2f7bad57fb5ab118ae779aabde6bd63cd12a27b99344ccd4275362dad0643 (by decide +kernel))) (s 95 (k 6 8 12 0x196826064babe37ae57af23e487b8327d1709a66843b86a7eaf1eae30c61674c5408126434f4f84e10a300a3e4b868b0b1533d5baf1e94e4b6b94d79d580d4261701a8482d1728846a634e2b4af96a99355f4f12637c98ad931d8f6bd59f8d1b2ab795be0b9a8cd385c0e237af4ad87e7c912c4126a3c4f88ac221af3a1f2a66c2640745b250f0049034485ce8f34c770cbde4df608ccc6c7216c11eb8666b0c59b35bdfd5c56958aee40b09c80db37e1296bb66faae8783 (by decide +kernel)) (s 85 (k 6 7 10 0xa5a5214ad5ab02b455efd45979a43d1957d95bd152f0242f06f366ab22334987e9606a5e0923eaf1966082a95816a469280b098aa11d2696adb9b0c33241bfb264c33036b59ac456e05a8f4bdc811a76f4dad5b0c8a2b (by decide +kernel)) (k 6 8 16 0x256a2a72bf0b868f8e169a866c4e9942562d34caab514723c19d732e4a3931e31392d0da0363e48f952ccb1be2b25f6faa434634ecc865074e0f56232ad06f8ce9a295fa5698aca680a4c32411e168332af1d2e29123df6912d788c876bcdd20132a5e6b85a0a104655e922c3795b77897e4256b1623328af46fb455a847d1b078a197158d34af5503175165d589490615965892b65d6e2a84dbe1bad24217cbd94a61590f06895bd012e7113e5f299614d1367ad0d321ab7a05662472b5ccd95a04d0715cadea01072b59e67ba0fc6231aeab (by decide +kernel))))) (s 107 (s 89 (k 6 8 12 0x7a5d2074182092bee8b9bf38dbcbe7bd38f7e74355abd5496b8c011605b26c816f99e6c9130f4f8f60fcc53735f9a3f531beda398e3caa19bd3b37cd07da5cc8b32ddd5509953a2d16866409e55fb9ad2ae83dad0b252a6df0ccf69142d83f6f2a6f5a2fb4ab6ca11ea56906ca9d16030ac3699f0f95310f17452ad931e170fad1f85fa8f7813414f9705f8a1f735db57ced6a280da7588cc2edabf95418e876942e1972735d06d7631515f2d16977139920f34fd283fcf2f567b60745da60fe3c89b325f87ac0643 (by decide +kernel)) (k 6 8 14 0xae9e940757c26eb8efb5ebbed7daf4caf2001ef6144da6bdfc7e902c0f4755a570984816ea1c0af33e31217c30399e47337b9304c96d213d2f32694268a87873ccdd7cce59fa64fa231ac3f4f9639211b5e9e445a28e7f39cdd3e59172cd0beacc6e922f9344ab4aa9f8a4c1e43729219659c0d160f02eaf45ce41e878730af46fb6721dea8882b25b5447a10ea76dd605c67cf0e3660fc2f5c3cc77590d79aed7da858678fc2bacb24b5f9ea957a5a8e8629f3dd2d4c7b2c330ddaf05d0fcde9aabb335b27bedce21ee9e3de9d2d3bcc86106f423019cd13fa89f32636a67354e729307baf97dce870e53d0f723e932592e1775c227e3deb3b8a7cb05a21060321c24c9858a65df6e978524fd24b76ac6024b1482d019081a2cad0188c16b24c08c0e83519b3 (by decide +kernel))) (s 103 (s 131 (k 6 8 13 0xf36ef9af0dc26e92cd8ae8b84f379db84528bfab42ce6a9552cd208362901c775e0e8e13426d1785db2e3c400f7da0447559d339aec14d0eea96c500e88523df0a88cf1435dc29689b07362869a4d710dc7be15d76ab5e2b3b80d26c375a5164309a4762e092ee62ef42613f5dacabd7d68775eb45b8c5267a201c8d76ff7cef671a11d0bd2d159af43c68bb5bff85e633ac52e1eb9d31ce60311a73 (by decide +kernel)) (s 127 (k 6 8 13 0x8b50e8792b1e55daf84291442c46092a164a6c04cb06bc510b32e2bf51ae083c4c1cdc54e29a1f63dda79097a9e265834c1dafd44388d09bb5d1754d8b4e60c543796f44d7d30e6db7a9a75a7714eded514d0ba192cde4a67c3d39d0b5a145d25932de8a874ce1edb2cfca0c79824f6e3dc82e183ced7887b98d39caad7860f7c218a19ed1ee6218bc94799b3a114d0bbac26a571bc26cb286d4bb76a2fb6fa37c9732cf8b4e67909a37ad7591afbdef98e659996b9f3c09da654c4d1ebca76f94331e6bb56bc8d4cd6628775a253833fae224c5d683aad953bed7ba468b0227d7d42b11f96c996f34e87e3 (by decide +kernel)) (s 133 (k 6 8 11 0x3b6fb9b076d24421cd9a1769bee997e682ab5ce0da0a5b8f1d2dcbf78f7d12e7c76b72f4ee3b739f922daa784ef45df331a679b2d688134dc6775df0fb0c2a69cd06c5c20901a771dbd598da383eb0de89c66346a1bd13169ce460374755f43d6fb9e7aaf8e3d1ac5e29df34d3988c946ff0036df4d012a5a16098bf4b04a1f396e60139d2d0af748bed4061366baaccbb4a73d40197a89e1bbd35754d1681c5280c63de18ae56857f57a3188e82166cecb (by decide +kernel)) (k 6 8 17 0x1b28347b8852eafc4ad046258bcad4a9743b4da50f366f933d0f11aad04a009b0c2da2ecbaa70d159e8599715dcda6457a5b9403c8080a0d8b25b44e5d00262f33ce6f57761d4108f2bc94b2699e22932301a16d90506c5d969cd944431799f2218bc468f9137de91ae61fbb2fc6d35684a0791a2401cd82615ec7654f39b04cc623450bcd12d86f75e2b4ca1731a2549c00ccbaac6b (by decide +kernel))))) (s 95 (s 127 (k 6 8 17 0x85b349b4c0f34a5277b9b7e0f7f92e56a8bb5f2e2d0496ab76bda90efcba5105257bc50dbd33a4d05eea5f7337b8c268f75ef14406df2b25a2ca6142536e4a95d598d0bb4df346e0e018b53ca79321f9e579c287994cd0af026b419b7051ae9c4aeab79a674bc0b8ad126983e2f2a64bc39cd0d2fa482ef2298a7cf1dbd5f2f1bfa0d8b36785acd1498c769b355b40129cf59c2b9d669781609c254e523be57a98e2b42fb3479cf519f291584d6ae0176a561378a02550e6baaf0709d1728fe3 (by decide +kernel)) (k 6 8 13 0x4e1cd6f0fb34587e3e1306ab09bc7aa09a05854555833af2b7588585cbb9adaaff1e0424f94d2348183aae86b5b4d60878145e895a7e17304e8dc2fd5e2b1afac59b17a171b70b808bc6b81783150ca87e61b759876512689018d363de689779b15f09817c3355a1daadc535fd81e0c4bb53171b5880ba1da572649ced29c4a693ae5f9463cca2b1a613600ed8a3f3b3211285a5069b1783aad2b (by decide +kernel))) (s 91 (s 119 (k 6 8 12 0x6b440d74af3b74f742adf6a2bf25944d17468a57d21a6959e673e455d2bab01a7d5a5a0df1d0da689f4a1c429c223f18d68c8d3ce50bf5708512b89c6ba59aa57670297aa0f0a67983c6999615b2b287239c2d42d690b4d68534a66b7c32d0d9569d990a4cc99a76b42613603f35c92a569423c371cb88381170398aca4c3facd69cd783051af8196d2549cf02b9cd9ae1b739e5790d31ace6f776211eb234bef09362184d1a42f39a035b834ae2b (by decide +kernel)) (k 6 8 14 0x3cb05509b15df0cb44db7c1a91af17db705d367b0ae6252890063c1f179cfc8e6c2d5c6bc56c34e60bc7e00ae04c7699c36cf10f8bf5814ee8890aed4655cd077350e0b5f2de8bbed1a6fb5060d8b59a2981aaddf0e1cf578f1180c966b54065581674c76e9ef91395719b224fa77452be08c6d3cf730a6d5c560b7dd3b8576fdf27a7c89d59f0f18cd32bee0850098cd79a87e73aceb9761a5717ca52f0629ab95273c18cd5caf336d07277ccf329c1813f190cd6e9193c4534d35a97e0fc2ad99a1cfaa2b0a6e96efa932fa9dad09be5f214c36e525715d256bf0de1b04c39b2646034e6f9866b75938570f8c36cf2324369d2d03a518e2b11a0c6b (by decide +kernel))) (k 6 7 14 0x35416a0a136e9418ef4025bef3a67a36332986fc5f979b51214c5255c068362d16c5f63c6d70a887018642fbe02956f17c97c5660ab79674342dab36efb70faa34c269935bf95669521147678bb3034003d4e1703a20762d554664f86059d3 (by decide +kernel))))))) (s 72 (s 57 (s 91 (s 130 (k 6 6 9 0x4a3934856737a0e53b9b1060ce7217ea40b14a7703de98e50645c67d227418d643795a8c82f82f12cc2ee8b4702c4156aa1df28d4ed21b6efa5f06cc09c0c4b (by decide +kernel)) (k 6 8 13 0x14d1c26e1d1a1856b78edb3dd216e1c1943218e7c0d7098cb53a9a1440ab12d72c36126332cd29cf10261a159d322f120c3a272d227c16e360b8b3da9c2ac92edeb2279d2e9f8e0689197c9204b48de8663078881cbb70dbb465ba19a53b98f94d29cee9916a4f524b04d84a82709f2fd6e054b6f1743c48f4e6058270f8986af8a9f03e2a1ad7a98c8968b5741aed429a2023d39ead23f0025cfe3a190ed307a65e8c7a7c972533c97069b6ebf8f2990d6a08d96e92033c8b1aeeb24cad702f5ad724b5cee88769d3fc2e4e905a33d4f8a3caf83a605aad3283f0173454e64b704e66bb25e9a033c2b25a39767e94199e359292d1af8470058a61b8569cd32b340b0a3a645b73 (by decide +kernel))) (s 89 (k 6 7 10 0xd50241779d3d3f5c0fc709b85c12a38e558172b8467a2e3a00ac1992d851b80e76b37078f62dc69d0025b34ae765be50615a2072a25a57a9f1baed9c3e941ae5b874e0b59ae096d1ee8a361ae73af1bae6981645c3299531bd669f0149a72a200e8394f9d0b72833670f701566d1634db307f1cc51e03066b378bc1e2931837d5b531a16b9e0c5dd643 (by decide +kernel)) (s 97 (k 6 7 13 0xf96ac5b2761d77a4d3c789f08384fd5dfca45caa2d0a6d9bafce831ac96ce44f8325bf5ce50777a57e98a60dca1608510810a4a68b783f1fa58f94dd21755da4f7339a030416260ed614fc68321c2470a000b4c2172b6481a015bd3400cd139a97a91d742c1b8d56e45434c864aa3b92c0a542602695988dabaca9ee921a2edd05a90ddae0b01f8c4b (by decide +kernel)) (s 101 (k 6 7 13 0x18f9c0f349a66bab35af1f0079a66bad78334e1e69c3f8849950d384c1dded5e9f1fd6b95bc2b44544f8389bb43974bb31e01f25830e68c906d7064ecc260e0ff983e0f77ab3a1ca86d61ddfe312d325b5c0178ad9726843a0add6a28b8d4fe25ad3324fbdc0177596da390dc27d51c0b7cb1397a385664c8b (by decide +kernel)) (k 6 8 17 0x74a176a152de69f015c3044bab3d5c02a24c4f3da8780278a7eb24890924a24e8b9cb0d60f41afabac4221b160f9743c002c544b14fd623c1a57a9cae212e0912ec7a2c1c0b25bf5a560b574ce1e220625c4ba1a2f94a13c1449a9e17aa6079a5b65d8a5c46dd3299260f92f52e40a64b578d45bf55d988fc7cb87e0b3795d9e1c46831aeebd50bee8cf24897c3f887259f01425873a18332c8929ccf61a6424e1fc7a7ead9e24f92e64911da90dc1f8eeb1ac46b803cb681fb47a780112e25ba40fc38e4f69d016f4ee9d0c8b (by decide +kernel)))))) (s 63 (s 89 (k 6 8 13 0x43639c72bd4ec3573800669c2777aabf759ad459ad42adbf73669b5ab8ab8eeb14b1e4a6cc0755a56c3429235cbd5e95d014d5fe007b9c10dd02894f5ef331a97b252f31bb4c068321be4106c28e2bc222cb41dde3921c5ec06dc56e20d09dd06d63d86bde1b479d84180eab1ac12277c98ed4cf74e1ba656335ebd9e335ebb160314b7731b674273933dd0eb19bc557e7701a821dcdabc52c5b0d14bf3b5ceef401e2a5ee93b6884675d9615b0de2c5ce64725ae73ae7695eedde8a3bab57a5a91d9365a8a2c06059178a578152a6dd388c36a83190e95db857aa39cbe568f2e755be4d6eb05a541545a28568c466358f3db556314bd66301833 (by decide +kernel)) (s 101 (k 6 7 12 0xae1d560556fb70fc2841e76f1e8496b5829aa0c195050d78e392aa1c968b714bcdbc178d1f839a5cd512e0d73a7362e707b504df982dc3ea4a98943da51c0c4bf4b1f877dae30fa97e58c4b05af93675415916b9aaa5abe6b59ba7c70775ea82dbac1e20b4aba1a8c0b (by decide +kernel)) (s 97 (k 6 8 14 0x1163d0210abd7faeeff4cd17016c1c9695687e250623aaf95ebda50bcf75fa6ab064f9c853f3fa6ab418d7b95da65c07b90125c6d6aff4f5f55001d476ba703856232e033b4e8ba000a283583a578014293f530a1623e5aa03c0f9429e7345aaa8c6a3b5fc774e113a233a4b01e0df38534190cd6f8c7fd5242acb065d350e6cfba42c8b050fa5845467cd00db3c91ab07ce0f9d0614d569249b8203916a943f2dc2222abddd24141c1311ae4784af4d42392d5304466f4ad3241f9caf801a2301a5788327b9dad474a23c35235590d6a672aa6864c976b01c0c4b (by decide +kernel)) (k 6 8 12 0x1a99f806f1efa791e2344f2da5b708544b9728b6da8423c1a5799ccc178c47464923c9bb4596d1ee64d597301b6754f110be847831aeeb81a088d1d280259ed800fd41eeb0ac18e44fa71aeabc4d1f45f026d4da0354bc96840ac32d4fb2a0abc4f082517c12951c161cf122a97d8d6ad181a301be312d11aeab3515abf0e95ea75249b12e5c5acd57baa5a9a3a765b0412f83510312f15e6f8cd6ce3c6a635dd743 (by decide +kernel))))) (s 89 (k 6 7 11 0xc54fc7d4f07ee74abcf6d0aa3da010775a563900c35fbe9f758288dfcf6c9557032f554775a0c6b0489ee84372b8dac4038dac97a6a30506ab5f88013c56c40c585789de0047e090bdc1d638f0eeb1480d8b5525ae3fcbd006a302c8b04e17526a2abf30dafddf6e73400304bb91e05d2d055f511d1615833 (by decide +kernel)) (s 97 (k 6 8 14 0x2d37791f55a8abdcd2dd1288775a590d06e159102ec0a0dfe3b9a2942d2f5047c1fa6d8470a93fd7547975e9645990a0dfe90a0214da643f1fa4188850865342b3dba5a325a26005d05032141afc7ca45a168f1e322a95d5729f191f079ce1327a2fdeabba31be943fc635c26a819f26a172b910d58560cea685e45bd344ef54dde959d39ce82ef412691ccba4977d2fd267e16899496fb4ab9aa1e43c1912e555db88c32036ac4b (by decide +kernel)) (k 6 8 14 0x1a6b4d6e6b7f1e1c8f5492744fe30da45a4a78490f8e5cc6fd5e6ea984bd627a8da6e130d6cb17e1c9e83d5f18d665dd65912d2f4fa447e71af4e4a43f39a0c5ef25c181957e974c0f4b2c8d72ce8c2b7530da4c34c78c69cb5400ab378062c7282c794c6b32c972b828ce026d156e6b5d2bf752e2adcd6f0af154969e2795e72458d783aaf53e15237dd7cb741c0666a6b0cc724186a8e8bc045c0d2e01d415e1dd5695291be0eab12e87e92dbe7148d75e60c547c302d543bf1f02d614a954aac14961df86d4aa43f401465aad0c954f8312c1684d03e8783f2e00f51917e95ef4483fc1142d72fb9bee84f07559d3 (by decide +kernel)))))) (s 78 (s 63 (s 95 (k 6 8 14 0xb389c3fd2566ab7a0d43e892ba3b25cf043b4431ed4d2f02c1893c71274256ae24c36b1feb4acd9c275f728a8e0f32c55152c36f9147e08f2c4156afeb61a2d7a566cf13141cc4a5ff4db60b11e0cd2e7f283cc1a719eb715738155765894a5893a18978ea54b3533d1c1ad65b4cf5bf2b468e9c02c8bccf9f9912e2686d8af323b4498ed8ad4bccd5173dcc49145b448a5c932db83cb3225b8ccb4c9270e24cb6b8a4a06a28e0b5a65b54f4ca6779f2d929f34deb8c89ecb7eb8cc6dfad3965f96cb5066cc369b783e538cdf29c0a457499e1b794f566361c662a2bb913334ba6f95abaf4cf169305cd096cb6da8df5334c06c16191e3b149dfed0b9daa7f9411078c934961be57bf97f588c6b (by decide +kernel)) (s 101 (k 6 6 9 0x3e572c7fad9795a55a786a87364bed327435af155e38779af56828c0bd4a9d6be10cbf65c1aa97670da7981b0d72959b3255251b5279aba50ba8c18161cc4b (by decide +kernel)) (s 97 (k 6 8 12 0xf9f3cf3c3eb94a0c6f357a352e1ab73079ce46e9dafa5dad866ad4ebe30a74b7cb576bf9d0774e32a1850c86e942ec750ec066c944b1febc3b27e9eb256215faf86e923e770daf46517b0c19a57d9458e406a5264f4703433b59912b44a666bc6c89dacf682de26a346e6ae98095e8f066b5b885d15472b8a92930e0aa97327358a80d0da95a01ae2b32e66b1c954bac96deade933c4d0992edea5e4dce920340944cbba8f123b03cb852e6bf192a9e8870b9a523535009f89a134c8538b9772da5dfc6646e66b66bcc96db640e2b6ac4b (by decide +kernel)) (k 6 7 10 0x7660011ed219ed800584ccbb37f9068d1917351da419d668f4c8de25c5e67c27528902d19a0d028a42cf691f4f8a32c928dcc917af43c9265c56a3a1917834a8b49488d6688b3d882b44efb3ce62f5014c86897a9aeb4c57608c0bf513f03da0445d9f32092e056ecc19a73 (by decide +kernel))))) (s 57 (s 95 (s 121 (k 6 7 11 0xc60999ae331cbda72bc537cad252f352e926435de688e52217bb137cc97662f771c28ad7a43c47c6d4d866a27c5236d96ab449c1b680d76623f1cd355bc2cf2224927c516d08d4c324597c53948802f49fbfc493762e58f998bf32e332c869b321bc3861b6dbb04765af3f2cf395e70cf2916659a89f833c98620f0f2ecc4683 (by decide +kernel)) (k 6 8 14 0x31395d72bcd1827ca6de26883074e169b76ad86278edfcb0fa7074c0b474e4922fa42e4368b29e0ceb86d13cc38349d6734b3f35c4fc7893a1ad6691a5d755b3962c1b86db87a21a624c57b8e383570de0d5fced781942d6ae0b44c1ed5a869b53c57bb51e6893a1896ab7cbc5316af6b74d17060d9e0feb4acb260136ad48c73c1a570e4d8e086aca6c646fe9484f26b1762d21e6d37acd996da6327698672688c8909e27299971b5b6da98c19ead002d732ad7c728b6c5a732196d4bc26a67eb1265b4d9b8d73f91170b1e33e5f2a0cdbc6d33a9012854ce86b9c190f2b (by decide +kernel))) (k 6 8 13 0x1a9dc88fbd87e483729c4047e1be50e0a0bb4dd50643f19b7c4ae7c674d16bcf6c8dacf851a4d23ad01e84f6bd3e8699439042e8b35f9ebfa41022a02553f8baf312da255c5e6b29b566cc4b04ba5d2c3868b218951c39b923f2c530dd3e785ad589680d984d500bc10057eb0e73a3dd262c70db77a5c9861c2b362ba2c6990d39833b4f832367ce49f3b934c89fe7427346cdd259029a669d3f066a14734e8b8f9d2d6bf2d568978fdec5659785eb46b34b34c981674e864b347cd1c29959cd3c9d78a60ef4271321e4d33bd4d73bd080590d0a28d39ca53bced3391cd3e595a1f4394e71142bf9680cb3533c4b8ac8b (by decide +kernel))) (s 97 (k 6 8 12 0x39ac74bf8f29f3d81a82a57c3e5b38d37285e5395bd7535b815ce6a57836ac8729ce626879780e69d322d1529152b39d2edf695ee34c36f912b0a61833d522d53252c6f4a212a67f02386d4af399d313c5c36f0c8e1b44f2419abc6a3f3d5b2c6b618a78bda680135cf0f96298922c86af7b2c6bf2eeb46aba261799eda1e085b15ea837dac1777996f34c92b77c29976684c476347719517ec6985e6992084e2b6ac4b (by decide +kernel)) (k 6 8 15 0x8a05d953f0df68943b443a387019ea51bad0401e0c3c8928e8e459ad5a229501638e4cf240497988f730e510e1055a7088c6bac897433523d2bd29c4b24d0c06c1f5445f3158ef47fe8de08c7e5be62f61c2da2e1213649a98970c9f8aec3023418d665dd7ab0378eb4323261356974e3911aad735d02395a06589775d289e2739a35d142c4fc1c8db0579cdfbde6fde345af52b402ee9b24d2a312f861cce9da4d6c8d44e831aeef94850109cd569916b9cc8d702df6b0a3aa9528b0ac19a73 (by decide +kernel))))) (s 63 (s 95 (k 6 8 17 0x313af081d3ba5757e2079d0c88b9541a633ae2ad427ccbdf05970cb12e769d1f6f1f85cd203fa4acd4bbad72a5c33da8c097433da89726b312af7c958c36817f101efeccd76aa5d6805e4b0da63820ac920c062782740bd667e307abe6bc598d441c46331af5f5a566cd76e2d83ccb8bde6ad00d41891e7eb83d86bd667b506d95927e736f69ea8ae6b305cc28ab4f2795e767dac37c4934d149c1096659168933e1eaed62bc283c270ad392c06987d06c9704635a9a0d04b6d9797337cacf826bccf2797a6f982714cc6fd3538acf3298273b64b4188c6b (by decide +kernel)) (s 101 (k 6 7 12 0x18d55b73686c5da7f36736765b2d7eeb3507c5012b4cb04a05523f30cb1c552b9add4db993128dd69da6540bc10d991614eca52036f2580c332a6422f72c4c1a903ed19381a8c4bd4c00e505af55d3558a519d58314a977ac38739ad5a049c1a8c0b (by decide +kernel)) (s 97 (k 6 8 12 0x2db6467ce4133ed285d97f554cb6a90635ba92f73bae6a6b83fcdb0ef519cfb3ca6361d8c36a9ed6ff25bf17e7c66aff57bfc79cd16a0c06434570d453d9c198aa1ec100abd7fac54cf0668900d4308911c90145b35c0d16a0eab4ae968fe11339a19edf198d140883034ac06c92ce8dd094783448a91666c216891c8809a8c06e65c9c0d02e47956d4ecc0dd6d164180ccbdcaa88f72d5d06f8f4b72559732225039a90d832d70a5ccb75257039add4cf25b048aed44067f81ad36f9deb92c4b (by decide +kernel)) (k 6 8 13 0x4953e9f298cc106f054625c5667da41992aed4244acd9ad19ca5cb9535012a40f476adc159ad560698e2b066958227d38d755da7b2d5a2e9659f3d0a2b953087be74b51ea40f1aaafb2fc81ba007696a0385f2a075055873ecedea7d2cd608cfd3e2b12e860c66a8c7a205c0f55c6d03fad8cd62829a166b3944d97881e0b32c1760214d47a864c00d4596238c8668bf65bf1f2a35a635a2d1d0faa49b7dd8bb4e1013a11d9615c2273bed56be77c25abd04603ecb1704d96ec9a22f4d4605916093535218518c19a73 (by decide +kernel))))) (s 57 (s 126 (k 6 8 14 0xe53ae3b40e47f39b371a894663b60bc4a24cbc054d1214f55ef44b5782e9e2673056c9c856413998ed355ecf3521c256b71b800b49b4dc0fc9accb2d0ba1916b93ae890241f495f299e47ad6198becf229c9e62b22b3dd6fd67b60bc6bcc3317d9e6a45c537ca27c6831ad9285e58963d139e3315fcbd2c76c93cf8ad56f8eb26c4190eeb25ac910574b42f82f32b480ab2c8e48f5a4a6e4eb24a335ab304580f978aeb25848ba51ae2baacc6900a4efb9367090ac628c4b4fe4c78c379ade98e6ca6ff2c8b92a1833 (by decide +kernel)) (s 153 (k 6 8 13 0x1ca75c123f9cd9ce74f3a6a7166fe3366258ed3c89337e042870e706b91c48d983344857b4e03a5d371a6be7ea7adca6810d312dea40f2cf8c10a11fce0c667b4e531799e6a9ccd8593a76583e736e258e4d44b2da790664371a8cf524fa16899be998174322cb2b94e10c46e7723ea44b6664971a990bc4b66625b2ca53253a2a9a503560d36897fc625928d6997187304580ca69291cd9d28d74ad425c5755f2c1e4943f108f73291fe88ccb97685cc6b8adc6b5fcbf40c32c8bace9e45153792512213ce9c97434513f28de426b367596beab55b991beb2ccf699a4689bf04d1c2529abb48d19612d2ba5ad3e1e654877b51e78faad669b052ccce998eeb (by decide +kernel)) (s 162 (k 6 8 12 0x1ab7489067aa89aae1329e2eeb29ad445d2f8b07754eb253687c2b315c555a5344cf4e1b156f0f12ab46999d5683acad55f832caa9b721aad3a097e34669048a044a471da05ad3dacf6dde69018524bacb568bc4298ac76a8c1680cc64ab404c35478322d56aadaa31a83c1b0d9bc9bb05f8f56937cc6a01bc29c578c55d0f6b81ad14d9ba9770212f4bc6efba0508ec356bf9f8992c104c6b24b8d6ae53259a68ed53582dc180c8bdcedf848a0a2ad1db812bbae002c8b01f17b961b4424a3249361115ea48f55ab5e084b0195649b (by decide +kernel)) (k 6 8 13 0x114d2b554ab7ef067aa0dea887e4c93c116ab5c990330aca699e9c3620cc6e0cb2e34d825825785087e3acc904e493665902b2c2649300cf94cb9706437c99f81464596513f7815d68ab4594a68ab4159670755a2b8d0ad02adc18970d1c960f46e6ce123a7306659123678dc6fdecb4820cb6f931da07e17208a0524c92c5ebba8fa9d7f56f410a7702e698ed321aaca8ecb22f89b8d2da97ad128d775964af8a2ce0eab5536e47f1da68e740bed28331b8301a546dfc6258ed848e6ccc6d0c198a64827249b32ce13500853ce434506645b33 (by decide +kernel))))) (s 126 (k 6 7 14 0xd7c01eb475f5680ed43c514faba7cad9ebde2915b2d8bd06658d74a13649178de65c6d8be8643bac72c7a01bd6885566a87b551c7337d1d3984dc6a711686b4c8b1ca778481eaab5d399aa1f3460f374d591743066636e86819cbdde87a4b98d087d9dbf06a5e8537d307de6f8b399d0c6459b3 (by decide +kernel)) (s 36 (k 6 8 15 0x3d78bd22574d2c76e64d9d64014d4a6a28e65993666a479ad80669cd69ed64906111d09265d67d265ad309a47cca8c691237dde659739aca6acd22eb3a7ad3f499799f074d6691e9cdab75abcd859f2d56896578ed36566eb9086f75e975929a618cb9bca699e535aa19cd08e2b74f8f473925f997d49b7b4d32f1cdc6e88ee233dac2b21ceaf34883a6891735aedabcd305dc1d3f54a00473666b4590f4439359909705e0e9795a9c725be7c100456658df77da7401c4e492480c399d3446fbbd122c720cd39e6418534cb2f3d528da974a45a95c7018912d1bd11bfcb15e2ecb5301dd66ce4b (by decide +kernel)) (k 6 8 14 0xf4ea9731bcd68deeba09707775d10cd66cde248cd2babf0649d58a93c6bbbccb6481f1921c207a8c8ff4b1f8996e433284ea91416a312c52541537c2629d4ab6acc033a1c22210a82c92038f7525864471da88bf074c534598f50744a3543d532568458d60c4e70d53ed2a096b90c83732c868b2a2fb95aa68abcccfbae12601bbd288f25f0cd50fda4e7022c526723c2f85369842e1f2e16190fc7b9dc8964933f368051eaa5643c19b3 (by decide +kernel))))))))) (s 84 (s 126 (s 107 (s 89 (s 70 (k 6 7 12 0x434468578a1439ae6dcd57082940359128f164aaf11a65bc94992dbeea446487ac99dabb08f0a2a3ad369def417a2d521def5f5be42fbda831aeeb5cd9c8f5941d66b354fc78b3440471aacbd645bed1bf8b45afdc6f95b57dde5461a6da39d61588d7a2aec9a8d20237f284f4d158ba2d8deb22d15065b78b4545faa2ff207fd3d341e455fe6bba8d7a7ebdcfd6cb0afab (by decide +kernel)) (k 6 8 12 0x186c9e481257bdea4e9536897b260912f2b5db956f5d2c951eaaf7d93aaed4cad6c9dd32a64bd46a4169cadeca9345a94ccb0591aae169dd99e5efbad46dd7251bfd215d3335204c0aeae8b82d54542b04e8e408d49a578930b25f23a6105f56a9ccf52314b893252bd841764e867954b0f33c454a9bbc2b7adf6a9d7307bf71ae56451ee82b41caa8d20bdf0bf1c4792aed680560b22c20fab25f485624f4c172a2426d8e60b0f61d648fe22a61a15bd764f6b (by decide +kernel))) (s 85 (s 69 (k 6 7 11 0x94dbe3e5a58e501b7c3de6bd1d68b7541957894057e9605b0dc3f1d2fd42b2a55d2f2cf2548381f6619acafc222dea9be38b4f2cf2bcda6593024c6cfb9c2735c33555552f849670959b2cf99e6dcdaf4dcfeac4e143956abe5f5685916eb092afb3e7e9ea4e72c34aea0b81a85e539462930e4e5855624e4b (by decide +kernel)) (k 6 8 11 0x55b68fe84a17b5fa70f1cba7cba282c574bd198d410795f99127239c9d2ed8e70946ecdd0093dafcba618f4d1429072376a39e591735aab37cae2925abcab02dd4397459ecbd3c52a42eab22cc64a8ddd50b25be59e56f7ae1cc4b8e4af83c4947fe50e59f2d46b0cc755c9709a5fa2a50b0ae1279d3f88a90333ca68ba5c48af42afd215a2a0c0b45ca2299fd9a2f46234aa46bb70854abe5cd6aad5c0d14cf0cf25db379536af583ec6cd6d48b843a2a31a1645d33 (by decide +kernel))) (s 77 (k 6 6 8 0x16b2aace04adbae9b529c3dad2dd70b91ec369787b415caf5e47c90d775aa4934125f8b64e1215caccf325497e2556356794c14f3778560aadd2b819b3 (by decide +kernel)) (s 97 (k 6 7 12 0xccf2e574668e96bdf0722aee294007c022baedfaf5fc88f4af72c746fc72a74e963904c0d86a518da2d5429eb4679482f46ea5b68fae7a3c7d58a8abb3c7ce8c92e6b8946f8f0322b18a8ad57759e48f0581a56acd66e1fa4b370fd22576e558178a9e6b9295eece5655ebb5467a7ba78c1f75c0fd736952c64b40b0bf95d645d93 (by decide +kernel)) (k 6 8 12 0x62d5f59bae88adc1293540678b31e66dbf1e675dae029f257f118eab6ac56afd2357bc8f3cc0eebe1f56f3605169f54295e32d5ee15e307bd7940eebc66f0e6918ba18da292c6bacc9f038e69e2815598dacd5f59ce6f5c6d11ba5e99adc6634c698df9baaf7abd89bd3752a5ef2c1af2c8b4aec98a873c0678f25a07caa37dbe49856a98295eae1c0c3235dd6835268d657c90521494058255756b0ebcc635ca98e3d2b92c86ced7bd465b52b81d57a3 (by decide +kernel)))))) (s 119 (s 91 (k 6 7 11 0xeca9d284dce8f34151bf17b9819568c94268d68971b0cd87b955a3d0ba93c6025ea391aa84d33b8c39e0c26d009abdd00d78c1d030c46e678f31b9f14a9bcc1561cf3301cf740ccd157a923e0093919ae869a47ae64b1ad69d9314d1fb9b79af8e2ba64a1972e670e716b981f96a350867e3e5546a4d504598d79c071b2c1d00930c8254e4cc12ca83155a7432afab (by decide +kernel)) (s 101 (k 6 7 11 0x45d523fcb5db699bcc905e2701cd93f16bc3191e2935aac81d0dc699fbd26b9721b823c52bc02ed3641a774c578e337061dc49b0dd5c1641a6ea136069c870cd86b5fa115598a8d723d935a6c35cff45b69b8d332e2b (by decide +kernel)) (k 6 8 13 0x39aa1ce65fba49f1b2f65f41cf0e837cec343983e533877b26359ab246bd934cb9f55d5c61cee9d5d0d7327e055e4eae3d9b15f2d17c96d9bd5d332c96ab7a209a13787414b134709bc365f1b9365f3af3ba7ab418437b503d5bd338eb4e2b2675b58ee5e072c051af29695eb79b64fa8ca810e97abebe5eae5b274186d16c35e98d341be71499769566d7695631e2b79a4704997dcc6b9cf5f47d3dd6b1d949bbd375af41a7c5a0de04b746940a672660a65af34493763d140dc75971b374b41a5dc3865c5ecd5ae5b7ab4a45a1e646865b9341a412916866503f2eeb (by decide +kernel)))) (s 109 (s 91 (k 6 8 14 0x1591da8cf9538c59b236fa618bde28fcc8997c6d3787414689922a363e42f466abe24947a314d2b5ff7cedd381784c66c0d4e05719d3a711bf163b606c3acdac138de231a7311b27b24af02dc6c0f472375a21da05c7c061c265f1da54ee954ce0aa4dae8629349570346b4d96d15aaad800634e63b4afe281a391a8f142a36a9d8b8cfd66cd59be74e17c6d9ae3962cd805f28ac934a2a82c0d69a8ec996d0533c535e02c9d5bc0d72677384dee61303dd3e91daaccc7f5f176ab5e894ec7e2ec04cd3a54e49de981655b8d94b1c0bb20ac769d24e0c9cc28c8bcc9a529ca559e175234ab774fde158a4c6c36afab (by decide +kernel)) (s 83 (k 6 7 13 0x3dbadf80ed1a7b7b0d82cc30d3164dd23b60b5674aacb25df592eef7c2707635ab31a1596421c3318e8d20697761a5482f067b60fbbdebf1a34d1c2d2e5b19691fe8268168ccc6c9c57498ba30c878bf5ab33663b76fba064937a9308cda6dded36ef318ed63dd382f5536ed63b60b4da9dcc6ace182b2723 (by decide +kernel)) (s 95 (k 6 8 14 0x6946fab07d9f4b14d4759152a50daa1c23af25a321f674b0b6f8da146384c33d39a8d386c5aa5c685fcde0be3aa7466cee6fdf6bc4674ef0ed55347f7812338da096005a8d9747de6ce1da8204c84e6cb0763d0d8b566ab46964c78a867464379af963c5351d3715adb17ed40d8bcc6eaf48931fe60bc2714c26b1e40d81581764d96af1c84715cee2a74d811ea914e13ea74aaeb1761bd22b59af7b081f1016292afc0f69aa258643b8a7aacb4ce35af3a6f8b724a402c5e45c463a3acd8be6f05c2c5263d1fe54f7bfe1d53b2d56b83cd378aed787993611e9bb93c5b14d8b8684342a9c5eb360f33cd11393059a6a90e207190556f42a9af355ae244d350ed49ad598f8bfafab (by decide +kernel)) (k 6 8 12 0x2d7af71af4673499e46accb69d7759075e1805a266f31d7c6d56721474361b0c71bd59ad3794dd0c01723c1ae58fb253b274e935d9073a6435cd918e0b413a7b0caa19caa9c694aace1364d69c89daa52b58f43a2d3fab14e1e955469c5304ab826988c3a0d3d0159b302f861378f05b74b6785d4befd515a1cb705a3cb702453a6eb93a4651bc895bd5a73fac870905c14cfafe3ea6684286ca0bd5a7302dab (by decide +kernel))))) (s 121 (k 6 8 14 0x129579c76ca6fb8215efb997b34cf55accd2b450a59741a17b933d421f14d06ca6a9a72d2a3d9a8362c76c9d86ead5344a1665eaa270053eacd6e1d1265ca6e867d53b27659ad84af3664bc5d0b875613586b298ecbb27e322d122995ad4c7908ac29a4d8cf5fd9a20242d35a2d99b1609538108725a70ab3535b67a5438751956458ed36e145c85309fe6d9f94be56d1784eb6b1029ca48b49ff5dd695e63a1a8d568ed5248c8699c3985006b37882bb2c9735f642bacdb2d2a2b41d572a3b6d9cd4ad2eef5da6cffa56e15a4d339ed43cd67b5eb8ac97afb6e63506d96879aed2acea7ae4bf5b4b6c51aa628860a17c519773496af5196dd631ccb566a95eeb378b8a44f297341f5614eeb (by decide +kernel)) (s 103 (s 118 (k 6 7 10 0x35c7afd9af440c5facd3514325a071a4e6864b699ce4c1de02c99b321ac353bbd60b4d6e9a77a134d56c5721a64ee88321fe53bb2b8e7367a8dd70e8dc39e227ffbe06a17d9fbd09599971b71e23cc778a68592d02cd9ce68e6b2775301cf07a97590e3d487350aceabb59ac2e834c6cdef4fc9c764d2b (by decide +kernel)) (s 116 (k 6 8 12 0x4e74bc229d75af43f4a52b0cb3584d99a99028360b7be550f5a18cd9a56135cb81def253a3171a18cdb82f799615f0e576fb4a0d349b72a78301ee70fe273d7a73319931da64dcdf7de984d36ea6b3f343b5eb82c06e351bd909be1348e944df727ca1353992dd621d3a705b17a5b2ae4c0663919a4d3654780ab542b216e757478a79ce96c5743d56c500b7a7b360fdcc05cc5735cac575c9b77cab35cd975615ae526d37def47ead72acf96c990cc674cd361d595b9a5a5769d3e866981b6471b05cd5e6cdb98f06e3 (by decide +kernel)) (s 120 (k 6 4 4 0x6533eaaad91bed71893 (by decide +kernel)) (s 110 (k 6 7 10 0x313c4eb7b374e474705b3991c265e132d235610d39ded42ebc8196a975727200b06eaa4879385015931da3b70bdf6dd4c495563b606e0d681cd4a6d309ce46acc16ae7000c69a90e7d7d596d422da84acccb61a85dc835c76e1e9ba149c0764d2b (by decide +kernel)) (k 6 8 14 0x76ae50b19b7c3ae817275d39eab0d41a72a9b163b4abdd2eadbfd60b6e92178eb55d0babb2c76a0506b14e4f099349b74c86c3559c73630de6e0d16d86d33562731da07c1bac9e72b462e1baa1f0cd5f6e7262d9d3365d4cd0c6c370b5674339aea34a1cacd04d363d775e3d9a114f18a67301d9302e36916123d61e0bd5f6d732714bdf83aad950e9dcbbf09c9b79c92ed290a33c1c170368f826b05a87ea81f64bcdc6e7229f15adaeb7b542f27649bd503c66fd76b65daa26fb714d19d2d8afc48c9ad56e1cb6997c20beacb6be579f12adceea97a714c46a77e084ab707d604a97abed926d537da2be0916bc5dadd3466cbc06681ccba14d60f5227ffbd08cb82fa6d04e1ae0eab5663378a685285d56205fe5effcbde63d9dd1d70b8a764d2b (by decide +kernel)))))) (k 6 8 14 0x4e7469e6b9c81f1fc4241504574a0785e83878c1f1b5c8ac31fa46680f39a0f19d66a6a05c339b19fee3b5c9bb341956aaab03060a0c57ebd4b115eaa82490159d566340bc5385acd4561366f7ae2d12b9018aab736675dd69584d402bc52956e136c9c5363c336028c5d0755fd729b791a963dd7011414f72add797364903e205070d1d5b8a4cfa355a34b27758a4d62f8a6c3579a055a15ee4728007831503d93b5ab5c0e8962c151ab3e1e1302d960e81a6cd0304e4fc64bc315d593c66c570006a9ba6b903faf8af17855d6336c834f09f2c955e0e0c73438c992e921cb98c668178ac29826de82e42f40635c8ed01c6d766348aceb219d3 (by decide +kernel))))))) (s 63 (s 97 (s 115 (k 6 7 13 0x1d2f93bee9f374fcb4da104647c17749ed82f1876bc6bcf949ba9286a6c30c99cc9e78c9822c066a2782f4ae5c0ba2a74db6911d963599007a5a2f7817ec9900b80d13252f88aeeb48809bd704cab3582e27abcd5ce273aed3d9b5b04f46278ca9e0b95602e8f5b0d01a644db61b05c9be23c23532d0b4f6b61a551901c6484136b32703 (by decide +kernel)) (k 6 8 14 0x72b2daafd2c5c29deafbae99e17ade9e3faf56aae86b55abd2bb4b1ce82aa70593e0256859ae9d3ba5056e4abaac32e5cc80200cd5393066803075e7354907c4be275b0fc643f1b15c4b9d711a15c6d62b232baf4c52fbaad96858d63b44b956225ca90b25a7411af51c42e29faa11eb9d046952176592d12ff5a5645c26011ca866897d2449b91e063348f8025c46991a9b110bce67344e37fe7ea09c6d43dcec415fada895bd346ab6a36af0e908aaa382734c36a5ea91583f0f571c7fc6218d7a7262931b5246ed64361833 (by decide +kernel))) (s 121 (k 6 7 11 0xa6e252b0e0df763c481b2ccb22c924799f43c5d386479e76c57b49cd9a765837dec98b22c46b2c31eb33aab8e29da820988c19a73757380d7bdc15e41b1daf78ed2185219832951f57b9006af79900273929180d06e0d967352b9daf4e251890e49937a0c4755ba749d24c9bc078ede14c06ca50fce61b4980c7a6fb54e8329b548534e9405a5c74b05ebb6f3507562588eeb (by decide +kernel)) (s 109 (k 6 8 12 0x765a8540e09d0932ddc6c1c4b47432da2903a93c1b57a907c6f5873b563dd70582ee6f156d51b1f6b74cde036485fc5a774a8c4775dcd400c29bf7af289d4d766324c2f805b78b0668fd28019d5a25c0daeac319a87a201c53452baaa2f4d07c583014481944e351d56637af05beeca8362f978f43a8d268700f3b57ba967b456abf0c3c428272a312331b35f8bfaed55214700db1eb8f31fded5dac379067f190cc68abde471196d12eaaf598c19a73 (by decide +kernel)) (s 107 (k 6 6 10 0x8d838a9576b2788e182f1c96b0aaec9e3a447f032d2f39a2731f7a805a5b62824cc6b70e9866725c3c4b953842e742321a73 (by decide +kernel)) (s 115 (k 6 8 14 0x8a07a04c99116070487682f5e4074dded4d879996fea43988a4bcf3383d4c0dc70d73afba3243278730188d000b436cd49e2bd570331b0771a8ce9d2ddee90be069c132f833a6a0cb44a846e920d920bd3377c0d93020988cab466b786f34eb9ad03f474b35d8884b38a74a6574aa1cc09a2179535f542a2779bb427c2eeb7182242aadac75a69739928208c1642d0440e2bfae9e04d56038d4743 (by decide +kernel)) (k 6 7 11 0xac9c4beab1cd42a4625c0b41b0c7398da19d0cdbae6b0771a2df3f5f20c9e3e139893219d74512f7419a17b8bad6b4504ee4821f44c53c10feae866348f2dcd6f317988d00d555d59d3f4fde39967d78e6cf61a17fd6bcccb650e1d213f7b8a3ad66b669798f565b4cb4ae122939a1cea92b3a10f068b4c9da57f1623447a8912b39a75e8b8886e3ba428853b54a022ae469cc8b (by decide +kernel))))))) (s 69 (s 72 (k 6 8 13 0x38d02e3ad129d0769d094e90362d56a7076d9754f13bc05653b9d389a2d1a4a8a68588d153ae68a956a6d31830181645ba42bcd691a58f05dd6234cbe64c3a8d3a416a34e863f19ac2a1862a8385abb1e00289dc6b58a930812d7017c05ad14eb917994ac498ed50046a0494f4dd511daa4e686b2620cabaac16ebed1815acea1e0988c9691f00499a8a91256046955a55cc217091105e19cd375a2d11bc989c0ced783c44d50d0655833053489760030e44d4d192e103f29138c7304e0b066f4da24e94db88c4680f064e07cb35a145d0d2088519b32ae3207f48166dfd2a3d2c4b (by decide +kernel)) (s 144 (k 6 8 12 0xc4ad38d23a1566b354ecb22e524de2bd95d7e935a45c25a9c73a36605d678f8800e6c01121510fc6eae70023486aa6ceaba8be1c6d5d15cfc5b0e368d3893c949bad10da716f950249ae6a39f4195623aac12398dd26183a465d2a8a3e9f4aa24faac466a030ed5c122cd4ab34e966cc4b05a3b70fdbd87a41b496bb0941324d37ac9135369e1e0bb4e2dc7a42319b3423c8eea47b5702c499260fd2457ae6a13552588d9ae474e68b35c48c6a0c4655833 (by decide +kernel)) (s 153 (k 6 8 13 0x46aa847e24deebb3dc69b0880b1c99e47821dc998ed21f8c46bab9c0229561cd54d9d64884755bed0236f4156ab2622247ee97916c34c5063dac1dc08ca84843551249eea74231ac19fa6130dd86b95a66ba7d1c19e659690c1baa6ebc401d305a05e2a3366534dbaad03e9755aaa3118965951be3f5260045ba7cae322c768d7a9166bc3f5366ab49988d9da80ab11b37a8d2e860cd86b8838526a55e89438426b2ad1449ca95e1dc06a356943d01519ce23d6aa02b2ccd0623aaeb6b1eeb8094b8eebf5367a5c907f480c876ddfe2139147ca65ca87201c99138ca6fd7048b119aa1e6df183eeb6189649b (by decide +kernel)) (k 6 7 12 0x4932f5b44f61fe48e15e083924b536198d568e587b59274f05b25e066a27c1324ad71da6361dd329a336d93b41bc0c86336d86356fe0d4d8624f72235aa0e4382037ccd566b87ad20feb0951c1312c46a3476bad1ac19a1cd247a242ab349a90c19cd37584a8c4b2ac9409aae95705568a4dfc74b46699d064755a0591669f1a951c3ec9931a35d3c0989603 (by decide +kernel))))) (s 57 (s 95 (k 6 7 11 0x124dbe9f0b7fbb0dd5c707925ef1a6ad3c96e9f35e25eb0bba75995a583e878986625e9f9926f3580cb2940ae152e0eb0a10ed48fc265bdaec863d6d5c593301b9c9ccd37a0d67364551968f038af89caf148045d674fc25e625b25413765a3990964901bc31ad0623 (by decide +kernel)) (s 91 (k 6 8 12 0x186ef723c33401991c46ad7a912e648394d2ac934b804b90dc99244690f10ae54391260b4a848ccc4b6bcdb9ca616ae9461e65170624c33c42324d65734cd0e432582710332ad0992d0d4ad64a14239d325a38964b6de944635a8f3340d572831bcab0cb568cae4a630ca1e8603502893e82ac4b019adf380ed93a0f12594063e3d29928efd29c72c973478f85b67a2b5857a382e1698a00c350614d6acab9498a383119055a0e4b650638d71b5e45933 (by decide +kernel)) (s 103 (k 6 8 15 0x9c8a7e8ec3586cd6e4f13ad14ee4cd72e34838c1b0d32da806c34284b74bc41824c948e9509e2cabc796e9830a6893d543fc03129b9329ae0eb29a4ced4cf24e0ed7c6d40345f388d066534eb35a0c266c348f5919a1cd38873a31603b4ded395317429ae0ebc4b9c3b94d7147ba73594d4ee4cf53c5a982f526cd397401e5325ae046b9ee8aad424066536f6f8ba6c35c093960b66625b459adc994dd4889da9cdc675ea40f6a55be34e564cb61a74c06e343ba70184cd79b0d1da3b66988e111744ee430439927ce35c5b9e19b305d2f5e685912c4624829a718ed49b87c13c4e963b66808498334263b48f6dd0b9326bd53b88f1b531884ee14f950a7284c4994d4a1d405232ceb74f4b25b2cb21295f1b52e40b5c99c3ba0d26bd7409cc0723 (by decide +kernel)) (k 6 7 12 0x156a1e27b51cdc3fd64b0e12dba69912f37e974761a658268ea746ecdc3255f6954c6437491d069cc199cd51a7837d499729a1cc99bcd84946c6bbcd7be440c1bfaaa586bdfa5a1302e7383367c361a2475eb2035b874aa0366e25c2dc3c8557ac668372a42edcf1321d643367e3 (by decide +kernel))))) (s 72 (k 6 8 13 0x69a08731bf0e47ea877266536544b25c047dd3a18add733e944f27933448f0582e86c374f69aa5c0f0470230c89c298d7758654e5de06977a1f2ee44f25e8f72a4ac80cb2a3c1d561933f725df05568a855945a41bca72405e345262549e05c325b27e95d7b943f8f09578f738322c1d3c9f07220ca9c052992d2f5c1301b400e05956695592fd304f4b12cd9fa46f5593c99a2b9439560ce72e110a7a4692ad540645a735cc1e06b53f0eb57c964425d46a5146f8c88c63342fbae636838fd2d4d8e39b5bfcca6934c66b99366e3127059d3 (by decide +kernel)) (s 144 (k 6 8 14 0x109bbf87a4e94a57c3321ead0d251a9ce1e3c938345f38a48f8386755b0e94d60bd0eef868fa2964baaf328dd427311a4d620edfca0c8b884649e29526e35e32489e688b7186500644b01873acdde74d50e51cd50f88577589665a4d011965ae36186d0074c8e39d2e51a7694211b8ddefe15493725ee7eb02e1a2f9d46a84a82f0495568824ceeb31a57d2a1696258a50f33daa730ced7a98fc6694a43e8a48d294f5f0d9689703d2b06459b355b5993eefaa31b95e4bc7a355ccbd360836f054213c969cc164f83ee8abb5a2b53489255f12011996eac38f49b4594d3cd61789b9b57cd65580d6bf4ba1833 (by decide +kernel)) (s 153 (k 6 8 14 0x4772ea49b0e6087726fe305aaa49b0ee4df868b1923a812eb3a1a81994dba68a0447e2419aa8961ce87aa5c26e897729a410b54b0f6f84906ae868a37e8eeb350c88cbbf026ed34c1291d4182e743dc95e240773b4c39e0d555419aa800e61911e8eab3526f0348b2da0cd399644b831c92e72480c399d3451abbeb28e9e37c24874306665fa91ccf29acddf9eba71a04dce643f1bed35cee43aad73eaa093e87e0c4b2da04a364f24df0fd40f0627011afe3249d322d86e9f092224bd09349623d5ca617759b3 (by decide +kernel)) (s 180 (s 54 (k 6 8 12 0x7a4dbd55a4d907b62ad83ca6ad3f9b0f6b053180d85abb97e52ce0ff9b0ee9d2d418048721b469b0e13808f6cc94e8d68f0932cd70625c1311a4dd3d46b1c49a9da4d8190670329a6c22c49a291e4c19b6c366935c82b6ca2c19a4d0ee47932d29c06683a5a380d36664259574b4db91f590c933bac1701b71155caaad33d49da6326cdcbc1331a6c92c4bc4f81536f8302f091c32ab70625b93323a603 (by decide +kernel)) (s 36 (k 6 7 10 0x1652c36b05bf9d3d69dd319b6df19b24d15cbc336024c156b85093820988cd6b97827a49b924d99d169b8dd49b33260345148b12266268e0ce730783259b32ac16babaad3ba7299561ed63343255b8630126eaa5c92b4c9264c078923f13a04fd2eb29c60ab4a309725e011a324a032d443ecd16891e4c0620c3334b96af409655ed3 (by decide +kernel)) (k 6 8 15 0x146b1cc86b42baad6a30cc7693618d3630f6b01a037809fa5bac2569c10c30ee9a8de1679888f590aeefa5a8ac3aca0c198ed43ee4860c8bccd560b09c292d177a8827a9f4d568eb6a8e062588f57025e5921a59118d4da6cc2bfc9654b99e0c9270ccce7712c3c470331a4497856ae95510dc9893cca299e9c75a2c19930768372620dd573c146259570905aa71e4bf029c1fa703063f5243f4a72a9064ccc68d6ab712f791f398ed41aad8c90f06458e60f87c6ab4ce45c3259d3c4f0d3c88d44f77870d925aadaac189603 (by decide +kernel)))) (s 36 (k 6 7 13 0x93a782a77362ad554e6b4f6bece65c60c848d74743fd26a4caafc17371a2465cd60b7cec344697a384d1d869d32628d4e6d5c278f4a0873465565374888294b89704ab3674b5792d6a0df75fa6944b606ceb2a5d0ec13988e4b9532e75ccf45dc9168a010a08c9fa80d2e7304559b35ca513128a3487f079935c95f35873d569b07a2a54124b22c4783 (by decide +kernel)) (k 6 8 14 0x5643377d51a9a88cb9c3267cb559933800ef0ce19d329ae953927e9ca46bbaccb75bbf0f51a874a0772aca68d722ca6cded5a5d0eb28c201dc8f4da979652f0e755e0d468d28d63c4e4584d12ef7e8920669ced20deaa132575fac9e4c1ae1da44aa9532575c25eff592c8e35c3f2663784278aebaa669aa0acb69370678c929569e390f06e943cb89dfc7a81fc3dce0c8b3666374e37866efa5aac99f2d51d3f4d51118d51ad79162311a37910334e7e9c4b1e45e244bc4a81a681a21ba5397401a2422e143da8abc4e960ce863b44f83acdde8b47066e351bac4b32d73e932c87f69aa615590cbf726775e305efa03b682165c22d1689eaa64abc866914b84ac13a645e0cd9e53 (by decide +kernel))))))))))) (s 95 (s 63 (s 121 (k 6 7 11 0x7c82489f5f8049104926e0f9413f5de7ef3ac0689665b8c936ddeb49738049dacd08d91e67ab226a5da5090f14b251be349ab992c4b51be7c5e7eb0a1af812cd9c4da2067797ee8229644b149da6b87aedf559685b2d823df6483c73b636bd3400cf53b946f6c727a644fac95cad335c2b21b6c52d409623 (by decide +kernel)) (s 97 (k 6 7 11 0xe35479dc6c170daa362c144ba6dc3b560348be0a561ed6934554f026f5fd64dcd6c1def500cc36a7763ed7eb062562b05e54560b8aa96236ad182e2a2722296f5dae30591f3b6062ae5b0dac4b (by decide +kernel)) (s 73 (k 6 7 14 0x691da8515d8f4bc52c710e35492302cd59344c911a56fcc498ed6489df9a9c99b244ba5e2a20896b71b2a5f8c77452b6b5add2a7266e59a66b992de15e245dc9480ac7ed614b7e27495e214c7e25cfd5933facd68882e141b4482369868a31ce4f7452d1442b728238e1438223bbd66d401c11b5a8c4b (by decide +kernel)) (k 6 8 12 0x590bd86e3097e0344e17a2a332c4b04fde9467a37b79999ebcfa995ab81e142729b200f0ac669cc8bd9abc15dbc3b96d25deb66983072f41b659b1623d1e27ab2563d964aab89c5225ca6bd72319fd69ced60876e334da9928dbd08d96bf7d3b96d6a3266298ee75b45902ef3b932e49a6d24e8d38391232dd22362c7275e94eb912950ba512c49a96998ee4dd2a73a75ae94e9c2c2cb701b2cfaf46bc12dc65b52f8dbf4058972c8573b6044d6daa588c4bdca97fbcef719274fb5b0e733911dbf77097ad624cc949ba53978d720f1902dc9d22312d4743 (by decide +kernel))))) (s 69 (s 76 (k 6 6 10 0xb23b58f218ed0ac95cf0a02c06bf72572c9bd2a1ec95ac18561cd1496eb2981586481d028059b351ab903f8e436c9b351ab415b0c9476b0c199ac1f449c06b8d851c4b (by decide +kernel)) (s 58 (k 6 7 13 0x216937227ee1b60e47e194d2cdb18f4702c5489f9da7ce431277963c8f796a0166cfd729721cca6d98ef20ef22dc66b572c7c0b59ad7c812f322e53aca6011b30ad2689761b04d685903dabb0fd40f503982723cc9dee312fb225f297912f2325cadcb (by decide +kernel)) (k 6 8 14 0xb99a2c92e5dd14688d02d944b2265963c0af261f2cd4cc14891cd32278289702c95865651b2491056574c89ebcc931dd689215c8c7395d06af30da17c8c4b81639ba49ceb25b224f12f74cad49d0dc6b8dcade8d44f51a51bc624f731dc8f6502c89de72f72f864a47cbc2846b94734da5973c4bc8d869663bb9795eb363c7395c5204ba17aadb480502549c8c4b8e64ecb1cdcb02d9595ca39d1c4bc1de75640308bbc91097a912223055a15941caf39024c0b4da3923c499254bb576191076ae44979b8ceb65625b181d3ddb7436e392610062ad12ca6896d35e6f5e33 (by decide +kernel)))) (s 57 (s 124 (k 6 7 12 0xbcf97f044db758058351b742c9041c3de6c368e4cc194d46e06aea37040e7244c11ccb69972312e4a67e90d6a35ab5c9110af2e2a37a4a3606a3629d65064b145232b88e6d44a35e0f2b (by decide +kernel)) (s 142 (k 6 7 11 0x76df045ca2368707f26248bca6caa5f811076e5372c5d79e33acee4efa188d73072211838e6b9220823de440d61b4d6062592706b9108b05927064599689119fe380a45488e9a300eba1c8d12e74a5f322239e0d6bbcde78b8215e1b0d92a1a4dbaef4752270445b0da3cd60f2b (by decide +kernel)) (s 82 (k 6 7 12 0x65a3aad6db83b3fa57a993daf0c0f22d951b8974bfebd55bc9986673a351b406fe194274ce0ae9ea2491967d639da91303b3e190d56995a6e36caa789789b20eba1e25b6d0cca43b312c0688dc191046cd37cbd3d4a1fe04ba0c486b (by decide +kernel)) (k 6 8 14 0xa356f328385332a37b9d66d606c3870982a381ec7b58189709367aa9c24829b35e6ab5eb24903a7291ad89e332daab4998ed22c6ce0431accb2b2c16f4d50312c89a658b924cf82649e3e0d2f972849d2c9265c0ed7ef1ae5e043caee9c2d24ce7eb79a59fca017a391b35965ab8d2672b917faff2a5cc94f12ff2b7817233503d96e56a499daf9451b2a496190c99745967e80f4c89747361ac9092a5b2d33d0635f8d46a907fba719b34e2f7bb111f33bcca2f3ebc668a67e82a69cd93e5fc1122a320e049c22de6ab52886e54bdc8d0926487a5924a6b17da6ecd6979a2b107691dd9ad213ccc77ccb1e4c5ae460ac42199acdb77765d32be1ce5884994480ba3d6473b275268de8bc1893 (by decide +kernel))))) (k 6 8 17 0xacb536487e35c3f9a8c51c73a6197acab5ddbcc7be39f2ed792d68c90aca267c30db009827924e844a242609caed68b99b566ceb307e3013cde38db64edcdb685633853526c833502f45b05a654c15b86a1b5c051d322301282f324972e0f8e7273485103af595025ad3e194dd523af3856c90db233b51c28516b92cf7822f7c6e231ad0ba1a28d1b7bc92498491af6b0e6f344f6da195ad9215933b9b1dddbe9050d6234551ac31ce942d5270412c92c7b6dca219d36da2742e87a349a47b901f8378eb942ce92b6c9337c830d50635dcd349b36565266c58569cc124972ee844251bc8394289743bc91c28d8240912220d7058e726e5087790c8970a72418d619420eff282588ccb (by decide +kernel))))) (s 89 (s 107 (k 6 8 14 0x9bc72a0972a504bf44cc12a0af11a1b5075b58997d176961bd63319ac7dac36d1eb941fe76f6a30cc643151224d03de99cd2611d07834a8d93191deb22eb28cbe7e46f419cd03cb692a17626e32b22e9992a9f333b4a9ae5b3b58842e8a8d0635ba6abe9c95850e125cad4bb652988d76fb4cca0caf8995321d9334d2d7bd46d164328c2354e843a1398239a4669718f0ed77ac8651b9a66a546c4487ea4cda9fa897450b90ed74f6b279d6d313b2706a178cc16d9c798c99fd69372ff59ae8b44bd168b5eb21c8d4201645c8d6da55bdaea364f6e6d72e64a54f325dc978655da95781beaf7cd351aa28b65e389107b4f1990d2afc914886bd7416cd324dd89aaa8dda674f598f576bfabd735de8735420c4635ab3 (by decide +kernel)) (k 6 8 13 0x5b614c75743e94889378f31fd6acc9b8148de3d56e37d9a63b1ac36b9191cebd2870444dcbe466b6420cd6b102bd306d46c3688b666ce47d6adc99928d7e3349aab72195764af03fb254744365b6e5781f4cce9d655bb1ec928f928d74192c4414743fab21933e1b254f5ae64add92ac1bc298e4c883812ee4df237850108db3c6f92e6587276850129046cb6df882421b842769913b78faad5e076c118ac9c56d865b2d30893411b8ceb2563d97ef9a4e597eb21a36cbeec5ab3b5b61d10597564cc8b (by decide +kernel))) (s 97 (s 115 (k 6 8 12 0x169239aa12cba33b4812176e1160b7048d32ca9bad02558ef6ba5b73f1e4d656e64c8cb2fd37334871d3c5fe84684e12674cc06c9c986913a13b26d5d2871c30200be4fce8d132d4acb01ac201d3849d018e3789b8d0e08e5061d236cb3e2704d098a81749a552cdaf13a4d52158262a05dcbf193319b6dc8e9354bc4832062aa4c36e6036dbe9427c925f2cb7b6fa4e5bcd7bf6846cb2adcc06e3332fb50351ab3 (by decide +kernel)) (k 6 8 14 0x1b7b3031a491d771ae374e9554e29ee6cfa74d8ba5a8851868db10b85099bce9bb1356434a9582b6c938adb2499d7fc9d76014db9829d2bfbb43ae2a44ee6b546649b0d59933f18a87756f790264df83ed2e351ed600b5cf680348b80d7ac06df761e6ed1ab326fe3faf72545b7c717427697e15e1de842c2f57592afc6dcc8b04f821b4aa4db9c312f0b524bad2c85790e3a8c0b85bbfde4c65e3f56db78e88d3f322b2759e393146fd6acdb39ddb2f4e1285e1cadab44cbe5eaf0691eb3b4f4cd40a69d9335a6b73991d29488f1d468a644072064cd59bd68aa7326ed45a346e654cb059835b66567319d0d73e3ab89ad5e069514f43b2745ba50bb71d36411e261c67537721f8dd2e96e647f3ab361833 (by decide +kernel))) (s 101 (k 6 8 12 0xeb6c3a23f9db2b5d9719e334ad7e1d33e9a14fc263832e50252c565b90d59a29a896add17ce51b5ca1357a91fc794f06a9116b91ae81eea45f0f76d172c8d7d9a45f0dab91964126a34f190c54692b5462599644cd34745714756769b21ae015c12375c3d083996acc4b6503c4946e37c69bab28723646f57b590fc6d935a66e93502d59f0cc9ee55bbaa856e3412d569bf71f8d9823d5b0c624735b335b8c8bd4adf8b752acc4b32c730937c0e35bf16d2c17b4a369b98d54cf4df064391a14a5248a34c4b6ad54b303d4a51168ac92be6b420171b60f6c03c4946137584dd8f02b266913dd4a34910d55c093a81f008783c44979a4da2f2795ee1460b016f01a258cd9a4210c69d33e1873 (by decide +kernel)) (s 85 (k 6 7 13 0x3cd427d1ad977e6591a68bd73566f2410831ade6b10c12b06208314cc87ab134c75e0cc8b350a0da07b0ca6db620f94d7aed5d8807b0cc64b6db1ad662adad0d2c36aec4c67d972ce6a4d3aeb2add462312d13223f548a9959b260cc06c9fce44d9538d366cbd330667b5680dc89584db41ba91f83ba62ae523d55b99673540df8c773ac4627913 (by decide +kernel)) (k 6 8 15 0xc9c486c9b264b59fbc97f7ce968843acb167b546acc8b8291f172a2e5c5acd5fb865cba2e6a545cd060a7b56b351a41d9324d17a9a47d1a2ed712a2f2dc92bcc5747b5c3b504e5a77ad26c0723daf5a8d5987335352182d73d6d326d40d6b79ae799741bb58d20c3bf0eb3c0f68de65eaea8d71037f8f4b05bb494db6cb8d64b6ba72e2b3b26cd438d7e30e60cf668de992cee7872339a37f9ecba2b88ef83119cd6db65d588b8ceb9a32c8984d7becbecd1ad5699641beb2f425e675e85933e1a2b5f8350f4ddaf1add51bbf7422578365712b7ef4add6c8359961cc8b (by decide +kernel))))))))))))

end OMA.MixedProgression2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R9.H2 :=
  OMA.MixedProgression2.closed_to_case OMA.MixedProgression2.closed_root
