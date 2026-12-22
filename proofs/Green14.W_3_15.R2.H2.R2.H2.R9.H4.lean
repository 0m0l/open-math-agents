import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
-- Two red cells in a triple force the third blue. Fourteen blue cells in a
-- progression of length fifteen force the last cell red. After propagation
-- the tree splits a remaining cell, trying central positions first. Each
-- packed block proves its contradiction by kernel reduction. The last term
-- combines the blocks by cases on the colors of the initial split cells.
-- A 120-bit gap suffices for the largest eight-step shift.
-- For a triple, the nearer red cell bounds the farther shift.
-- Check the two seven-step shifts of a 15-term progression separately.
namespace OMA.AP216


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

private lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; simp

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; simp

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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (338 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 338 * (2 ^ n * 2) = 338 * 2 ^ n + 338 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 338) (hj : j < 2 ^ n) (hx : x < 338) :
    Bit (tiles n m) (338 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 338 * j + x < 338 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 338 * 2 ^ n ≤ 338 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (338 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 338 * j + x - 338 * 2 ^ n = 338 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (338 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 338 → ¬ AtBit j m x

lemma low_lt_338 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 338 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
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

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : x + k < 338)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ x + 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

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
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (338 * j + x) at hh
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
  · have mid : AtBit j (Nat.shiftLeft r d) x := by
      obtain ⟨hle, hbit⟩ := bit_up.mp h
      have hb := bit_down.mp (bit_and.mp hbit).2
      apply bit_up.mpr
      exact ⟨by omega, by rwa [show 338 * j + x - d = 338 * j + x - 2 * d + d by omega]⟩
    have hdx := (rawL_at hN hj hx (by omega) hm mid).1
    obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha (by omega) hm2 b2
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
    Need N c j d 15 (shR1 (tiles g (low N)) (7 * d) (shR1 (tiles g (low N)) (7 * d) (tiles g (low N)))) := by
  intro a ha h
  obtain ⟨hmid, hb⟩ := shR1_at hN hj ha (by omega) (masked_shR1 hN) h
  have hbound : a + 14 * d < N := by
    have hv := (shR1_at hN hj hmid (by omega) (masked_M N g hN) hb).1
    omega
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
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha (by omega) hmr b2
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx (by omega) hmb br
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx (by omega) hmb br2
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
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) (by omega) hmb br2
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
  let d7 := Nat.mul 7 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d7 (shR1 M d7 M)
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
  let st15 := shR1 M (7 * d) (shR1 M (7 * d) M)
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

-- Unroll the two fixed lists of differences. The generic gatherAcc
-- soundness proof applies by definitional equality.
def step (M : Nat) (s : State) : State :=
  let b1 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (s.2) (force3Fast 108 s.1)) (force3Fast 107 s.1)) (force3Fast 106 s.1)) (force3Fast 105 s.1)) (force3Fast 104 s.1)) (force3Fast 103 s.1)) (force3Fast 102 s.1)) (force3Fast 101 s.1)) (force3Fast 100 s.1)) (force3Fast 99 s.1)) (force3Fast 98 s.1)) (force3Fast 97 s.1)) (force3Fast 96 s.1)) (force3Fast 95 s.1)) (force3Fast 94 s.1)) (force3Fast 93 s.1)) (force3Fast 92 s.1)) (force3Fast 91 s.1)) (force3Fast 90 s.1)) (force3Fast 89 s.1)) (force3Fast 88 s.1)) (force3Fast 87 s.1)) (force3Fast 86 s.1)) (force3Fast 85 s.1)) (force3Fast 84 s.1)) (force3Fast 83 s.1)) (force3Fast 82 s.1)) (force3Fast 81 s.1)) (force3Fast 80 s.1)) (force3Fast 79 s.1)) (force3Fast 78 s.1)) (force3Fast 77 s.1)) (force3Fast 76 s.1)) (force3Fast 75 s.1)) (force3Fast 74 s.1)) (force3Fast 73 s.1)) (force3Fast 72 s.1)) (force3Fast 71 s.1)) (force3Fast 70 s.1)) (force3Fast 69 s.1)) (force3Fast 68 s.1)) (force3Fast 67 s.1)) (force3Fast 66 s.1)) (force3Fast 65 s.1)) (force3Fast 64 s.1)) (force3Fast 63 s.1)) (force3Fast 62 s.1)) (force3Fast 61 s.1)) (force3Fast 60 s.1)) (force3Fast 59 s.1)) (force3Fast 58 s.1)) (force3Fast 57 s.1)) (force3Fast 56 s.1)) (force3Fast 55 s.1)) (force3Fast 54 s.1)) (force3Fast 53 s.1)) (force3Fast 52 s.1)) (force3Fast 51 s.1)) (force3Fast 50 s.1)) (force3Fast 49 s.1)) (force3Fast 48 s.1)) (force3Fast 47 s.1)) (force3Fast 46 s.1)) (force3Fast 45 s.1)) (force3Fast 44 s.1)) (force3Fast 43 s.1)) (force3Fast 42 s.1)) (force3Fast 41 s.1)) (force3Fast 40 s.1)) (force3Fast 39 s.1)) (force3Fast 38 s.1)) (force3Fast 37 s.1)) (force3Fast 36 s.1)) (force3Fast 35 s.1)) (force3Fast 34 s.1)) (force3Fast 33 s.1)) (force3Fast 32 s.1)) (force3Fast 31 s.1)) (force3Fast 30 s.1)) (force3Fast 29 s.1)) (force3Fast 28 s.1)) (force3Fast 27 s.1)) (force3Fast 26 s.1)) (force3Fast 25 s.1)) (force3Fast 24 s.1)) (force3Fast 23 s.1)) (force3Fast 22 s.1)) (force3Fast 21 s.1)) (force3Fast 20 s.1)) (force3Fast 19 s.1)) (force3Fast 18 s.1)) (force3Fast 17 s.1)) (force3Fast 16 s.1)) (force3Fast 15 s.1)) (force3Fast 14 s.1)) (force3Fast 13 s.1)) (force3Fast 12 s.1)) (force3Fast 11 s.1)) (force3Fast 10 s.1)) (force3Fast 9 s.1)) (force3Fast 8 s.1)) (force3Fast 7 s.1)) (force3Fast 6 s.1)) (force3Fast 5 s.1)) (force3Fast 4 s.1)) (force3Fast 3 s.1)) (force3Fast 2 s.1)) (force3Fast 1 s.1)
  let b := Nat.land b1 M
  let r1 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (s.1) (force15 M 15 b)) (force15 M 14 b)) (force15 M 13 b)) (force15 M 12 b)) (force15 M 11 b)) (force15 M 10 b)) (force15 M 9 b)) (force15 M 8 b)) (force15 M 7 b)) (force15 M 6 b)) (force15 M 5 b)) (force15 M 4 b)) (force15 M 3 b)) (force15 M 2 b)) (force15 M 1 b)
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


private def make15 (which u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u1 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u2 := Nat.lor (Nat.land u1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u1 d2))
  let u3 := Nat.lor (Nat.land u1 (Nat.shiftRight b d2)) (Nat.land b2 (Nat.shiftRight u d2))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u2 d4))
  let u7 := Nat.lor (Nat.land u2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight u3 d4))
  let t1 := Nat.land u (Nat.shiftRight u d)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t1 d2))) (Nat.land u1 (Nat.shiftRight u1 d2))
  let t3 := Nat.lor (Nat.land t1 (Nat.shiftRight b d2)) (Nat.land u1 (Nat.shiftRight u d2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t2 d4))) (Nat.land u2 (Nat.shiftRight u2 d4))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight t3 d4))) (Nat.land u2 (Nat.shiftRight u3 d4))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight t7 d8))) (Nat.land u4 (Nat.shiftRight u7 d8))
  let h3 := Nat.land t1 (Nat.shiftRight u d2)
  let h4 := Nat.lor (Nat.land u1 (Nat.shiftRight t1 d2)) (Nat.land t1 (Nat.shiftRight u1 d2))
  let h7 := Nat.lor (Nat.lor (Nat.land h4 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight h3 d4)))
    (Nat.lor (Nat.land t2 (Nat.shiftRight u3 d4)) (Nat.land u2 (Nat.shiftRight t3 d4)))
  let h8 := Nat.lor (Nat.lor (Nat.land h4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight h4 d4)))
    (Nat.lor (Nat.land t2 (Nat.shiftRight u2 d4)) (Nat.land u2 (Nat.shiftRight t2 d4)))
  let r3 := Nat.lor (Nat.lor (Nat.land h8 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight h7 d8)))
    (Nat.lor (Nat.land t4 (Nat.shiftRight u7 d8)) (Nat.land u4 (Nat.shiftRight t7 d8)))
  let st := if which = 2 then r2 else r3
  let m1 := Nat.lor st (Nat.shiftLeft st d)
  let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
  let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
  let m7 := Nat.lor (Nat.lor m2 (Nat.shiftLeft m1 d4)) (Nat.shiftLeft st d6)
  let m8 := Nat.lor m4 (Nat.shiftLeft m4 d4)
  Nat.land u (Nat.lor m8 (Nat.shiftLeft m7 d8))


private def narrow (g w p : Nat) : Nat :=
  let center := tiles g (Nat.shiftLeft (low (Nat.mul 2 w)) (Nat.sub 108 w))
  let inner := Nat.land p center
  let has := Nat.land (diffuse 8 inner) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft has 218) has
  Nat.lor inner (Nat.xor p (Nat.land p full))

private def pool23 (g M u b : Nat) : Nat :=
  let p2 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (make15 2 u b 15)) (make15 2 u b 14)) (make15 2 u b 13)) (make15 2 u b 12)) (make15 2 u b 11)) (make15 2 u b 10)) (make15 2 u b 9)) (make15 2 u b 8)) (make15 2 u b 7)) (make15 2 u b 6)) (make15 2 u b 5)) (make15 2 u b 4)) (make15 2 u b 3)) (make15 2 u b 2)) (make15 2 u b 1)
  let p3 := Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (0) (make15 3 u b 15)) (make15 3 u b 14)) (make15 3 u b 13)) (make15 3 u b 12)) (make15 3 u b 11)) (make15 3 u b 10)) (make15 3 u b 9)) (make15 3 u b 8)) (make15 3 u b 7)) (make15 3 u b 6)) (make15 3 u b 5)) (make15 3 u b 4)) (make15 3 u b 3)) (make15 3 u b 2)) (make15 3 u b 1)
  let has := Nat.land (diffuse 8 p2) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft has 218) has
  let p := Nat.lor p2 (Nat.land p3 (Nat.xor M full))
  let q := narrow g 80 (narrow g 96 p)
  let t := narrow g 48 (narrow g 64 q)
  let f := narrow g 32 t
  Nat.land u (narrow g 16 f)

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
    have h1 : tiles n 1 < 2 ^ (338 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (338 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (338 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (338 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (338 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (338 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (338 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (338 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (338 * 2 ^ n)) * 2 ^ (338 * 2 ^ n) := by
  set S := 338 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 338) (hx : x < 2 ^ (338 * 2 ^ g))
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
    set S := 338 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hle : S ≤ 338 * j + y := by omega
      have hle2 : S ≤ 338 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + y - S = 338 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + z - S = 338 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 338 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (338 * j + x) ↔ Bit h (338 * j))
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
    set S := 338 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (338 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (338 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 338 * 2 ^ n - 338 * 2 ^ n = i by omega] using hb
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
    · have hltS : 338 * j + x < S := by omega
      have h0ltS : 338 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (338 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (338 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (338 * j) ↔ Bit h1 (338 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hleS : S ≤ 338 * j + x := by omega
      have h0leS : S ≤ 338 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (338 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (338 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (338 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 338 * j + x - S = 338 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (338 * j) ↔ Bit h2 (338 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (338 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 338 * j - S = 338 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (bit_and.mp hk |>.1)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (338 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  have hu_lt : u < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => (bit_and.mp h).1)
  have hp_lt : pool2 < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (338 * j)
  · have hf_y : Bit full2 (338 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (338 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_338 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_338 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (338 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (338 * j + y) = true from hmy, show full2.testBit (338 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (338 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (338 * j + z) = true from hmz, show full2.testBit (338 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (338 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (338 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 338)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 338, AtBit j pm x ↔ x = p) ∨ (∀ x < 338, ¬ AtBit j pm x)) := by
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

private lemma one_lt_338 : (1 : Nat) < 2 ^ 338 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 338 n))) (338 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 338 * j < 338 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_338 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_338 hN) hj (show x < 338 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left338 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 338 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 338 * j + x < 338 * n; omega : 338 * j + x < Nat.mul 338 n)).mp hb)

lemma join_right338 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 338 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 338 * n ≤ 338 * (n + j) + x; omega : Nat.mul 338 n ≤ 338 * (n + j) + x)).mp hb
  change Bit d (338 * (n + j) + x - 338 * n) at he
  exact h x hx (by simpa [AtBit, show 338 * (n + j) + x - 338 * n = 338 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 338 sz) a (Nat.land b (low (Nat.mul 338 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 338 * j + x < 338 * sz; omega)).mp h)
  · have he := (join_hi (by change 338 * sz ≤ 338 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 338 sz))) (338 * j + x - 338 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 338 * j + x - 338 * sz < 338 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 338 * j + x - 338 * sz = 338 * (j - sz) + x by omega] at hb1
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

-- Prefix sums of vacancies supply a proposed destination for each live
-- lane. Routing by increasing binary weight preserves the order. The
-- proof only needs coverage, so even inaccurate proposals are safe:
-- blocked shifts stay put and a collision discards both lanes' facts.
private def scanGaps (lim : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let w := scanGaps lim k v
    Nat.land lim (Nat.add w (Nat.shiftLeft w (Nat.shiftLeft 338 k)))

private def eraseRows (g u : Nat) : Nat :=
  Nat.xor (tiles g (low 218)) (Nat.sub (Nat.shiftLeft u 218) u)

private lemma eraseRows_off {g u j x : Nat} (hu : ∀ i, Bit u i → Bit (tiles g 1) i)
    (hj : j < 2 ^ g) (hx : x < 216) (hb : Bit u (338 * j)) :
    ¬ AtBit j (eraseRows g u) x := by
  intro h
  have ht := (tile_bit g (low_lt_338 (by decide : 218 ≤ 218)) hj (by omega : x < 338)).mpr
    (bit_low.mpr (by omega))
  exact (bit_xor.mp h).mp ht ((bit_shl_sub_self g u j x hu hj (by omega)).mpr hb)

private def route (g k : Nat) (p : Block) : Block :=
  let d := Nat.shiftLeft 338 k
  let want := Nat.land p.size (Nat.shiftRight p.tailCode k)
  let move := Nat.xor want (Nat.land want (low d))
  let here := Nat.land (tiles g 1) (Nat.xor p.size move)
  let there := Nat.land (tiles g 1) (Nat.shiftRight move d)
  let keep := eraseRows g there
  let new := eraseRows g here
  let mix := fun a => Nat.lor (Nat.land a keep) (Nat.land (Nat.shiftRight a d) new)
  ⟨Nat.lor here there, mix p.red, mix p.blue, mix p.tailCode⟩

private def Occupied (g : Nat) (c : Nat → Bool) (p : Block) : Prop :=
  ∃ j < 2 ^ g, Bit p.size (338 * j) ∧ Valid 216 c j (p.red, p.blue)

private lemma route_occupied {g c k p} (h : Occupied g c p) : Occupied g c (route g k p) := by
  obtain ⟨j,hj,hb,hv⟩ := h
  let d := Nat.shiftLeft 338 k
  let want := Nat.land p.size (Nat.shiftRight p.tailCode k)
  let move := Nat.xor want (Nat.land want (low d))
  let here := Nat.land (tiles g 1) (Nat.xor p.size move)
  let there := Nat.land (tiles g 1) (Nat.shiftRight move d)
  have ht (i : Nat) (hi : i < 2 ^ g) : Bit (tiles g 1) (338 * i) :=
    (tile_bit g (m := 1) (x := 0) one_lt_338 hi (by decide)).mpr rfl
  by_cases hm : Bit move (338 * j)
  · have hd : d ≤ 338 * j := by
      by_contra! hlt
      have hw : Bit want (338 * j) := by
        by_contra hw
        exact hw ((bit_xor.mp hm).mpr fun h => hw (bit_and.mp h).1)
      exact (bit_xor.mp hm).mp hw (bit_and.mpr ⟨hw,bit_low.mpr hlt⟩)
    have deq : d = 338 * 2 ^ k := tiles_shift_eq k
    let i := j - 2 ^ k
    have hi : i < 2 ^ g := by omega
    have he : 338 * i + d = 338 * j := by omega
    have hb' : Bit there (338 * i) := bit_and.mpr ⟨ht i hi,bit_down.mpr (by rwa [he])⟩
    refine ⟨i,hi,bit_or.mpr (Or.inr hb'),?_⟩
    have go {b a} (ha : Fact 216 c b j a) :
        Fact 216 c b i (Nat.lor (Nat.land a (eraseRows g there))
          (Nat.land (Nat.shiftRight a d) (eraseRows g here))) := by
      intro x hx hh
      rcases bit_or.mp hh with hl|hr
      · exact False.elim (eraseRows_off (fun _ z => (bit_and.mp z).1) hi hx hb' (bit_and.mp hl).2)
      · have hb'' : Bit a (338 * i + x + d) := bit_down.mp (bit_and.mp hr).1
        rw [show 338 * i + x + d = 338 * j + x by omega] at hb''
        exact ha x hx hb''
    exact ⟨go hv.1,go hv.2⟩
  · have hb' : Bit here (338 * j) :=
      bit_and.mpr ⟨ht j hj,bit_xor.mpr ⟨fun _ => hm,fun _ => hb⟩⟩
    refine ⟨j,hj,bit_or.mpr (Or.inl hb'),?_⟩
    have go {b a} (ha : Fact 216 c b j a) :
        Fact 216 c b j (Nat.lor (Nat.land a (eraseRows g there))
          (Nat.land (Nat.shiftRight a d) (eraseRows g here))) := by
      intro x hx hh
      rcases bit_or.mp hh with hl|hr
      · exact ha x hx (bit_and.mp hl).1
      · exact False.elim (eraseRows_off (fun _ z => (bit_and.mp z).1) hj hx hb' (bit_and.mp hr).2)
    exact ⟨go hv.1,go hv.2⟩

private def transport (g : Nat) : Nat → Block → Block
  | 0, p => p
  | k+1, p => route g k (transport g k p)

private lemma transport_occupied {g c p} (h : Occupied g c p) (k : Nat) :
    Occupied g c (transport g k p) := by
  induction k with
  | zero => exact h
  | succ k ih => exact route_occupied ih

def compact (g sz : Nat) (s : State) : Block :=
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 sz))
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low 216))
  let live := Nat.xor roots (Nat.land (diffuse 8 clashes) roots)
  let top := Nat.shiftLeft 338 g
  let gaps := scanGaps (low top) g (Nat.xor live (tiles g 1))
  let p := transport g g ⟨live,s.1,s.2,gaps⟩
  let cnt := Nat.sub (Nat.shiftLeft 1 g) (Nat.shiftRight gaps (Nat.sub top 338))
  let n := match Nat.ble p.size (low (Nat.mul 338 cnt)) with
    | true => cnt
    | false => Nat.shiftLeft 1 g
  ⟨n,p.red,p.blue,0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  intro g sz j s hj hsz hs
  have hjg := lt_of_lt_of_le hj hsz
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 sz))
  let clashes := Nat.land (Nat.land s.1 s.2) (tiles g (low 216))
  let live := Nat.xor roots (Nat.land (diffuse 8 clashes) roots)
  let top := Nat.shiftLeft 338 g
  let gaps := scanGaps (low top) g (Nat.xor live (tiles g 1))
  let p := transport g g ⟨live,s.1,s.2,gaps⟩
  let cnt := Nat.sub (Nat.shiftLeft 1 g) (Nat.shiftRight gaps (Nat.sub top 338))
  have hl : Bit live (338 * j) := by
    apply bit_xor.mpr
    constructor
    · intro _ h
      obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp h).1
      obtain ⟨colors, mask⟩ := bit_and.mp hc
      have hx' := bit_low.mp ((tile_bit g (low_lt_338 (by decide : 216 ≤ 218)) hjg (show x < 338 by omega)).mp mask)
      obtain ⟨hr, hb⟩ := bit_and.mp colors
      exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))
    · intro _
      exact bit_and.mpr ⟨(tile_bit g (m := 1) (x := 0) one_lt_338 hjg (by decide)).mpr rfl,
        bit_low.mpr (by change 338 * j < 338 * sz;omega)⟩
  have hp : Occupied g c p := transport_occupied ⟨j,hjg,hl,hs⟩ g
  obtain ⟨i,hi,hb,hv⟩ := hp
  refine ⟨i,?_,hv⟩
  unfold compact
  dsimp only
  cases h : Nat.ble p.size (low (Nat.mul 338 cnt))
  · simpa only [diffuse_shift_eq] using hi
  · have hlt : p.size < 2 ^ (338 * cnt) := by
      have hle := Nat.le_of_ble_eq_true h
      unfold low at hle
      rw [diffuse_shift_eq] at hle
      change p.size ≤ 2 ^ (338 * cnt) - 1 at hle
      have := Nat.two_pow_pos (338 * cnt)
      omega
    have := bit_lt_bound hlt hb
    change i < cnt
    omega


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
        let cut := Nat.mul 338 f.size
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
        let cut := Nat.mul 338 f.size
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
              ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right338 (fact_and_left hsf.1.1), join_right338 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 338 (Nat.lor s.1 bit) r.red, joinBits 338 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 338 (Nat.lor s.1 bit) s.1, joinBits 338 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (338 * 0 + x) = true at h2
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right338 hs.1, join_right338 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right338 hv.1, join_right338 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left338 (n := 1) hN h0 (set_color hs.1 hp),
            join_left338 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right338 (n := 1) hs.1,
            join_right338 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left338 (n := 1) hN h0 (set_color hs.1 hp),
          join_left338 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right338 (n := 1) hv.1,
          join_right338 (n := 1) hv.2⟩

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




-- The split order balances the progress made by the two color choices.
def initR : Nat := 0x200100000000000000000000000000
def initB : Nat := 0x20040000000000000000000000000
def palCh0 : Nat := 0xae35b22e30326e2aa9aaa5a3ac7e5e39a6a83f729f3b343da4457a38a09e3e99406a7c9da13a70a2866f988a606c6b78745a3c95448e6243485292909a6d80587d567793414d844a966961469c9b81654c42635c884b7b6450979447878d7383798b8c54535f7f4f89494e59915d67575185558f
def palNc0 : Nat := 0x362e32392a303ba5a3ac6e7e3d5eaaa8453f34a4a672389da13e7a99403aa09e41866a6ba26f9543988e937c44623c70776c486d8a4774789b4d6063905a4a804b979a58927d8156699c52429665467b61874c7383848b5f88548d49797f50534f945c6759918c6489574e5d8f518555
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k (g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 9 g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H4 := by
  intro c h102 h113 h104 h117 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 117 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h104
    · exact h117
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h102
    · exact h113
private abbrev Cert (s : State) := PLift (Impossible s)
def b0:Cert (0x600101800400000000000000000000,0x20040000000000000000000000000):=⟨k 8 18 0x85a47e6012652bdd087a112a690cc9f9d4d8a3f26974f0681f0b55b995d0875af4df9e2dd351825ca5772f4e0b15ae55cb4a70920639f8015982dc5cb0cc13f332f1f23f2e9cadd62b6288366969a0d9a026e4232a6398211e4ce147488a49a7eb548e667daa0d5d32bedd30012b209f98d3bc99f409147e293b4ba9d3d1498824df6df2166c1799fcba357db699f3629cd17691332d89aed3a725a111404f0223d1f9b4d1a530c98982444dfec85e844e39f8d732a1cefb6d3d2178659db67086659b26adbde844e6a8b7dbe421ec51fcba752a69ae7e4d0cbd4bf3c1d08d021d0d622d982d9a3a91aa31174d1e234ba3f3c081c88ba3f006c452715c2d43469ac4f06cd3ba42a978ae882b⟩
def b1:Cert (0x600101800080000000000000000000,0x20040000400000000000000000000):=⟨k 8 17 0x1f28dca8fc64df38e312c20ea793f3cc04b1733589e431be47b4b332c86953c815c571cb849a6445bc1a8229ecc1a15873f5ba31c8def9535f8740af26c4e96a93cbd8f06db0e94cd26f9722fd33477930c5143a34d0ac47159bf4a914c4be3f3b6ed7db488fdef8c4f67d37c9d3097a8c9227e4a499714f86c5239f6d2a5f188d4651c966a3755618fd76894abd3839775aed0239090e4898d3f57e39e6b5c6b54cd26c572af42208e5782acb16b4b20ef0b64b1e9aed22749b615332c868244bf6110a9e40ae8b⟩
def b2:Cert (0x600101800000400000000000000000,0x20040000480000000000000000000):=⟨k 8 15 0x99a3475ae962ed7a0d460b7490587ce0d082cadf940410c590c33cc26d09dec5dcc7bb34e289dda68d26819ee6d5d4da66a6384db9a12f738a2330c9d70d9a18d49ee5eb9d39388cb918f4841d301e0d4afecc1ac49a5b229a4db65537c8d7441590daae7926d14e8815da040e657b9a2d889ba20ebee6d92a5b3b1bc70e690ea699971973d68e840d2e588cbf9af45c810439153ba5f147b91a1a7a3⟩
def b3:Cert (0x600101802000000000000000000000,0x20040000480400000000000000000):=⟨k 7 14 0x862bb4d9a655c69936ab92529cd246d4db0638a9c534e76b66b8255823b90b749a0dba714f729c217cba6707334e66eab5dc9a3173494dab35a55d38757c6ae1a75f4ea8f99a70d4dce6d514ccb24a718954c1a64c5f068d60dce69cca914e56a92698570b4469d293b9864429009eccb6d4dba356ab639ed719102b58b0a521d229c275ca6ed4d2936a32966a3⟩
def b4:Cert (0x600101800000000000000000000000,0x20040002480400000000000000000):=⟨k 8 14 0x16ba99a05745835f89de880fc5519502a29c2da2be3a469ba40bc1b15e8a6815b4d0269afc96196695a701083b59a0529351b13753a1ae079074cb1471ce1f6e837ab26dd7b33c994b39a7c3616cb30cbf79a730a8c4be432dd89349241fb35192dad02dd74822e8c3b4f72c66b4cbb5a15c53a1ac4ba52d2afddfe9149a19643798657cb1829ce67021da909af537cba310a815a5321b74e6452f9535f990d127e67286bf046c405ea5f974ce20d0699f741a0931086190de658d769102ba2dab⟩
def b5:Cert (0x40600100900000000000000000000000,0x20041000000000000000000000000):=⟨k 7 16 0x6a97041d208738359443b1a65b07531192e720e807c535e3274b941b003de7ab9108ff48cf1c6668ea40d7160cd73d40a5cf13af660a42f80cdab51b204a4fd5e678068ebcfaa7435c582f332a41d2e4b9b56a335bd79addace8d697353f4d55eaf68b8d5e0d61f4358e8b845939e3cddf9e4ba67215f8e44660cf29bac81074eb641d28cca2b⟩
def b6:Cert (0x40600100802000000000000000000000,0x20041100000000000000000000000):=⟨k 7 14 0x56d73ab078352911896a825e8b7735e0db00b687898a2a42d2a5f332eb3e4e662c81ad470b5579990cc6eb69ba9ef880c815080caf8b4d5952130add688795baef77202d90acda699ea3546633acb69ad4e033500b68ee34b2a32b5893565b56f21b0e324463dad6be429107295acef492a665c2d8a2301915f451c2add126355b20c2d6430aed6c1d489c607921e53⟩
def b7:Cert (0x40600100800040000000000000000000,0x20041102000000000000000000000):=⟨k 8 17 0x56cd180e1d01268ea7404318b76bda6d35898329e2c9824c107a1115c37c7c41403693b415ad3850a8a4d381c2ba57bb73299e62b4e6234a8234c7cc610b68b0a8a31a5182a28eb32ca6f52e599af2f6f54d2f0c68a3ccbcc4d300aca6d6a4d32e93114c086989c3668b481e38351b54da064d216d17e374c57eb445ce2e46835b8bdc3997e50ea68a9222075abc0e4d32b54b0c16b773afd9eae37da9a2adcbce987b32e71909ac38a74920ff70a3270b310dbe107fd9eacd3a2dab⟩
def b8:Cert (0x40600100c00000000000000000000000,0x20041102040000000000000000000):=⟨k 5 9 0x41b6389f22405c28d40f2e24a348985789c4913dc896c351b478302bc843⟩
def b9:Cert (0x40600100810000000000000000000000,0x20041502040000000000000000000):=⟨k 6 12 0x1b9250666405f547c488f73b99a60cf1ea8d6434f344f59e4c9ea981afc7933ccd354c819c542745c85be6154595329a35e02a0293156bb33056b7499c2a49848c4b⟩
def b10:Cert (0x40600100800000000000000000000000,0x20041512040000000000000000000):=⟨k 8 16 0x85b5461049c7aa1b59ce11321a04b59c12ef9a66a6b03a9a673fad06f30ea69b912e250b489d17e38522e4385b45e0a999e49ca54b1333d8100513deb41aa443a0d21f8c19fa897220901f537efbe5158c19a250188368b99b95996eb9dd16f994a372849e24a982e08988e66a005ba424ca943359054326e9b16b34a20618d681a12312d868b47820cca875c65803785114590dab24d13559c8364480b24d11272b3a32e2b74f9e2a07aa06be2a004df263cda6d14549566c303321a64103cca994d83e2c57065178e66a268b7af162ba4d13573360ec474f8dd2d5c548c4bf55a3df8b15c1945e3c4d135644c2b⟩
def b11:Cert (0x2600100801100000000000000000000,0x40020041000000000000000000000000):=⟨k 5 8 0x3c6c575c910380cc86a716894e5989511534aa683576a139a4b28b⟩
def b12:Cert (0x10002600100801000000000000000000000,0x40020041000100000000000000000000):=⟨k 6 11 0x1262abc9731b89aa2d3dae13fbca2cb96d9e0335e9ad0b32cecb1caad179218f868d123927f50dc37315b07ced86e6315ae5873⟩
def b13:Cert (0x202600100801000000000000000000000,0x10040020041000100000000000000000000):=⟨k 7 14 0xcd00db5898f3e80a36ad660446d106280131586f1b4c71b599d07a72a04b585db9b415b0cec82b61bd5315b0dc48084965ad395a0913356e6a7accfeed47954f86db7cf6dae598d86010f38db5c31873⟩
def b14:Cert (0x2600100801000000000000000000000,0x10240020041000100000000000000000000):=⟨k 8 14 0x129027afaa25ad0ad11eab9704bb6a992db155b7b9e3991c0d9387009e357bd265ab7a62376a52f4c470b5c7ccca6ced22fb594de1a35e8b445dc6d73fbd525a44e1d50a6917dadcb45f163f5da216908f39fdd26eb15b05aedaa7658ad69b5514a0098adaa285ae16c51508353d39cb6ddad5786e5b86e75b545721965f95daf5c866d70b50825d5d7f6bfb0c7a6e1b6b96dcc3998c7221c110c6b8da15bb4c882b6cb7a769d7af42c866d9fb58130736d936b73de8e386bb689b525c8869aefb970b44f1e3d04965c8e19ff8e519c261473b4c4161ce8b9cad7a08a85a396e1e8bb5c70d173de8e039cb3⟩
def b15:Cert (0x2600100800040000000000000000000,0x40020041001000000000000000000000):=⟨k 8 16 0x18a73862d5c0d0597aeb459718ad5a4d3968bd5571e04278b28d5e1335ad503abba6035381b5ab75c242d9679debabe1e8a67237e9b415449c05bc32f11a04a2dab74a333cc0e332c5a70e4634715a65ce597a6599a54b10801073cac46cd7072cd6ad31a60356805cb6f07a6e575da466c5e39bad39d26e9abbc8e6ebe18e519c069e83aca6e1729a1cc897343979226d5ba728889cc56c0f408c56c970688e59e65689ba42b6a49b8d72c89e10722b42b4c8adaae4bbda630e6b9a6752ad9a516e96a24c74e555ed4d723⟩
def b16:Cert (0x2640100800000000000000000000000,0x40020041001040000000000000000000):=⟨k 6 13 0x176c5f1c238100f009129572ca02e16b9e7595c72a10c00338cbd31275d17170b14020024a83c7a0091856b954900a7a7795adc2e44baedfac848eabd570e595a3⟩
def b17:Cert (0x2600100800000000000000000000000,0x40060041001040000000000000000000):=⟨k 8 15 0x1a0ca4d5614bb647aad575a2e70265087a4821cad6bc2b8b544a0819a0e16c51afe2ca220cda6cb26888330af12151903e2d6e6433cfd64b41824e6b467796bc968d02b5da22aff024f168302819be4e34aafeb5da334477592d755a085aca72067aa22eaab2191304ca4c08e5377b970b14e359860435755c4f4f19ffc15d0e6abe1c6da0ddde824e075aed6bc0f7cbd38bb0409344daf210123d2ab91aa5cff2822a02d3a6e61b6ead5063cdd408744b56bcae1a2d240bf1aa042dbb5d5624e6b450a13e9215eccf254f12d434124c8302bc805a0cf255cf321e9f021d25afb0052be3bcc8aac498734585e977d56a90ae1d5108cee88644e8b⟩
def b18:Cert (0x80600120800000000000000000000000,0x42020041000000000000000000000000):=⟨k 7 17 0x6897850241c66090e1588d850651716237ceb40aeebd55ae80081ca2060568e2d51a40df994f4c3d5bbe8fd50251e1c61d56597ae0419b2361be440b4ed3aaadf09ed653489b25a9f9bb46bc0d036d914cba300ed50fc6b42e7697a7cd5573d5dac39a0ddbc568732e656a3⟩
def b19:Cert (0x200600120800000000000000000000000,0xc2020041000000000000000000000000):=⟨k 6 11 0xab457ce3d8055555f7e8c124814d0af4552b329aadc0bc194d0e011d45e0342aa9d24329a05ab37adb23c94890c6792004ace860d1d8b8d3⟩
def b20:Cert (0x600120800000000000000000000000,0x2c2020041000000000000000000000000):=⟨k 8 16 0xc956f692063c6e0f2f5ae6cb792463e7f62c7b8d06d5e357aa25d1733aabec28939198d52c4835c64a75f961920eb24f2f9b43f1c29777a3d6acf4b5db234b54bb98c150110e8e35266a9378eb40e592b37af0a80b3a0b98716964adceb2551a83e94e2368bf1c071cb3c5b541ddd5f9f7b02da43d154f1a121c4e5e9d16f9d4f17a9aac0b536a53b7063b55f9f92e989ee6494198e35598e3cb35ba31f8d76c8dbd5bbd6a3c5ba056a8de889813550aaa0251b547390c36e9491598c8f925ccc691dc7034ebc180d50152056ab72e674f5c16335d5899e40aa9572bb53e62baa21b16aae77531daede114ac74d548d08437e78e16a880148d53d17560342a15f80ce8aaa4643486f93ea7d29ef345c56847ad6b⟩
def b21:Cert (0x10000640100800000000000000000000000,0x42020061000000000000000000000000):=⟨k 7 14 0x524071f8a42abc52ae0cd52f455c828d15f9e77201b435daf5d1302ed71a631571e7319a64e771a6321eaed51f015382e869e50366e3714ae78f17c909a2b13a262950800d6b3c81715550a212589e07aa48d0800f2b⟩
def b22:Cert (0x10000600100800040000000000000000000,0x42060061000000000000000000000000):=⟨k 8 16 0x32781770ca08a6e62b74fc26b910bb7b70e980dca60158a60911b932ee378ff2b58a74dac56f0e69cb15a75c385c9a66603717c78b8341c89dbc138dde6809d164ac49a68aad9a2b40935f7349a1c4653346e994d19b3594d0e62b56993e4bccb988e320741622b35b3432dd598e460111e941012eb90d5a67028dcad3260479692d78c13229beaa8d9a5adf9ed628335a70b69902068c4dcb21a8be3dce560d062b4ebe2a3178145cc386a81af62609ad99c2bd5d3778dadcba9ac099531501c91a5d3770e3e4b9ad386445356a80f5706e5b3146d102783d159d4d7e17ebad26d1456e929a5cc4723c63375374dcc09a2e96ae290643⟩
def b23:Cert (0x10000600100801000000000000000000000,0x42060061000040000000000000000000):=⟨k 8 21 0x192c946eb59866051775da8ddc054b34cf9debc2fd093d18352fcbe00e668d00f4ce46e37d9a24008ce435714e12c80967042b780012356890e569538ac53a3da44167705b4cb64d0a996d9a10ed304d5a247ce45755e0dd00329e883f1c9343a367b9a4d2a78374152f9c130a4873248a62e743449a0a9434a9a0b9a330a066395a2572d2f2a9204eea93ab342bdf0f92fdc5506eae4f7365b336b9204de9d26d2c4e66c13f3c780a992739491182dbbd18c189ee58ba1be42a3f3c624e8b⟩
def b24:Cert (0x10000600100800000000000000000000000,0x42060061001040000000000000000000):=⟨k 8 14 0x31613557e37c00c0480cf882a9334e285a15e50188e8c48936e4d6499a35fc5942501e2d6e78b41914d1973466634abbd049f912ed598de1cade08a24f9221e9c6dd63d22aabca2a40aa9aa2b8b6cf00676580d46e5993969d6356f9126cb55975c32e6496e526a90824d96897b2c16f0e6b8556b5669a233049f019a25de965c8e8b69b94e2e9a8ac107d4536ae28b3a1328ca668e88ac689956609570407a0468c8c19dada444535649e2c19459d3⟩
def b25:Cert (0x40000800600100800000040000000000000000,0x10042020061000000000000000000000000):=⟨k 6 9 0x15956ed911ca489d59e482530dba50aacd28d5be62b34d67c351131248eb2adeb3d58cd91e294ed7c0555457c3⟩
def b26:Cert (0x800600100800000040000000000000000,0x40010042020061000000000000000000000000):=⟨k 8 17 0x2adb21244090487965e2d53511384e9ede4b7a908334cacf221d109b5f2d876b4218e1b3d59bd306aa92396065b734c99f14e4ac3a641d9662b739a21056bdf05be508c333eb0aaecbc56aea565578227c3c5e1b41b5582089d24819f17c6d62159658132cdb6b2552ade1b474c66bd06d9278c89a290c0d8a137ccd325abcf17e31e0933b5d5765c8d12a706786a856a2184dba7d784d7a5670a1443a9ab1f01503c6cb11a241be27c01716141b76abb593bb864c974dab91eaf1f0299ee5890113c5a2df083f209ab95b5cf28a357024a0d8815e332f92695dae4ecbc48c2aab01af7bf1c090f260cb610a434265ce768543268bc425506596f8f6b020cd4278563d36cf9f4491d53⟩
def b27:Cert (0x800600100800010000000000000000000,0x10042020061000000040000000000000000):=⟨k 8 14 0x8a274542719127f5c941864871903c64499e503ae530c81734661b588240a036219a4711e3e3226136ebe2acdd58f60808d768942f0e2b3a62b4b82b4c3d32248eaeee8344854f0027f619964ad7a7231244da6973466d362af9bacd7f9b55831870465cad22632b4c77e7e249ab4d5994d62a66190201ee992926c22b1f28bccb9a8daa2262321a8cfae6b669e38232e569d22b859bd161a8d62e46a3⟩
def b28:Cert (0x800600100800200000000000000000000,0x10042020061000010040000000000000000):=⟨k 7 12 0x25a146479327ac16c051aaf08acb69774c99754d551aaf0eab421ad3a080a5194c924406f1554a066c51970d0933519b951e53f1e2d35a4406694aa19a9cc2a291204baf4c44a70471521470ac7e54cd9665b6691415997aa64c32af3202baa603⟩
def b29:Cert (0x800600100800000002000000000000000,0x10042020061000210040000000000000000):=⟨k 7 14 0x1a9c41a0ccb691763d566b48815c506466b0d76ed45480aea9c2e278b0aca451d347c72d02d154537803395b15cf3a4831404f56a98ad2e40d0330f32cfa9af55e39267913fc56df17c62cc9e4cb6d52225a348198ad8adeb85b555406453f395a74da4a0538ccb⟩
def b30:Cert (0x800600100800000000000000000000000,0x10042020061000210042000000000000000):=⟨k 8 15 0x12bc7e8020cf14d78a4578eb3c5e019e52928007636ab2dafc063df035772258938b21b559bf6e915efb830072b6a9b98a755e332da6dad7e2313803b5a9caacb261926514e0c596659f8cb6c73e235b548aec6cd4297762e4789e3f9f8a28e9a8d221d11994d470c5400c9d24716c453e26b2a3e28418c4d870b75419c0c1a25c7a1188419189cad628accba48890a7056232e56a9d57b9b1237c989006df3c1afc32d078c94c954e95446110c900330acf2036e89c465521226c395b9414c1f97432e328301953⟩
def b31:Cert (0x80000000600100800200000000000000000000,0x10842020061000000000000000000000000):=⟨k 7 11 0x15488c3489d7b24cb31b2540cdd39134b5248dd283e816cd1d15999727ce44dc6c9aa1962d226e922ea25983dca9f2bcb3c6f4e5c2c2836594e16ab5271b5cf2ccb9d24cbef5654d30f59be6dab5cb949ba6071b1795a4d3231a7223d28db23231a775227bcd924456623⟩
def b32:Cert (0x600100800200000000000000000000,0x80010842020061000000000000000000000000):=⟨k 8 15 0xe49d0883355b982e60cfe5639e59d9f4c2b1984b68f8189c7220b857a66f40c20d5a51038acde988d11af4c46b0d2273463a004f16f9cb2f5de5460c5659e2d9600c66a87a3c80fc11372c726117a5a51159d6dadead7566c5e5779b9a740e5126a0b8dbbca212d022075f1ad2a76f45676bbcd1b35ab1cb5da1de68c62319ba7223e5bb80226864c8c09da40b814add18cdca077ae5acb3566cc7a6db60f8db74643462967221778c5a5b260948f431c2e9291e99997364cad74e537ad76913072b4b2d545e5089e311a5cc5a44cc806e5aa40866e1e808d80f5d12b3adb4158c5e56a3686d0ad902b747aaf4e0bd1a04e5a3a088f4566835e9a056e862c669177a56dd1ab3023188ecb⟩
def b33:Cert (0x80000000600100800010000000000000000000,0x10842020061000200000000000000000000):=⟨k 8 14 0x139b06749a79905cc1469e1018226e331b3df5769c645dcb11b643cd0e7b8966837422b964a74322220d9adc7a594d564977e2acd50d9340c78ae355b181331b3c11a44dac321df66f55972311ac74562c29698643bede1991da57997331a74d46c927974a36c66312c9754b995126cb0bb92cd7643cd26972c84b51a1c02092b305b47a056591917049ca578ac30047044d46d93a913d188c94484b3cd5687258a746511d22b2562090698adabf86449f4ccc56896592e665e2a5315abc55ae35669376f0e4e579b64b988f2b⟩
def b34:Cert (0x600100800010000000000000000000,0x80010842020061000200000000000000000000):=⟨k 8 14 0x3644ee521c366e84e0a804bca844aebf9873d50a8aecc2ca2dd08dcbd55620c32a44cab18883faba4665ce33f51941cae5386194df027dd644c36ab258e77282e4e51e9e54e4b994ace4a0c4674e55cfcae4f5787a60b5562e8472b23b48871abcec9c0f363848cb9c644bcd7b9cab02787384e986d9175e089d172be719bdc5273b56988deac948853559f55330c80ba619c2e1ca28af736252e595fcd5674443506999e2f72e6392ee0a832a6230cb0a291c25344bf175a8c1a180c9336e8fc8a01c14adf1a8d7ae24002399bf5898adf9e04b95053a4b16982cb0e823c4db3f12b62b2a60a604f04e8232ccb3a49574a3d0c416835c79cccb⟩
def b35:Cert (0x600100800000000000000000000000,0x10842020061000210000000000000000000):=⟨k 8 16 0x9466ab3306be782c66e88532d04a4bb912884aacd995966e1cc32c2cb91e2912c969896e359827a4d629cd13566837cf8ab4d9354cc741e9b8d85925d3d00567411b1d8aa2c6aaf5dd503181329b9ce157aad0fcac1d0b30543c60c722bc19394fd2b1eb056658402799283d31395a00372e54c8c5579e55bbd6336c2060c4c66e0c14f283018a94d8a0199795e26282aa8f34b6aba2ed305448f806613418f5e34674dd6d5e4be33a4051ba58ba12af8a07c70086b9158033a19623⟩
def b36:Cert (0x20800600100002000000000000000000000,0x20040800000000000000000000000):=⟨k 7 14 0x1cd9d4e6c161e6ebb920e9fb61cbeb2ccd39e59dad194e29ad5b7fbd5a0494cb2e5dd362ef27594d1a87ca4fedc9c9a6d8194c5a0c8a32c5b35d785fb41aad438178a3b628c90615aa728e4f73348aba270b3e5c59e2d961b3fab1f8d3692f5e9574d36f1d296875b465928f0893495a4e45e748c920d45cc582b4cb2208f129c4a6c3⟩
def b37:Cert (0x800602100002000000000000000000000,0x20000020040800000000000000000000000):=⟨k 7 13 0x16b7c0121f1d1e531394faf16fd58405cfd6cb019899ae14b99e50794c5b2c2e5266bb19b325f1a4c7374c9b94d028c524455ee849f1c2a0cf2798672129926c6658e6e80dd08b4995b932e333c41953e4e9268aa781454c9b633cbf3f18b3⟩
def b38:Cert (0x800600100002200000000000000000000,0x20000022040800000000000000000000000):=⟨k 7 12 0x23267e60e507535f8e7d4d7e5d362d94e9012b9663dbe2518dc9e28318f9640166525696de66f5bed32e6e83f1d24cbd4afe22e8e34a720f99a6d1114649cc52e5d3e262e92fcd60302be531d53b29888b2a6ca5455aa555d3c4d555109a8dda3095a4e416d06253d5a442ffa0d2a6a3488fcc46c3⟩
def b39:Cert (0x800600100002000000000000000000000,0x20000022040800200000000000000000000):=⟨k 9 16 0x1b2c2e80a0bccdc853a49d24d9e3e9c83594f4dfbe1c9cf3a9b3ccac148b25a1437e2d629e7944405a2d3cbb71630fc3f3e523c92244bf4c33124f150e35d2501b1802f851df3eaa6d31f865bd78a59166837267e92c88881873cf725402cad368cd8a550d9fa7eb91a5432ec64b4590a83fadc9130f2a16e86dccac6fd763e26c4fd7ef072849b08543b28936154c15002c8f49e2d6224e56146ceb6cf24ee4878ccd1b049be58644d129c46531c814a354b1390644b7cb0c94a999719727a2aec44a55dc9c9925cbebafec6488c62424c92f78d3f3c75933d8aecda98767b65727d1bfcc09392e4c65029f9e362d55e3530f8983305125f329151912ec12992d7678912127c20c92149c063530cb9e2dfbd01253814fc0630f49aa44849f01483c4b530ea9ae4094c91b64f7349b1b5779d217247e923c2b2a06a3dc8318e4449cad6bbd273a491c666b830b9cb2c6830eb32f8b⟩
def b40:Cert (0x800600108000000000000000000000000,0x20040802000000000000000000000):=⟨k 8 16 0xa1bf799fb925b14458176afcc2e16a70d935a1001495a916fcf1b2c2bf361aa4a86faf94902f16ab1499f540445de48837913f3c70f861e4d9a05d2694d59edeb066ca0dfe9e093e741a5059b922dcf8deb72f445f599649fabe7aead11d3f3f1ca5eb8581e16caf55922d67592281d0d7ab5a84f1913f3618ad064532eb3ac837faeabc5a4d16119353f3f4c0feac7e59250791822f4a07af15078f173844c015ebf0fce56a0f3c2f1e41832f72c32499f0b576371a3585c0c1608066e120f2fc0ad2e4d08f59eedf3e9705cedce79e95e0d261eb1ac519a67d97a474ba5f9d646beb9ac17cbc36d6025bd7d17391a2a061e154c980964960f5e964930c2d6951818a2e45d0df2cd2608f6023f025395e5e646958d40f8b⟩
def b41:Cert (0x20800600100008000000000000000000000,0x20048802000000000000000000000):=⟨k 7 15 0xdd2e79ba6649425adce7fd128f3626abc40cd174ebd1649232dbc33894df39c32d8bc5ba164abaf9e0a7419644d26f39fc83715cbfaf2f56fd112b7bc08923d21954efc64b756d3e1e756591e54ef769127f49f48834cb4a6ed1e7e59175b64927d5eaf57811732e0694d1e7d5a4cb24129a5689bcc880ecd56f54fea9d9285ef922818f3c70a0ec5a351abdc9602526b22623⟩
def b42:Cert (0x800600100008200000000000000000000,0x20000020048802000000000000000000000):=⟨k 7 15 0x66f1e88894ad12d5a28131329bc18f621a78313c73ce86e5722e1446a44a576b84c4c525c63f9789eeda2713c9cb31df56f9e2aa63c88d3e3623d20d4ae464377255a5e344c8b2d27ac8a7302425684d0685ea36c8a92fd2e15f9e933cc0e2aa4e030a84962645f94ad29a0d850a81c4d9367022a3170ac47e623⟩
def b43:Cert (0x800600100018000000000000000000000,0x20000020048802200000000000000000000):=⟨k 7 15 0x6e67ba27ab449967911a10bbc295e794acc3d325bac9cc0c96e96b4db6f5084a4d64be34f64c0c2b49810ea66c92025a0cc4e8c088b51b6465a4a27e6a37494464a368946c4423d72365a94327bdcb⟩
def b44:Cert (0x808600100008000000000000000000000,0x20000020048812200000000000000000000):=⟨k 7 14 0x373336c7493cb25b53b24d8c968ade1d4ab8484d28e58a78696abc20735bb5e8e9e1c8debfcbdf607335bdf8859f2df9f8ec7ab9a9df9fbb689916c97cc9df3358568b538a9928ad5c8e0623⟩
def b45:Cert (0x800600100008004000000000000000000,0x20008020048812200000000000000000000):=⟨k 6 10 0x325f8f35a98b890841eed924978b509a41144fdfc663dba20dd06588ca691089422f5528226fd5b2f76f549cb99d0cbf3a4deb⟩
def b46:Cert (0x200000000800600100008000000000000000000000,0x20008020048812204000000000000000000):=⟨k 7 12 0x25954a10c5e24a49f2c1d12c4d090e53aac51194165178df9e2f2d1078f4d084d2995b2528200a16a8c7f25d4ee14279fe989268f315d9e285f21e9e2c83c88c89b13b1f2d6aea112114cb35c94c542015aa534668922012cf8a847e604c4c8b⟩
def b47:Cert (0x800600100008000000000000000000000,0x200000020008020048812204000000000000000000):=⟨k 8 18 0xdb4a6e50f3926af556f728798e679c918b15b5b649233a72fcb918e89d6d9e1892096837093c42253493524de6cb6e7582265b9586649a577950c785110478a8916650d777440391e69484269073a43c4a7d461ebd5e0745cd063d6a627841989e649d1071e7cdfad89cb4ac6f9aa9e28db283d53d6832de68f346932cb90f3421379a54aa4a795b264f8b2359de647d7aa75a18bd2927cb4898b7c585cc87af4b64d6e72d8a86bd56e1e68bf58e779247bd19d4ee86c1f436d7a2263c11f2d46313c6a3139a08865eedead147953b448d523ca9cc9d2f498835a44fa1e6925322fcb⟩
def b48:Cert (0x800600900000000000000000000000000,0x2004880a000000000000000000000):=⟨k 8 16 0x394af2211f1264f5ce74922cdbee73834d4a3fcbf0cbc4fd6836f9be6174b7e7af9c8beb0da64c5b28d40d12d4e590f46aaaac7910d68d55560615e3e2d76910a8e494ff3002b2980dbae6f88989e194cfa2e220034828e2b34c928860abeb14f07e56d2adac2b553616540574990a7e02b5d9e82afae6b5499f06bd386833ef80fd64fba4a9ef8646fb5521e362f76f02a36e2932e06a9f10b3f9c62931e72191309ac4b7ce34c86321b05aa9b18974dcbb192794c8f4f8282485779f3ca9f5d8f52fd2cd2146922c8990dce711584373843b0e2788be5b9683⟩
def b49:Cert (0x800600100200080000000000000000000,0x2084880a000000000000000000000):=⟨k 8 15 0x72f53b77a701264a8328ab5d00c2ddaae8e047b648157ef948f153d67cbe5620a112b9dfcd2a58afdb244b89c0f54b9b5c0c6d7ee1bc100ce12196f4b7bccca9e5f2ef047938c89a6d32e3bd04a16c543a406644c8fa54c2badacc5cad379de5db91380532d80a5a6793afcb01a47d812fe6f30a93f88e0342ac76392bd2d57d5aac3b349b49b0a3e1d241835a3c419eae3227c97a68a25a0dd2057f5ead567962de2e43d1aacf27ae36f03a7bfc999e2d0da35ef3ca79a0de005949e0538f46f9330d3002a79d8dcb⟩
def b50:Cert (0x880600100200000000000000000000000,0x2084880a080000000000000000000):=⟨k 5 14 0x1093a651fbee48b65b1b29d06a4ef545034ac2274b8bd5e3c2b2a679d5e2c06d8feb02⟩
def b51:Cert (0x800600100200000000000000000000000,0x8002084880a080000000000000000000):=⟨k 8 16 0xfcc86520ccb1e5aed33f8a932147535f843b0e5aa90e2a23a2ac111f44f4fcd8697209962947b962f9c34c111665e2a8e2d95f843d6669ce00d202315a35bd4a52b81e27c88113acf910a49969241936ac4d14548d27170415b2a51a5ebd2f739442c22f977955818535629d487a71635bed8a6ae20a1e796214cccc9c67c868c99cfd349965110d2814f5b9654d1789162bd200d5e6904d6258c7f614794a78a50f263ff3f989422de6bd0c992d7ac68bf6034862c4f39635184596488f41acc974d86a2bb3450ae1bd341d088f9a66891156146e5c648625d34c7a2571640d70d61346b399e5d3c5d2546f5953fad9375df9ac8489851e4bf7cbe4b1944068288854e923449ce7f5aa4abbd68b49ca0d79c8cb3209eb72c0b⟩
def b52:Cert (0x800600120000008000000000000000000,0x20848a0a000000000000000000000):=⟨k 7 12 0x16b738c44fde65f08b0601106b41a543445aa45ca9c643c78c28deacd090ba4f29faf9cdfb7471c28d03382653189f64b2e9f9c87a35537e93eba38f26d266be219ee9ebe365b15e5b13a4d179c874923d89a482ec78921e06690f2deb⟩
def b53:Cert (0x800600120000000000000000000000000,0x20848a0a008000000000000000000):=⟨k 8 18 0x99b638806e5058f43b44ac6c4c86e53428d63f8bb174c069bfd888bcc6248d06c56a370858f9d1ba97329dd321fabf30856a8ca62c44910b944ab7c2e68f295414ab63f2f72f56189d64db9adacbf06b4683729a8c19eae9e16e1652c28ef879166e351b44692274b68b8356518974f56d11122b74e9fac2e21351ab4a9c95a4d06d8e531a37a919a6a72b321ba749abadd89d303519e4e9f17e3dc91ec6e6061e2cca683c8d312c642e9c178e3c5bd58c9b352be389ea4615a6d21acc869103346b8de8811301ae006c8ee80362b62c0b⟩
def b54:Cert (0x808600100020000000000000000000000,0x20868a0a000000000000000000000):=⟨k 7 12 0xada54f27a6278857a72c86bd2a9b05944fcf1e97e974f8d36b13c54016e92a72b4cb8ad57449fd66bf5ba66006c52e4c4d0d6f4696631372c1a4b97499acd323f1fa953faeb235bcf2bcf908dd274360b3c615b24a835f7c2c41a21f02499703⟩
def b55:Cert (0x800600100020008000000000000000000,0x8020868a0a000000000000000000000):=⟨k 8 17 0x95be7ca12e9a3cdb666cd512f1509ec857ee45740a8e28f2894a5b85e0d6be998515e4d90a374923b9db28be2fd6e8e5e9a2f1ba7cee435c5b8fd68b8f93689d9a4d36212399be41b358a84b27b404319a4d7ee34c6e596d76fe47a38aaf74f269d28aa9e3b9b7c51b54c4b6263b72945a433c3951ea9563b7af90f9d26941db15cd664c96e528b48598522654d13592d33dc2952a9c295643⟩
def b56:Cert (0x800600100020000800000000000000000,0x8020868a0a008000000000000000000):=⟨k 6 12 0x1d3022994cb74fe60391976afc366c4c3284f1e981e2d1f158110e66eab1ee4045182dd27e517a474bf732f8699f4515ba4ca07c5ba4d8643b5d22cd419316e4e9506515993⟩
def b57:Cert (0x800600100020000000000000000000000,0x8020868a0a008800000000000000000):=⟨k 8 15 0x3293ff1715cb71aa99321f36191c5a9c59abc7b87ee65c2d539160e2f96e2f9c347df266996834c944564337de0f6498a4582d11e29037d9e45b9b0c8c63b484cd76e65f963b4819396c4c1220ab1ba42e11028d9d15242af99e459b1755e2c4b3cdd301a4188a364fa44219056aa422bc53a51710c94921f100d70678b14524866fbc5161b29243517c31b163b6f97462f4921913d5e212e9247e2a4e2c5513626437886b7a72c0b3c9128f3cb262b3ce97931c913482a8b1667922e241915a44dc72a15e59e4c99b30ce8d72fc8c8e9e2d46e97db44c462f49d26fb14d1f030cb94244e89f9e4d50aac7913a28ac87e3⟩
def b58:Cert (0x800600102000080000000000000000000,0x20868a2a000000000000000000000):=⟨k 7 14 0xab335e6d3329a0d9a8d6228e8bcbdc854082dd22c3648720a3272368b16a8c19ba5d215bf3721404e5aeddcf9644f73030559e5d507b134b32cd6a82e514540c5ac4a222663d423a729b134bc52e19cea59459472c8789abf29534cb65048b9990feb⟩
def b59:Cert (0x800600102000000000000000000000000,0x20868a2a080000000000000000000):=⟨k 8 16 0x18b8b8445f13294fcd718f4cf733218e7cba8223d0b2e79674b903cdc97ebe28c17a70599e9b4d8a30bc5e2c735358b21b13dcb17044819ae5cf303505990cfc4e8c96bb2980dcc955d0d49afca6789d279342f957e745f160a64df65b6d914c47495eccfa4597ecdfbe4342931f3321fd60b4d81341989b61110f47935d244d9259918a33cd15b0d9d2d208c41af4627442cf0b25b15f465d52c444e92291a522842a46b2186428db833aac66a13e8bbccdfa061d329af411d484910355085cd46a3644d40a2dd3a4f8b2a739d24d14d3ada9a2a18c58a72f2699ee951c8d89d242a41119685484a19453978b14c5bed228ace524cf7ccfac8693688b9a432e2f7314146de9214c44350aafc0a3c9891996634bf50d2a7f5993adb279a300fd7bb5cb82c0b⟩
def b60:Cert (0x800600100000000000000000000000000,0x2086aa2a000000000000000000000):=⟨k 7 11 0xf2fc6226dd054c56d56248aa9ab47c4435f9740a1194d8bbc9d34995feb5490d21e4cb3ca8ca63b541968c0bc1a44e4c4a7c58f728a366599a393142d9199659a2325cb11ab83178aac7ef8a4372f142b167e3⟩
def b61:Cert (0x80600120010000000000000000000000,0x800020040800000000000000000000000):=⟨k 7 13 0xdaec46ebb646ae9208014c039d1739eab4d16f5ed3ec0aaa5a7334281bd56e7c0555517233a6bb512b4c080be312eceaaa0e633709c8d476b878a678bdfcbc6437cec2ef1a596aab4d038d4a81a11b204ab6c989aae86ae7284e465cca6dde150199b9ba0a06f445c91e93⟩
def b62:Cert (0x88600120000000000000000000000000,0x800020040810000000000000000000000):=⟨k 6 15 0x16b546dc38a0469565c51a15aad9f08b9ace66a823de954b9a3dc9b7a22e55f84d414a2c723f4e5146a518b1dd6f9b3c0f73277cd56b3f4b5284a93c0d867993e264e8a5ce0683⟩
def b63:Cert (0x80600120000004000000000000000000,0x808020040810000000000000000000000):=⟨k 7 11 0xe911a5c4666b4e9a4d519b2d5ebb5a6cf38142a8f29c29b741be751fe449b168cf38721aecfd344d5d50295434bc7cbe7aa7e679d23d7cb72b61a0d80145c249262b80d97e61523e4f969683⟩
def b64:Cert (0x1000080600120000000000000000000000000,0x808020040810004000000000000000000):=⟨k 7 14 0x3c8d189eac46a4226d4afc74b7ced424d46ed6128d0af29c8d35d34e52a7a424fce16cba7f8f5254f015a0ed254f0a1558b552212763c5a45d15ea46c44b940ac0b5516053b0d42b4856dd6d5eaa5f43c7aaf5b0d76ddecb559a5da58056ab69c2de9848eab⟩
def b65:Cert (0x80600120000000000000000000000000,0x1000808020040810004000000000000000000):=⟨k 8 14 0x93653a5e940ccd69a2b00a81c962f48c69358280ad202c0eeb492bb9be9d27230cf8538cd167b9f39165302dcc0d241ee72ad6dd6c38daecb264bd348bc31a542e1f6af582ede8ac986f35868e46ab7cf947ad08014a6182a002cb9a33e260a2b64113488dcd985e4d6e1ada2d00563b729ea70ac3022ec5a305d074ed3146dc1741d3aae09c6476d9584485690f106c017f2a3aad69b65820d184aa3a24dd3a05668ba252c305aaecb91e2d79ba3aab0c35680932ae16eb0faab1a1c6f07a1ef69dacc4861fa6ab4093e4891065cfcb⟩
def b66:Cert (0x1680120000000000000000000000000,0x880020040800000000000000000000000):=⟨k 6 13 0xa49b7c3c1b1e81639df21434022164ea430b7a122ab538b1c4d704346f4f16e815a679185810adb1fa6cb37345871813⟩
def b67:Cert (0x40000680120000000000000000000000000,0x881020040800000000000000000000000):=⟨k 6 10 0x34aae57e2120d305e9e32baede2cd385dd73b6c8ce0374b522af13d3eae17c9e976e1649f0243af27a716acc183c66af38b0e384512705279723⟩
def b68:Cert (0x680120000000000000000000000000,0x40881020040800000000000000000000000):=⟨k 8 18 0x11747161326c07316f161256b46cc2a8ecea951d50b35d968c53f79b2894616e951c5c8f4b45e285539b346e7967aad5c353f7b820a22b468cca71372b394e25a0737c8ed7af1462d1a8d9858edca7a9fbd1840d9a3e2b2de988d9ab58a233d164f9d2c2f52a7217cc3c4849fab1d533add2d7890d954ebe4a319af5be6a84bfd10a2366ab528f0b55ca66982724878b6eba9cd8e3d19b76ab568b0dae281d3d06687390a3e2c098340a92a6a451f8b409e9ca3d74ab2cd9a93b4a97b5d229b2cca6daf56a4dc70a04ea62afc2bae1486168aa8ae56ab33aef374f4908ae9243475774acc55b9d7c9e0b4df314a7aa45d1b8c098b3⟩
def b69:Cert (0x600128000000000000000000000000,0x8800a0040800000000000000000000000):=⟨k 8 23 0x5f4e8b037b560b3c7cd0ccf0b538547e491410ed004825895f2e1e048039f29aef946bf1a29a910b9a322f972868d7f55c0d9e65509fc63d7e0d78ee987fe4aba9fc20d5267b1c66d295b0d89b25842a0d2e5835940cf965835c941adfd363ebf4913026336c3022657e5da52fb4f96443505e25d6d165c650619e42e60b1a523d00975ea9d291e9952c8ac1a39258257697e25fe3d2f8b⟩
def b70:Cert (0x8600120000000000000000000000000,0x8800a0048800000000000000000000000):=⟨k 8 16 0x316f161684169339733a04abb5a0fd6e719bc414036ebd121e98cd33f0562f36a06c8e68eb1ad536903c535fb37dda40f9fdea5e6e53458faed20598fd553a3dda348374a8ead2457d58c5854d2b21a6ff9fd74de6c945a9da7dd257ca55d8d4075aa5939431d63b2153886d8d1679fa6eb2e7e5eab862eeb2493eae931a256c37ce8ca10aa61c9400aa4e081c7c92e73415fa52bd38e9761b8e590334a1d469d6161554ea94c3d2f73f4348ada538ed0aeb68f036971e9950edfbc7691753b2185d528dc3d46a8eab4703436d4fdc7b992256c391e0c56f27cb92632e674a931a7e49d173878fd6e7e987cc3ce0c08ab3c8f391f258724c4fe91a8d93856f4deb⟩
def b71:Cert (0x600120008000000000000000000000,0x8880a0048800000000000000000000000):=⟨k 8 14 0x176ca4abd52af3c79a5bad960f70ad2d4fd6e365b4349f4059582dd2ebcb21c0208d2a3ad2d099ad10f244a1bcc79a4d76a291333c3c91f2dd5c391302fd3a2088c0e08d06797c66838f16155ebd268b23fad5395e06998f739434be93d3cf7598f5446e284cafb6f8c5d7a5ea659ce555699703874035f86fa0e34f2b35bac685d18de6e871d6db2f3e721589e9729b2d123c4e9ee24717a4d2b⟩
def b72:Cert (0x600120000800000000000000000000,0x8880a0048808000000000000000000000):=⟨k 7 13 0x1ab74dcb2353adc6ad21f575228013353591e93f5c5b4322749fa52759a195e2d35b85a4dc3e2b05b95d768b322614ab8523c1fa78af363eba4856bb549234daf4cad660374bc2a93bad2b⟩
def b73:Cert (0x6001a0000000000000000000000000,0x8880a0048808800000000000000000000):=⟨k 8 18 0x3f2f4222e513a4c892152e72e64d4acea4697aaf4d4753528db9d3f374df8eb35cd6c57b9067f5df0169d3d12af989fac69c64ea58f446ea971b2ee7c70bf583351e8ff3f4fc223d086fd69ef4518d329a0dd2166a90665143d719622ed5055f5f2983a52011e9231db44a18b90d22d57c7b9f2237652ad47d7a58a796469f94a381e17a9d4fd6a9d3c883c41ea729856eabb5c4d7d614437e909a58ed5123aac17a387c813d264dcaf85f58564d0264d0265351aa30b8182042a2e26d56e6103d3227e9e4a0d2a4643⟩
def b74:Cert (0x600120000000000000000000000000,0x8880a00c8808800000000000000000000):=⟨k 8 19 0x5a6429c5969e29164f4d4691d46d16a3548a8f5163553a7a727a8b9e5354a9cd85cd1a8d53d1716c3776f127f4d61c3a5cc8a19a8ce2193f4d84593f4d863b11aa7b19702906e9bbdd482b3167a5ce438b4648b2c9ced53bb3438d13414e2c1daa0585cd198c9459a2cbda6cb6669b506e6868f6b45e2c2a4ed68e47a4d36de68bc45940c0a76b71a4c6857db3ba5eb8b35dbc5dd72149d25f979faf590288b82c1a4b3⟩
def b75:Cert (0x20000600181000000000000000000000000,0x800020060800000000000000000000000):=⟨k 8 15 0x352418727280bf04b66b8da3c8e6811aeccabc9684b66b467198acd3c0a80976ab39ac5500543c57628604480087985679326daac8a0a2a32f1e2b0e326405fa42b2b9394fcc08c886c5c658fc4a959a50a479f2c658bc9a3cdf986d32d273305b2c1efbc7256250d3bce971485112b3e4e560580f1496fa4cb22f158609e6689422aa32c0749d2197920c5263c9cb9b8e4ab9bef355b420b34a5634f4b⟩
def b76:Cert (0x20000600180100000000000000000000000,0x800020061800000000000000000000000):=⟨k 7 13 0xd5539b05699719300206d1579173252253ea977366d5de4eb51a6dcd6c54832dd9bad75ac7b24d653ab34cdf42445033e4af3ca4502e60b21d9d24cb6db352286d7a4f1726fd6b991eab97006b⟩
def b77:Cert (0x20000600180000000000000000000000000,0x800020061900000000000000000000000):=⟨k 8 15 0x29fbf26e57d01629d26110eaa32e4a490edcab48c32da4186970186580111108ce93eb0a8c8500ccb65a9a34ea6a9ca88f32f7214a72a21e254e55f5e1fe951bf5a5f26c8c68a332dcfd1161ed43cf86a6df0f3e994cb2e4fe2ad86a98c9836664434b9546487d6160381a242a1469e5bad6aaad4f8c0828ab3ccd40f22a218a4eb9b30b1da148951bd0e8359d6a418fca0c714f8d13f43451815e6810f49e5375b14eb42b019439a1226b6ba4ab0686521d9fe684d5e646ec014358f949a9ee3cf49e2d0adba5bcd91e240eec9aceb1ce94d1e709b99ab92e74b1a28ff3c3bce9f41c9d9e4d9a1e7e5de5562b81f4f45da158d683⟩
def b78:Cert (0xa0000600100008000000000000000000000,0x8000200e0800000000000000000000000):=⟨k 7 12 0x61b3fa6a15208d32c3688dac5992d41a65c8854905956bb7662376a09d5bb67f4d72494cfe9248f49e2dd69244d1d779bcbb3bc9d7a932102cca6ba7e904d70492693abdae640720a6846d17a4c9b95e4d226434daa5e58235743b079a4e143fd4d6593a5e6575b4797981b916844fcb⟩
def b79:Cert (0x20008600100008000000000000000000000,0x808000200e0800000000000000000000000):=⟨k 7 13 0x9b48437c5c8af163b36bab14cf38675e93af49176082e70a4f74d21978ea778df2a75815a2cba190d349e3626f365f035c46c1f4693c9bb52344853b751a0cb4a50e06d01e4d4855a1c76f84420623⟩
def b80:Cert (0x20000680100008000000000000000000000,0x808080200e0800000000000000000000000):=⟨k 7 13 0x4664979d55e53f439cd08ef2e444ca6f09acadd992d7a40d5272c114fdcaf6bd4913402d5a482e1178c9968f0b749708994c4ba1110c96e5f2c767e5967c9e92c64c8ea4a293ddbe34b2ae190658ba33acb691f54012bb240ba93abb57e75510f26f22070466a1ce1d5e454658b3⟩
def b81:Cert (0x20000600100008000000000000000000000,0x808080a00e0800000000000000000000000):=⟨k 8 17 0x4a74aebeb179b6362767dfac9bc079f1378046fb26a518992d21753fba1ea68f75a5437ebf192dfbf160eb4c22e0f3c9a941a50c088bb4993c9ad5535d9ea77bf81679379b90c07690ee8cd76902eb6cd7107988f1a9c291ee60c9a0d7c9041a5c0664de6b9a198f593010653499962ece094cb39deebf2ef26755a5de694699693c21e6f37cb11b93dcf30788086fd391067334d5e6da34ba32de64bbc30c4c97ebf1aa58867c81a5d19315be58a941664b5d9d0c96c876fa9def5789479b105980dcb⟩
def b82:Cert (0x20000600100200000000000000000000000,0x8000200e0808000000000000000000000):=⟨k 8 15 0x1e578379e73990f2fa3cb0dd21d679526f4bccb335d9a74bfca9cd9aba415a4c58f3489d8cf237f90d3ddb3791078ec00f34eabf74fd9bee9cfebcc8c5a44fc605fe640f2bf7a85e05fd54d79a2c32afdacd1606bb42bc74bfaf1c16f34d6c5050d64b42b2807eac5e0ba1a9b679900db2276c89af85e782b31afc6990dac3479a37823ca8e53358d7f59acd2879b37e502bc7e5b968bb2f275cf1b6e7085d3abeed1d4f27f62b40e6472f1d3c8988574348396b9d27d7e5b93⟩
def b83:Cert (0x20000600101000000000000000000000000,0x8000200e0a08000000000000000000000):=⟨k 8 16 0x394cf3f72fdcc05a6cc29e1518e9f06d625d1cb21b7421e2678cb1732f2cd2834031372ec7c933854d1a55bdd6836c629ce102255a14fced2e59dd56d5ec88ca569565fb87a8d760cd2b34b74cf784cf6e444dcbad8ac876362ff2f4eaaabbf1e2fe40da3545bcdda227634afc78e2f0205fb7e0d3ce190ceb1722b7a98b8ac29f9a44068a846f072fc76382ef3c4ca2201c969172095c172608cff3c2af380bac1149978d1ba794c5c64cacf0a02eb72c0b⟩
def b84:Cert (0x20000600100000800000000000000000000,0x8000200e1a08000000000000000000000):=⟨k 7 14 0x9a65f429bac89337e807942962dcb26957d20d01f464359033aa4cb4b9d3b1d3f4643599f4dfe62e8c49fc434ac86917882de69062d26a8fa321bdcbb1fae11d20dd263921e53ada64e58ab1c9fd528811399a03b5bf5fa483b0cb298bc5d98a35b97a3⟩
def b85:Cert (0x20008600100000000000000000000000000,0x8000200e1a08800000000000000000000):=⟨k 7 14 0x1eba73ce5364a51c886b985d26430bd3034a5d7b98a2bc6575d891b47b99febc5fa22f146fbae95ee62b45d721750046435cb870993a4ceb73f4431cef0abdc857d0d7e36db84415243ce6475b1763⟩
def b86:Cert (0x20000600100000080000000000000000000,0x8080200e1a08800000000000000000000):=⟨k 7 16 0x549508e5c3dd883519f4fc218edfa223567435a3c5e2c76de74bfd61594c19ae23a0a54e5341a659462c0608525ec5e94a0a9600cd255e962d7243c92bca629d271775864c99a51519b053f5901ad1a44d54863a5feb866fd20728b74e97367eaecc9a4322695a0d41a43c2f4a9fe881d6ec62ec6e99acae57ed795de837e8af54f96abf435d8dcb⟩
def b87:Cert (0x20000600100000000000000000000000000,0x8080200e1a08880000000000000000000):=⟨k 8 15 0x3d204cafc447c572c4ccbe8bf024737d8ed51a0c9926475b25410f0b15d9f97636da54671db54ca252e980d929403b6dc4c989e5d8f57aa6879743037d9fd407f5b96b9d25d19f4df7f5ca64de7d5d3bcde4c635951e6440ba9fd866e8dbda54619ba32fd7ebf2cd2e5d9c96e506f659a76675934b874bef8b6028db19b386fba565326c558d47eba4faf268a5d9b51966365b194539e4e84594366653fb79a54e580c16a90ce0765040694f883363adb8bf463d1d0d620072e86a51169ec0d5d321b93⟩
def b88:Cert (0x20600100000200000000000000000000,0x20800020060800000000000000000000000):=⟨k 8 15 0x33ed9e7455e45421a497ac020ec10d2fc5435cf790d2a7310602c32e571654d2bce931dccba749ba31d8f126b9d315632a0ed065032e66834afc6bb4a8492fe953968733f19120cb3e7b1731ab9de75bd66483a722a7e797e3b1d9f67f2ede6609a9517ec52f4e67e37ae0b46af20dd2e946260b1772e148913f37c764d1f15bb7e64d4a03347392146e93c4a131a68d2b6dbe790de678a1aeda27b980c422ce784ae0b6192e8e5606be5a3ce6c9f3d28bfe4ba0a9b252fba6c08b5dbe4557a71784b9f3dc906c4cbfbca54dc9800fd2c7349d7604475a3f1b9321bf429e66e906737ba669a06289ccca2a7536ebf2953f0c93180c5384692a3ad1b93e52e4e688b9231a30f57cf82de4fef01b5932331d8d8b⟩
def b89:Cert (0x20600101000000000000000000000000,0x20800020060800200000000000000000000):=⟨k 8 14 0x566e868448072612987a9c3c28929465f2f8c9267d27980312679f0c59248928cf1a25348c3055609188d7704d1400978c9d153166af4c429d260c79ae728c6291e09680547bb978ac5e066893c5d230c96d8f26a51077495a29425d598731cdd2b0c79d2aafa3c85aa4ad860b414a834abdea7798e479b248f7e6525783c5c57af952bb0f15296362fcbc5ba56200efc9bae192bd22dd70dcbc5bc378acb4af7e095d1392f5bd3dcf9da8a8450ad483b06792c56391ca0d8092c0d3dcf9ca8f445759d78ba30901dfa4e0b⟩
def b90:Cert (0x60600180000000000000000000000000,0x20800020061800200000000000000000000):=⟨k 7 14 0x14ea7e8d7c624c76917d787aeb2fca3cdbba4cbd4b56a018c3d491151b25404d55f9aa5f99425d403305221e785fa7d295c39ee72928f46c60440cc06b9f3ef305fc92b29a95343cd07a9063f312a3c4bf3c6a9406cc2f298294552355d9ea9a6c878959503334a5e55d5c2823ce26ab60b2e7a3⟩
def b91:Cert (0x60600100000000000000000000000000,0x208000200e1800200000000000000000000):=⟨k 8 17 0x624390595f8bce545480d222a697b1052c9f2d54d9a12bf1d8f1695ea9d1bd7596210d4a2a78b7479e77b27c8a895f8d060117ef23d894464d0c0787a65dce73627814bd74482d5708785423d96ea8313ce14d23d899cca3f3dcf8c0125f9c5c28338501c59cd1a56c324f292589e16a91a197a9d1f2a0c93c7c12a4cf3f8a9446276301afc37c946ac4d86ab6154a9b24cff5e2586f5d6d64a5677f2e84135d64c7cac3f1ae7993fbc4652a26d0e885463058603126c95c91e9483d55a1708f648308f4ad87cba7e5ca7e3852a302201b93⟩
def b92:Cert (0x20600500000000000000000000000000,0x20840020061800200000000000000000000):=⟨k 8 17 0x5db2195c9c1614051a443075950b41f8bb641d2339fca019cb40e8c1720b54bf3c156658938cbf18bc64198e6064341894c068ee6b69801e0d7e78e144af9ba5fba8d7a4b168757cca9893e2c76a8d83c1865e248f33dc980d01e8eb68f001150e2566ade24af9295e3c52a57ea3ab197c694f4ada953475c162be2f275c2a5795e5a3e1cb51a4789683d57a1718b99ea1d264a2a80dd89f5925cf31e356127c7d096b9c3f7254b906665d50933cf1d935584145ccf2f4f14eb82debd55a18ba6a896aa95953978b1a679fcc5e049c8a95b6e860a89424e4658e6f9b1395d55a1d2862d2bc79763⟩
def b93:Cert (0x10020600100000000000000000000000000,0x20840020461800200000000000000000000):=⟨k 8 17 0x395cbca090e0b6335ba3008a311aa0e624c94496388028e695446805025d1f0240e288241aad8ebf715a28b1650d761a6583d68b97824182f112d1f35b0d51fa50073ac802e624e79be419548a25d051f3580d7ab08288e9e268904dea391e2d64bd60156883883b084d57ce0fd60e101186a96054852a416c4b1bd7a7c3d093baeb2c3c207260858a857e624d32870582b1a8daa126d582d7e7116de601229a6d1453f31279cd329941d26aa8824f01536cb778a6e7199730bdcc50012fe97adb201060cd46fa419e8ccb⟩
def b94:Cert (0x200020600100000000000000000000000000,0x30840020461800200000000000000000000):=⟨k 8 14 0x62df392d55faca6cb84d507c0da1e5e8f0619cef43686544ac4f8c323c8582fe9d3744219257e94a64580daaf045940cc1616547e6c3e563b9046e57e2f1952ebd4d5032af4b0c19fa2552a85d3a7cefcd86f97eec7d0124ae2c499e7980ca9a45e0cbca552a5839716aa0c2263f8c2db2c5a15224aac322461828938b2a6f582aa439f102d6c83349a1cd53c5e16caa97be0987153c595301aa778950bc5f2893e523c93a1f9bcf19672984f5c1763⟩
def b95:Cert (0x20600100000000000000000000000000,0x230840020461800200000000000000000000):=⟨k 8 16 0x313696144e27c40ae5817acb01238d12ee4e261931474a827bb74417c52315acd81e22a56ac62d338289b24e9e5307a69358186cb9289f2687eb65263a2365071695f2b1f06561cd17c3d030d478e46288f505ca61bf87a0e72a8712716ca997aeeb2e66b6521ccb8cac019f12d31cba5469d30aca60db225f894a2d5a724f12912e52e482a1b0f934206b1de8048c76a85a6c582b16573cd33ab24e832d321a656e9ba19116c705f0252ab4dc9169248b7e25794838572caf7594d60436460b8b44c4feb892b31ac991c16e4ab45e35525a6c3250b4dca409763457ab4d84af283b92865f986699b914e0a87b02591315c98a44aa30d03d68e47aac762c0c354110c604f1656386cc8883438dc51ad3c2fcb⟩
def b96:Cert (0x100040600900000000000000000000000000,0x20820020060800000000000000000000000):=⟨k 7 13 0x25254534ce03c773f45465f2bb0885405aa4c80694d133e353a4895b0f968863e8a80b958985f2b0c10189394890f2a26bcf1acd2f346bf06334f9cabc550c3c62bb315a04434ac058dc6b307953a48c028062acf768f7123320b41aa503083d184007ad112806d68d53c56083cf4486ecdc6802e7a3⟩
def b97:Cert (0x40600900000000000000000000000000,0x120820020060800000000000000000000000):=⟨k 8 17 0x5a4483cd00252adfc8b9b26c3045a2f94610364d8801535de728c007eb66a883cf1680c7c78b0d17cbbad2b94885a6899abcc3329e82ac14022e53caebe4e82e674889133e4d780b19a729e82ad79e281d1617788ca9b695113cec4c3d06b0e1569e406ec422019909354950a4cba1a4504c389a2b43980c5243818ed2a838a489dd3cd0ee03b19e5b85474ab4e9b803ca6ab60bc912e78804ad12233ad198c46ab0955bf92d3450179d1e50ab71bc5d1265603982d8d043c5be598ed275813c5f24bca8e8498a5e55034a20149d653c5a5c2a3ad1b33⟩
def b98:Cert (0x100600900000000000000000000000000,0x20860020060800000000000000000000000):=⟨k 8 16 0x46cd08d9a1188d5677909bd5f072f138a64e86cbf487d4b90861b2729e3a48872b1f97790e09d9281cb560aa0f10917e59539c80db4d8f17478b6346d6632561c459b1e85532d1d5c113a287b5b9603743276b566c925b04b587a1cba0c9fbe818fcb21e2803499e0049a303749928e2d520340703c8458d54c8ce2347941adf33798961901e0090d337984487a344f86af22163bccb38b09be569b0d592d1a7110d878ac006995509305f1034489fc8d3e3b188d326183a2c76a844d1794cab2506651b2c946735a2a0aa639f2b3a283126832ceb⟩
def b99:Cert (0x2600900000000000000000000000000,0x20960020060800000000000000000000000):=⟨k 7 15 0x834c8042cb00b08009304c819180b18327b2e2d32438802af118f46234050ca669aefc9de860cfb51a78e2816346500597aa74d569a646f46da07b10731873040f9474a9ec73588cd400565711b400093b18a2346036afa2b3e46d99aceb⟩
def b100:Cert (0x80002000600900000000000000000000000000,0x20962020060800000000000000000000000):=⟨k 6 10 0x32c1d8f94f1a1962849aade47915853920df2642950e53515aac2956158ed3281d8c17c65086d8eeb⟩
def b101:Cert (0x2000600900000000000000000000000000,0x80020962020060800000000000000000000000):=⟨k 9 18 0x5ca3674033625a5ca0b3222247a0731cc090740e1960a00ca01a812258603463911a0341da680932a7ab4c8c07bd124eb456504c9928157448932963c69961ed6136c75d4e687636f72f1377d06281a00392b0c7ab41ca06a95115cbdac3986406df4168897321bb7b96390e7634c81c31cf3c2e72c5036f562d0b939a182d825d1639586bcc176b9ae06993a9785dc06b10c97cb2e533cabd35c8db6d8da83ead9253e9e48e6a9fb435607345dbef21cc96c48dcb5532aa07046d8cc6ecf940e8d8b7d9add26778fcec19039134c81c4ad87136181ce4af391e38db393a5124740c86a1ce9f6136cf8662d0e68a02892372db205e03bf92b7a1deeb443bd8cc8632ae26c9179b41c2e0200180d0e40931ca0d10aca6a37478b7472579c89aceb⟩
def b102:Cert (0x10000600900000000000000000000000000,0x22962020060800000000000000000000000):=⟨k 5 9 0x669c9172975b67448c56bcd6666049a242937a12d8125d4522e7a1c4865cb3⟩
def b103:Cert (0x600900000000000000000000000000,0x32962020060800000000000000000000000):=⟨k 8 18 0x1e9218989003e5c3f1618081eab5e41078e3232e68f948686d23a57b5cf00165689400abb1a4d6e4d5a67f1d1b9358dd2b3dacb33fa48acc21a66b6e3b331b898f6b14a6acbab2c5744f7ea20ec5619db6e2acf6b3490e291dd1732cbb269e6b26c20f2e468aedcc6e5a9329a64db6c07344993044c9076329659aa1ec6536bc5b63cb46ca058ca156e7972598335619394655e61762078b602bf48a95723bab560db43bf920f29a9c2f429316e8f29617331c0d3a0ab848cb394d147daeea9213589d8dcb82c948bb072bab105a0b30b82d36902d2998d2806a0566836e999e82182ac92502e07209d98e559b41ca0d160860ab12864c3905b58e6ea8628d8d123a532270455bd3⟩
def b104:Cert (0x10008600100020000000000000000000000,0x20820020860800000000000000000000000):=⟨k 6 12 0x10f814b9774a374edce0e79a4a9c04975ed6f4c9b15ef364247a1570a2d26d9195570a57b97970aa7b523b1bf7855ac5e34905c3262db6b96aaf4e054f3b95d663⟩
def b105:Cert (0x48600100020000000000000000000000,0x30820020860800000000000000000000000):=⟨k 6 15 0x51b7934855d6d695ead6cc1caa6b1e055aa5f7598d920a443cfd5af325a916c47af1a38bebacf8a281a3c2a22e6b9586fce53a3cf4a9bcc4560dd7297c89729a9da505723⟩
def b106:Cert (0x40008600100020000000000000000000000,0x30860020860800000000000000000000000):=⟨k 7 18 0x6ef4219489e1e44779c562c76b01228a21a0832d6709940d13f7b13c5d72b5f985797697e6b2585973d29f3e359b162dd7f5b5953a7ecf3cf4ae5de790533334ed4f028c64307167814ccde8db4c33086f972375b236b85f3e5ed4f179e16ab4191fdf0b5f94c2f4f17acd95ebc40f1c26a0acab⟩
def b107:Cert (0x2008600100020000000000000000000000,0x70860020860800000000000000000000000):=⟨k 7 14 0x1e688e9e786d3a15724c5f8c71da418b3a5d597279c8b0a979ee6e82880d2572d2ade99e4cfc2feac972caa4874e06f118faa72993c506d4a62e5375d97b58a469786973ee98b6b0cdd3d30e62934f136b15a3cd7935b66cb6f2a7a4b3⟩
def b108:Cert (0x8600100020000000000000000000000,0x72860020860800000000000000000000000):=⟨k 8 16 0x5ed8255750dfb41dc66991b1a866f5631f9f435ed596796ac262360e2370965232acb219b3fc848ab8e19f3caa781ce69998a549ebc33192db2dd534d7ca4c985a4d1eedb439f0ea313435de7aa783cc26a2ac144f1e68b2e47eba37c729664f3cb059ce8ca625c6df2de713ab56f0d8b5495628b39c9928c2debdad93539e8aa59b97393a5cd323a70e699bcb0568962b4c293bc8dfb564636cf12e4695829517a53a8ca155280c9911925153b485480e5a6283814634a49aa029c8caeb6bc2c5684d31c2d4ff78cccc6d9e9590df215149424e9065975c53f02bc644f42cd9436eb73231bd4dcfacc794d5320ac6b3cd5f72814358e429ebde06d3cc8fc69455bd3⟩
def b109:Cert (0x80600100030000000000000000000000,0x20828020860800000000000000000000000):=⟨k 6 11 0x1cb5ca478d5f145d8d5185a8d0e187c99ea9a2c2a4695aaa3766890eee4e951231af1688b8e90a0291956534386783dd2a7c3f00a8f0a91e93⟩
def b110:Cert (0x80600100020000080000000000000000,0x20828020860810000000000000000000000):=⟨k 8 14 0x3169267d11b0a9aa6d9479b39641978582df017a4832e89d9f2b948301544358e67223f55a662a9aa6a8676632850f79e186648f49ca72fdbe17088beb18828c60b338566056d6b2e92bf4cf7dbd98e58b32e4a5cb0f76066e9c85983a4c191e4d163331c9b1055058c41961dd1534416c0c88e35cb90358733cb119fd22cc60f169eb019e3e759973117419adf8f2893c0212b3372ff6cfe8db5dab964c24feba0e60af9a2eeacb54dd693dcfd5d05630c4f0b9c8fcb⟩
def b111:Cert (0x80600100020000000000000000000000,0x20828020860810000080000000000000000):=⟨k 8 15 0xa9f187daf822f44ecd5235d50533fa4fa4f26dd6c488970279bf5b15a5f8246279a0595f568f4c4ecfafc5aed1126adf2a867661aefafc0d6335e88805648800f7ca72e666345bb93062d102c152ba4807a62faca9e2da2012433236c8fbf54498118cab0e7b9dda049195449e397cdc948b1693e6a41e9bad615ec89863cf1540b154586fb553273c889f15351af92235d2361b16cad5277efe96a62df375893f5a205650887bdd313902b148c325375981198e9f05fa9f08db1fd10c7396672385663966bbfafcb⟩
def b112:Cert (0x600108020000000000000000000000,0x208a8020860800000000000000000000000):=⟨k 8 22 0x4a7791902690c65419f4c00199c475b46b249119e44b12b067f1be139564d0e15256346bb24b01efbc11b5bfbccf31e489fd8ad0e09e58a49a91548004c5aa1d65ca481f49e4dfacc729de23f463cac1de33394b31131402f3f598d8525f854d2b24cfe1ad89da4ef762e68807bad2689550199c460e57696648d2e7495c20b4ce039625157aa35f160950b14b98d31a55a27eae8c7a4d36a80da5bb327c996b37ce17d77981a24ab02619dbe9f4f146ef3174211ab59c06668923d06f0b8943cd137951f598f2b01b84d5077c95078478df6b321b7588c16887cf168220259f447231afcb⟩
def b113:Cert (0x80000000680100020000000000000000000000,0x208a8020868800000000000000000000000):=⟨k 6 10 0x64a54e4e8b9214998d91b42b645bedb6ef372eb7b1cd0a93251b0de2197d4734283181311bb53de9f2f154af6291e54f46f1998f32b⟩
def b114:Cert (0x680100020200000000000000000000,0x800208a8020868800000000000000000000000):=⟨k 7 17 0x14db5024d7c246af562d9e7b5aedd5ae7d915289b5972d70f5be73ebf4f791af2bfa1cc93e2cf6235794fb29a1c9fd88d76c85db4df59634d805e89ced62324d1f5459d154ecf1630ddac0982dd0a26859b52149bcd51a38290eb2e18dd6e2cb311abc55b3fab770b67b11de67f09cc695be4081c9a6dbc3adbb5a52f32b⟩
def b115:Cert (0x680100020000000000000000000000,0x800208a8020868800200000000000000000000):=⟨k 8 18 0x62a8c3d97c62c5313166ecc53aca6c83adab7c05bc300b10cf62b4ea698bcf372c72a794cdec3324db846504c724416e39be307678474b97241a00c665b1311c334e7c12592b459a90e92b85a7cf4524b198e460e8b9a6d3619282e4d2514dda2e4d255e4c62371a6710e58e528b699efc9e98145d8d73ccb4db543662b4e8b894e4c362654e93b405de6ed3960aa0ab92540b39cad05bb03250ecc4639962578a942b6726463119d61cd5267db5d3c603b5815362663478ede5294cc72dace839e570e52a4151a5029520cb3ae66fd28c2f8b⟩
def b116:Cert (0x80000000600100020000000000000000000000,0x208a80a0868800000000000000000000000):=⟨k 7 11 0x4a63204626e93202f95ace5393589857f3726bb7627f5dd32769e6e891a9011e6562259aa2b59263661569364c9c6b1488e59e34ae5297bd4a4a8c4e12a0243cdf78c44aadd92ef27990d667e3dda55637428c5b35b5812595bb25666436eb8f3fadcb⟩
def b117:Cert (0x80000600100020000000000000000000000,0x800208a80a0868800000000000000000000000):=⟨k 8 13 0x1ab934419333edd735dd6d41e4f5ba6c4f8b26a1326a9246f936312288990dd6e90eb2698eebf9a834d917e50878bc5aed2211ca834c4c0397934d73a46b8bd522155d10fd4cf1d7acd6a026956e5fd6b95e18912c89a6bb1c807e64dfaee989da6429f568bd5d27c5e4d10743b68b4b9d39333749173a1d3d349a75a491cb0dfb022beae8c643f1cad95a558772a1e44f2cd2193874809131e3d37254d89ba5886ffba74b51b1390321a15bf086c3⟩
def b118:Cert (0x8000600100020000000000000000000000,0x800a08a80a0868800000000000000000000000):=⟨k 8 14 0x3e7281c2a0f01b3dbc1e1937a09b44205479a541ee236267935fbcd35c64e29e10de757d11aa60410ca98990abdda2004f386e8627835f33ade882a433cc11ad72ccd89f8fd61a4d50d61cf290b56491af192628d803c5e2e5227a243442a64900144436ee916680068b2a86580dbe635b1341afc8e35f1549ca1bfc6b79a44138235b1321816f9ca7a4ea56bb301925ebf12b5ebc2ed1e19481af8bb3e98e2f06bb15a74543464f56cf1833e993f5aa78c86636883c94b8d318d6c4feb⟩
def b119:Cert (0x600100020000000000000000000000,0x800a88a80a0868800000000000000000000000):=⟨k 7 13 0x119108465a2be1b14197634d8a2f8422b9489d08645cca94e930af137deac4f883b4c8c991782dc44df3a436e3b5f2940e62cd46991460301abb4b87464c16970c9c4038749c5e3bad9403d64d321bf8b6535de2e932843fae33a409a6fbf1881796651978d672913991ebc056e377843c0881fa48b85197f05bb7c810f0a827d243a4f1dd7592a7d6c3⟩
def b120:Cert (0x800000600108002000000000000000000000,0x20820020860820000000000000000000000):=⟨k 7 16 0x155a6b562c8ce17e9f114d26759362b8132a33ec035d2f94a30b02157337ce0dfa22656166c50058cd6a500434461ad5067b366a7c6f92ad201384085cd21d65617e9818731497154b985b2bb325e81306e17834cf6c3c1169311a5c3ade6cf30b2b067335445725d43409c055c2d36c9286526d22c69b1336ea338b⟩
def b121:Cert (0x800000600108010000000000000000000000,0x20820020860822000000000000000000000):=⟨k 5 12 0x99b15f4c5e9bae66d1148a0b8640b597499940f26a922bacfd79454cd6299453e3bac0b⟩
def b122:Cert (0x800000600108000800000000000000000000,0x20820020860832000000000000000000000):=⟨k 6 14 0x11911a5c3aa2673848423d645434a98a45e5624cb2a8715e27c82b958acf3c4c128644d947683769a6c466f5fd7894e457d15151ef868854459a882af188df3884aeeb⟩
def b123:Cert (0x800000600108000000000000000000000000,0x20820020860832800000000000000000000):=⟨k 8 18 0x41b05241af7cf10bf5a644251262b6aa1a54f1dd6c34b8c374904c86f8fae260cd4c1743a4910a86bbcf83c99a9714356054c0f2ba4df046b12808d8004f56050d2794a42a7e1ebb49affef449b2a6b13e8d86bb22fc06649f499a1e542b17d4179385bae14084595315a8dda691032588de06caa316154160d22822a62df3e016c501845dd6437eb1a665c6409cc1a72d224cd2a5d7f46bb41becd6457d31341b87b55a4cb06759bad641755e26f82c326af0450b87df1a8a80b4ab9170399be31204c9a6bb22c89b2f835ca22818d3d491557819a45e019b55d6c399b5348b41ac434f26b2bd7979469a1d50b854d06d5649fadab06e1e837499454da81986603d417a3⟩
def b124:Cert (0x800000600100008800000000000000000000,0x20820020868820000000000000000000000):=⟨k 6 11 0x2123e53d464cb59ccda3ea72b15aecd2156822c9690c89c6484284cad23d615c648f7afada69577bd73a422d2aeb⟩
def b125:Cert (0x800000600100008020000000000000000000,0x20820020868820800000000000000000000):=⟨k 7 18 0xe77b94e2495e0064d004e20662788c83ce875340f24cdfbc5072480f2b8cf880008bc9b47ca22126061495c10a8024e7007150e869500657f5d9f799e0c895759a73b990460b4a570443⟩
def b126:Cert (0x800000600100008000000000000000000000,0x20820020868820820000000000000000000):=⟨k 8 17 0x64d324a51e49f4399226dd268a188be7935d89b649bcdd250c068cf7464998ec86fd1909688fabe69b407958a4eb0859a4d664dc281d0d01fd3d6234c84b5e819dd639ba2575f20725401299e5069d1400d284683682a810cf7801e9311aa258447a1ae9314ef7a25de11a55d64309b4792653d567c10e06bd6564d10432bd9146481119ef268b233acde6c0cd4c76511113626c92a2107c5cb82cd482573368ecb7974991667dce697cafebc4cf4264c5ebe67537eb860257759aefe6a3389cb3b98f589d4d114046f118ec066421a077235a1544245c1e6f5b2dd23d0835d3f8c71908b47999344313218e416b900c7be56791dab401a3038cd021a5663d6239251908114168e562519c47403546937afeb33eba4b8f78372064e67f575953⟩
def b127:Cert (0x800000600180000000000000000000000000,0x20820020868828000000000000000000000):=⟨k 8 18 0x39ca36ff46b6f9e454c414cac4fadc8cbaa1c997d6163b48b99611ad22155f00f72c87a946e0c32f490c06ab17b1626c1a0ac01ad21f5f83cb1620349b57800a461e487f59533cdf0013f519f5f335db2785625f1cbc5120ad88d76f5c640e793266a046221a295d1ead17232f998648f8414646bb0c910010d1da430af122e658160b48bca8560b40623540df42d486e58d3852391711a4007a4c5986d221cb12b34a0d3d295fd24069fd6aa6c1ae940ae148be93ca61364030d7ce34e262f81a41306113a9af4043472f526436195f018036235e20d3783c4a62f2c533519f2f8849764670b467e935debe45054cd6e1e34c19fd7a395551ae47ca7934af23e2a3c2f13f435f09468c92400703⟩
def b128:Cert (0x800000600102000000800000000000000000,0x208200208e8828000000000000000000000):=⟨k 7 14 0x18d621ab95a6859ef26ddf41c999970d7cbf8c76a82e19335cac76dd00605ca6868aa0ae2b5bcdc06042590daa1b7c3fd3542cd401715af4ce8c6ab32e0cdd00403884b62ed42972000bd4e909a40ac19a8b5d0a02919f97a9d6938b8c90feb⟩
def b129:Cert (0x800000600102000000000000000000000000,0x208200208e8828000800000000000000000):=⟨k 8 16 0x266b1f75fd2c4c4d76f2641911c768b0cb0bc7080604f15da679062705f33a9a004b79a2cabc79003588d822af3879219668511cf96293d2ec11a2cc469578b4862314e939fdda55974c71ba60399aed76682a004fbb3dae6f3542cca80ba9172f490153435e90f3404b6663b568eb70b3af488d5668099935532c211aac3216643499581657d622260b21eb74540087333cdd2a9b2e8033cdd001fd88dbbc29cbcbe0dba00c6bf5bbf06b9600ab02fc7791bf168175262dd26e443c9b9cd9be395a6748ec19b45e2d50141f9cd33e087ccfeb⟩
def b130:Cert (0x800000602100000000000000000000000000,0x208200208ea828000000000000000000000):=⟨k 7 13 0x34722df4157e67a4d8342a3282de662cf88733911aa8133c8d3ca6c590c76f318fca25189e29b6798e4b854c6803b48d3ad1a1d6f4c5aa1a0136535c3411ae4092109c94228cc889888cb9a3e2f1e28d2a8df95faa8dca32c8b84c988884341a0188284653d4ddf341ccac4a869d815946cc16e519694c0b⟩
def b131:Cert (0x800000600100000000000000000000000000,0x208200228ea828000000000000000000000):=⟨k 8 15 0x627ef4a13fc39412a55265d5104a788e440108ec5aed62c9a54c5e4d425fd6b9d260d1ae269573c22ce0a488434c83069f8f298e4a835c7307f290f12a639020d3f18b395fbcdfb07b9310d3f1c5c2837881c5da5482fc62922457a222d3355864435e235e9883038234a11ba4c8baa4a7ea55a4e2c0b448b069c46b4184069f5cafd15311b5549a4a334a60c35ba5f8b02f17298ba305ae41dc8988ca05bad650e6c42a62cc6681775a04ca60b640832d1bad36010cfa6cd1f115321b1603⟩
def b132:Cert (0x20000000600108000000000000000000000000,0x820820020860820000000000000000000000):=⟨k 8 17 0x16b6f9f5937c906a35e847d102d62e585fd1665619f23accb29a94047a170a816cd6c5792e6572c7cb1283125791d7c5ba588e886e5785d0d1625170a98fc9a5c3ad725cd135d0d1ad1c52cfc769960cdc241a389e9de788e9734301ac5f901314cd20d566cb34543cd7304f24af498a71709f98ac5dd1730cdd3d382eb3a3088b8f3170b898ba0a3687a6ab4113f2f2b2a6692bc0bf2ef283d3d1be575420b65d2629c2d0c7896cb43d355a059e59532b1a7798207046bd396172d32286b009aed22729de512800d82257a4f2b9691e6baca266baccaca84bf5a2501282c0b⟩
def b133:Cert (0x20000000600300000000000000000000000000,0x820820020868820000000000000000000000):=⟨k 6 9 0xbb458c50b95d28f45da2ce0bc5ebc39793480b74be0b1c27be15e8a880b372c0b4da437c01ee5e2f1e88f416f05953⟩
def b134:Cert (0x20000000600102000000000000000000000000,0x820820020a68820000000000000000000000):=⟨k 7 13 0x16bd0b87454297a4fe91d5f687b9f2d768f354f801a14aa83fbca9e272b9268fb5e138d0e700a95a40cb166ecc59084e075d7f6afe55816e5e4d2afbfc1e680777a624ebc8dc806832799501719e201a395663c0ae01e78beb2a625dad21a6cd45f0abe1e4932032ab0a95ca15fc580d2aff590d32c72a35cb13c425956293251859d628b302d8b⟩
def b135:Cert (0x20000000600100200000000000000000000000,0x820820020a6a820000000000000000000000):=⟨k 8 16 0x1aa97bd0e809c9cac8690d1a6c9760571791d0d26947d65472c7321e814cac4cd3f5e919469de4d2159e66a4679a3c89a4ade80368e64ce62c4dcb2a705a0d3a19fd5274ce6142c74e4d939108bca6583c59a40671056742a6535c69d246e5e58972b05835cbe5123cbd20bc5cb2a7e3d522793583ca9d43c72f882d739ccaef37727921e734af14aa0c4fc3979479ca0e72b12c0b⟩
def b136:Cert (0x20000000600100000000000000000000000000,0x820820020a6aa20000000000000000000000):=⟨k 8 13 0x548e4a98679241cf167e3c563f28194a6058e48b91dd85435193610c2c168a44b8272ca32d3295cb358a528899aa53f079f27c6e480d372d8b175a95c68fcc72a4320ac7254944089c64c98b02c59fafdfebe3e4a510d06b120d23e17d6bb4e8b8158d314a517096b96c588d7fac280bca7eb89571953e172b9465c0d725cf1ea6dd40b069df394e8b854f28ca868d50d5c8d634e9335048c06153fafd6f2448266402f4783⟩
def b137:Cert (0x800000000600100000800000000000000000000,0x20820820020860820000000000000000000000):=⟨k 8 18 0x3d4069579fc2371af482e1ca1b03590273cdd3d173b48d3d382d46e2d1608d8b29b4711b470272c5204d09aacde997307aab47a1aab1685c9e7396e4170e6d64aecd321c167a464f125102d1e97c1ac4b5dbc4e05ce2ac873614fd2a30e2126a34382c62f2b5db2c526e67f08d97c9ab43d270990525192244a15325bb78730b21a1c166885693caee8f39421e854121ad2b2493e1a077064123e4d8823418c4829e6fc443bc33ca2313066571979afcd87b9f24cd4ae35e0fd5182c9e1ad1671382b5b67b29b2c9ae0227f6e35281df803346d1189e56f5a22dd2aebc51bdd9c5b960a65cb8034c82363f26a912b95b5b52a09cad0661c12613706e5334699cca11792a8247a1a7282cab⟩
def b138:Cert (0x800000000600100000020000000000000000000,0x20820820020860820800000000000000000000):=⟨k 8 16 0x136fd151c8c98b78a0bc5bc4018b35a8e5039be40033e28c84d067108d8b85dbe1690268b37a08d32711538cdd08f2d2b95b0b1655be51820003388c8e5a6dc2aa393f08a0b6182e80512d492775a64f2822e72c050591813c5a25054069e99a45be8c2013dcd2fcdb6f93c5b2b74635b960b74905fd5ca0b0c873f22aef394d2ea472963d0a8552b7cb4af064fd23f16e531301a15f5927ef72f7215f454349512b72619e64e2797258047a6246f72fc8d295e0e54d25cde823d5cb82d07794a2ad2656aa553e5660e2793512262cac3982e006719f4a02a78189a8d2a4a65de20cacd447e5f2d2eecaf4c14477505893⟩
def b139:Cert (0x800000000600180000000800000000000000000,0x20820820020860820820000000000000000000):=⟨k 6 12 0xc8532d14d156935256740b04b75a95a649589991e9cb196898a59345404e5695729523395a0ccc803⟩
def b140:Cert (0x800000000600108000000800000000000000000,0x208208200208e0820820000000000000000000):=⟨k 7 16 0xe5c3d969975bd10a372be9eb8c811419117e5d50a673b467b011cb12ab25ceb3845ccaf480cd1374440b48f7a61d572e161ce18cc90411196cb55ee62ba8c2d8982d7a4b3f6f70cbacd16168305225208749941fe809bd32a580b58be2f56684e54cafcba2e7eaf4e0b⟩
def b141:Cert (0x800000000600100000000800000000000000000,0x208208200208e8820820000000000000000000):=⟨k 8 14 0xbc8dea1f88765c3d96ab0a01c4f7aedcbd3681c8b4dae7c0faa2ce9937c85815a0c4bd5ca8c973580cca6f0ca7a69209b288caf2c96ca4ef402650736576ecba4f8bdcbd20adc00d3c4238ca1e32236266472d8679b210dcae887413d0f9348750a1b0e9359c403cacc723008b11a072231de59ce2fa35963d38989bf361a56bb4a92826f108c06a532bc595ca16789d1f100f9205f13c425e53d6c58a443d3e9cb3bb10c90b90b338c47e645835f941c6b9e21e835ea971e845a0eea0b⟩
def b142:Cert (0x800000000600100000000000000000000000000,0x20820820020860820820800000000000000000):=⟨k 8 17 0x33e9626276b4498f018e60f41b272894163d5f3268e70bf20a41a6d5da5c767a4ce00f0719118ba389cb9c88725248c06bd32cb9ef482f979947b9012a6d1f9c82cab3ca8be55112ed2e253921106970466594c4e320cd76915f20bc2e32e422085994d65919e6425783560bd26c34ccabd6997241fa60b94abd230cd3aaf4767a4648d783fac52a4446b51b05cb1b6d0f22a0268b1f81e680c21615ec37a7eb75ebfb3cd802f9795893⟩
def b143:Cert (0x20000000000600100000800000000000000000000,0x820820820020860820000000000000000000000):=⟨k 8 16 0x5da8b011c200abada55835ca92bfb83c4fee23a2af1728945501ee5862362ef38b66b59b16a882e50eb35fda1ee58f5f98bf055c1629a9c6a220bddac35420d28ab94f40d7eb0406109da1cc89b8d2bcb9b51378a8693439bd39c9d717e241b04eb2218eaa033aca6d73b402ae53a207345437344d78b4eb0e2ac32ac0990df08769ac4423d6f374251000de6bd0882360944d20d29c5a06b5ca53460c06eed7af420a272372d76d05dbe35cbd007441ad52e153d20b440ba2f4f07bb6898f130644254a65345bf5d9a089231adcb567ab626c1628337af89c6893aceb751ae5a8d0acb6f0ca3101844de6b50b3871361fa4a8f7801631625d6d12856935c038c5aed5a30d4a0732e4d1281c96e0f6b72f2b⟩
def b144:Cert (0x20000000000600100000000800000000000000000,0x820820820020860820800000000000000000000):=⟨k 8 18 0xacba46f3a7af330aabc69559a1ad59a0e162ec35c877acad39a41a07eaa9db5f8adef8abc758903d6edaf0e59574006c2c0bac72f48207389eb567c902ea4f2e49bb4c8c78523b1039a129c4031192de0c7e4cd7016253880795b169b6ef0c80aa0679716e4b8224994c4d86193cb062067e5c4f589629ca05b2c649177a794acc48d72bcb5cd07a15653178351b8213a357e48de8793a7e687c856d72c7a511cb41f2d72404360767dbe3f361aed95a9cf4a2396948175c16a364907ae50fe5818946c174395ac281af9705836bf31623ace09ff9566a44bad6011e92c5c80d7a6c5ab3f4997131f95893⟩
def b145:Cert (0x20000000000600100000000000000000000000000,0x820820820020860820800800000000000000000):=⟨k 8 14 0x136b1713f16f179e0bc5c2e2f0c58640669f0c799305ae791256a53c2ca20dd1fa729a259031c89730078ab316d0fc8a98bc1a6dd1aaac4dcf1cbd02959e0c72c41cf8e0b41e2de213f8c001cf79a0ce2797109629dda64f023f201be42588d7212dbf879656c5ea9a58bd6325e8e5c16c335c5f3b011b0da3f02e4903255897948e1e83165067284b5661905a1dd416a37575875ae409cb01658230ce57e5893⟩
def b146:Cert (0x20000000000000600100000800000000000000000000,0x20820820820020860820000000000000000000000):=⟨k 7 18 0x99adac588d9a22713c8455388483a64809ffc9f49d3f6f3e32a0d6958a80d824b0431759f105956d913d66ea0bb4cb3d5d26b9c48bbd39660d59a4d56f27ddb63b8895d8f6ca4faca27cb68b8d7aa55b10968352f9fcacada94c5e578e1c86f84180d1b806bbab495628569496719156221dd72f0a20d7692ade9e22a558d716871a379041c8dcb⟩
def b147:Cert (0x600100000800000000000000000000,0x20020820820820020860820000000000000000000000):=⟨k 8 18 0x3d489a45208875992d966835e9e35380110d3d0e948c9d27235daa4d208d202ceeb8c908c8832774acd06d4eba2aac95eacc16bd286b995a95bd06b95bc4accac49cad223d12f05b4335918d2ed5205002af06eb68013168b31690c46e344505e171721ce6b2b62c3363f215386806dd6236408eb2aceb255c16cb53a8bead4af28568b38a8635cb40517ca1d0ab12e32874a12509c1ebca00dbec699017e4cb3907596688f780e276649abd9c95afd44e1e1a8d77042cc698b52949766ae731083c5bc1eb21a6d21c575a66af54e9fd67bc3df7455de7281494ba9cf54d51246e3783d35ccd714b31adcb⟩
def b148:Cert (0x600100000000000000000000000000,0x20820820820020860820800000000000000000000):=⟨k 8 15 0x4234f4ba09a45c008bad61aa90448de8c3258778c3fa72e17224e56c78488a8038408c721dd2e64012ebcb62c93f4c5eb24ca1cbf38895ef3e90625c2e5635c9f8452461a034c90a8e575c1789174be8151aa5eac2a91f295293821ad512cd4a869e9aed0e1056e04f06b92e151aeed561546da1c8d7975a4cd3242a12c527404c33436f0004caf94a9e98a6497505893⟩
def b149:Cert (0x500040200100010000000000000000000000,0x420040000000000000000000000000):=⟨k 8 16 0x126c01490504d3a802575241585c242baba93ac9056130228e96e51d4702befba54c7078a4836064b93ccd36ef2b27851d63351c53fdb5c81aa14b5499e4814ddfa9cab70cf296e49302196d9bab8d44ae71016e9b999ed2dde49d96a92aea9019a44b8e56700931551e13067c91e09014972ad495ac960f098aa52b0787c92029268a3c06492a90fa60158118dd98261295894668934c2487983753e4921010f249b8d3ef4c929502c183c31b8d1e0130a7890a2212f746b6542b8e0308bebd4fd1adfa22c2829da8510ed62815f40c8e30de689200919ed4482595914a9518665a53⟩
def b150:Cert (0x100050200100010000000000000000000000,0x400000420040000000000000000000000000):=⟨k 7 15 0x1091be16c0d9917fa4572f25618537751c5361b845cd136b24c670a9960831adcd3206dcd53751404fc59a606bc26ad1faf8c28134ed649a3d60979ab8dcd79d16a924b100213f3e829942a0b41b0f4a8c9709f94583365318425fd3f59044b0d29bed8a5123206e3306626db6fb42819dccc698c240dc673534c171e7bdaccda6d120d79853⟩
def b151:Cert (0x110040200100010000000000000000000000,0x400010420040000000000000000000000000):=⟨k 8 18 0x85a5421a15acd40048115a814a2c17f7dd26506c0c8171b906ee4d3b6da66a461937384e375e6a38a7d9a2250938d4af2fd4ab34813857004543e21325b9432aa7ebd092f314cd68b3cf2e0b4502426a37705bb4d78e3529ab46636482ab0c35129b9c93a2c16d15a7db344fb747659299db305c9199d4fc6e16851c2db61960cc8682852456695051366a496cef3244004da7036cf5e614cd4d6cb40940539418331aac61a95e092739adadcd79b431bb3⟩
def b152:Cert (0x180040200100010000000000000000000000,0x410010420040000000000000000000000000):=⟨k 8 16 0x81b6dd528261366b1e4a892a70f2cb5581a3c0a694c272a35a3ada0d97ea83196cd104d9367b321235f8059241e13649926b766636c86ad227e166fd8e28d528c92ba84a8d819453452a457a259e0aa2f160d466f643494e12626a738ca270a159e709bb36e771d81ba0398ce6ac8dbaa1db8512984c16e703150ae0c765102813b70662709e082b6dde4282bd1031d8a5a242b8328ad9bed124d74a69944a539cc0c1b7344ba5d9fa833d1d7365caa2c54af190a7a053a2b672509323cc93b34ce00a7456dbadb25f0413cd4a6136e70cfd30319140ee6c78ba406525e56e71bb0e29fa8324c67eb001c66dce8b07490fe06819b66a7090f2f237bd30a6e922c3ed2606b24c0d29ed3⟩
def b153:Cert (0x1000c0200100010000000000000000000000,0x490010420040000000000000000000000000):=⟨k 8 18 0x12dc2f04b225b7db052945db9a2500f30bd95cd6e60e33e4d5e1e41394c17c153b71a5c317da86a360863cb7672956724396dbb4b07668cd2a5c1764f9fab55944f19b8dba61820856db6735d8a5ba747659e7592951c503240582d814d2984e14f9193e59ea2753bb353a8965b8d666dcecb70b6cbf478520f94cf0abcb2bebca9ce364959973656144abd5395894fd2853c02cbd570a4bb561e0ee68f779b6dbabee5192f38270cc970986e602262bd62a6e8ce4585b73855a02125d2093cc1130c66894181b3620e63766e3559e504a5fa318d78c2071983384e5308522e15818c29d6df0ade4f54b12c7c942c533f80b45029fc3ce26b73d23ccc745ba488c5d631d30365c2d29c248987ad94b73a2c16014d2905ed3⟩
def b154:Cert (0x100040200100010000000000000000000000,0x490090420040000000000000000000000000):=⟨k 8 17 0xc42883b2ddc793f9418c972bd4bf0098789b50a725c2d0a8a84dd30325284e331530c209b9c536c8f0a932dcdc6e8e8bf5b5cf4d15b6ef6e8cb9a66888a5344f28c4905324e1da894e07d9a2601eeac82326635ab8f7029240ca048049ab253f42402318325678283c1bb339a948a4a4cf83948004d1314cd664d1501e68824d812ad6099ac12243e3659998c1c1bb3f2dd4bfac4a18a633250ce134342dc6b86649206d0da9de64b2b06890238d6a77939b25e0e48acd1d179a2093c17942fcb852285abd43c81815f27ca6bc4c9705aa478a982d520029a00b54e0ef3b5db9a2021774db7c6896a2133361ba1d807c2dd6cc2582e868a3ddd8ccf2d521403eea8998c6b⟩
def b155:Cert (0x40000050200100010000000000000000000000,0x100000420040000000000000000000000000):=⟨k 6 12 0x15695eb494ab20986acd6efa0780cc2895d2ab0ab66729a2eaf48f7066e90668dd3d4142acc60b4fac92f9fc3c56603c98e8fa4a29cd562a39aadf145cd029bd3⟩
def b156:Cert (0x4050200100010000000000000000000000,0x40100000420040000000000000000000000000):=⟨k 6 10 0x7ad1498a18cfa992a308b99e5b315d1eb6b0cdb43c69798df105895d745da50a82530daa539561d50ea9a7ab680f179853⟩
def b157:Cert (0x100000050200100010000000000000000000000,0x40104000420040000000000000000000000000):=⟨k 7 14 0x627a92919206745c6b40a7fb56815db263086882b20894d33248205f14dce1822b3aba192b5049244bf4c01ba5328859af954e12082a0a609f0078ccd4415385a5d7a370af685695c28296e7d5ea67c66737a8a9698f3⟩
def b158:Cert (0x50200100010000000000000000000000,0x140104000420040000000000000000000000000):=⟨k 8 21 0x35567264855a8d2a11944cda6e14081a21295965a91e52b8302909261edb2cb9ad351ab4567563cf16c9057d5b0902b0641e6d442ae6b34d7c8c885b7361b0344e8d596995e272b43564a8f35a729c5b2565896955b6e53410b19b7352ca69517159d5f2ab328268f739b1ccb9d97c9ebe496475b3331be43c921a7d6b7287659af9491bb9d66a2a3cd6998d923285653cbbdb945665ced3c43bcd4784c619ac97d5b8ce6a9597eb80c39a27829f0696108080673449e33448525794853066ad9fc3df19ad3c4a843f66c0dd20c51433af9287a224514369ab4c21e700b9e885ba29719d2402821a28653479f566331a0b807bf1213437188c4ed74218ed3e372b5702b61ba2065cdb327b073f564b59bd9671a347b98d4b64db62e370c6a1774c368675c13⟩
def b159:Cert (0x1040200100010100000000000000000000,0x100010420040000000000000000000000000):=⟨k 7 13 0x438dc3bcd1abd3f6b731965d8d0a4139a4260a5631e9a4e352bcb483992d0a4d779e57a3737503d9743b2dcad857aa4d57a29640d2bbca5f40c9b0d7a51e6909b6529a8359244b88d32216d411d73d9ba371baf355b5cf66d97395e50c637395a857414827a53475fed6e4d337d2bcad76365544d0334a050c77b65796cb6e63cee6c50132a74630660a4129f647814f19ad3⟩
def b160:Cert (0x40300100010100000000000000000000,0x101010420040000000000000000000000000):=⟨k 6 12 0x186cad1e19f0d69bfc060042734756e6f4b2ec6d72cb25e849acd5284402e64be184d0372e4b2a963619cac5452ab830b965ad3⟩
def b161:Cert (0x40200110010100000000000000000000,0x101010520040000000000000000000000000):=⟨k 7 13 0xf3528544b5c62216c51510a59ad3a65b97379a0aedc039cb823b9c4d4bf96973056a78f26cf86095b8db982c776f34ecb85a6e15b3e1ac143b7a29a61ce9355e585c4a3cd2e25039d8d2e3b12965ad3fcd1e5c823cdb66e99a70933db75c7046e6a3569e0d1ace31093fd4a3e69152cceb⟩
def b162:Cert (0x1000000040200100010100000000000000000000,0x101010520050000000000000000000000000):=⟨k 8 16 0x1d46f10643a74bb379a0331a2592d2e051e984d1a7a577c4dedaa614c5a5ccebc4c53e814a260ecd79f2ca406925f41d997041d426c3d25e74cdc4bb489e01d877af3ee66b94054bde864d76c3712c15a9477382a56ecdd608f43adb9be44fa3c185b429be44bbe586ece699a7122389acdde6d10501863d24af956b0683308410b9a8da025d66d076601c684e53e5a559320f0f9bcdb489de8498f0c6ac79adcfc9f079984ac96bed067940a6242864d6b94c3607bc316b61b47e20f0c625ad3⟩
def b163:Cert (0x40200100010100000000000000000000,0x1000101010520050000000000000000000000000):=⟨k 8 13 0x12b568421216185ce570a6b87384b8d3689b85caa21384b994d79a8df4977aa2f369b945ef8cd196f6da695ce6816e675c2847a3a42954f1b47bb35e7caccc65962e64b5d365baa073a4e51d96357be326ad36e96e675b0daae94762adc20535a69cc52e16844b21b9ae11e9e25292cca571d2ecd79bcd5ee5ce56c6d9a3b379af4b2dd7039bcd79a949643379b8c96576b2c1ce56af35a649b50189049b8f43adab⟩
def b164:Cert (0x400040200110010000000000000000000000,0x100010420040000100000000000000000000):=⟨k 8 15 0x24c7138644346ba291783481153324950d7fa7f34868d3ee7a9fa1523982fde0a43fa2734a649ee23725b1cd7204b2921ec9cc299adea02ede96853f1fe70617be0d359a8def845c249294e5865cd3dc897606443e81204554ff9da7c1509092f925349512152385cd5294f0b151255765ca0a62912610ca59c5749ba5f23835ee6fe5d9937df9c27a9734b9e174905b2435bc22a773446e1218ecf330cc20539a6a3⟩
def b165:Cert (0x10040200110010000000000000000000000,0x500010420040000100000000000000000000):=⟨k 8 14 0x699fcac1a126485507c96e98a42db36315f21556624454ae59f27ca96e9eb050cd3bce7bf24aa8573a8099a6369576ddd12cd1a94dce8704cf990dde1f7a5566e35eb7bc904b55c2f04454b024db3578aa6aca12c049bce725ce4895b331579a9ce485469fae0d1e100424c8a454050cf9c6df2ef6cd3730959cf3e514c16c76a6a706d350b9a74b637192403b18bc2801266a2b63cb82c4682b8ba2e757e4cc11a553fa09c4db2d2bd2cd33fb1ba2ec502900ec9a7241501a3ead176091e697347659ac57752183f4cd1400e55898a46bd9a95d1036bb0292cb0dc13152be16ff006a0498972932cf475ccdbb8a158057a2a68b9c2045a3a2e54a9a0691582995d4d3e59af0451cae012002a4530b6e663⟩
def b166:Cert (0x40040200110010000000000000000000000,0x510010420040000100000000000000000000):=⟨k 6 13 0x1b37598509d669411c43326013b913719acb3e1899026dcf95a6e1106f5325dcf08040e5b6c552af6a5073a3ef6a8c09a33505a3c2824866d3709cb3⟩
def b167:Cert (0x1000040200110010000000000000000000000,0x550010420040000100000000000000000000):=⟨k 7 11 0x62df6ae59633e50225cb5ce1bedc26198237d012b2dd170b70fe1b15c2dee28c26d0ce4328b8a756cbe012a747b8d30a38a4555324ff14367c3f7b06361854e8b89b14c14029c192b04582e3c6349a6ece334779a544ade688e3225a53⟩
def b168:Cert (0x1000000040200110010000000000000000000000,0x1550010420040000100000000000000000000):=⟨k 7 16 0xb834e24446825f2db12535a58b1e6a4929848249199f0d45d87ce55d925eb3d2cb45c568cc64926691ed31c9654d0f34ae5294f374f243ca3d66c0012ec685128ec4acc6a582bcd4a12d764d7458fd30c8a4a861b4160dcd29b9f39076695b2b03260c90d6e3d9b25d92634a190496bade8f347519d322463f84271f24c2d623⟩
def b169:Cert (0x40200110010000000000000000000000,0x1001550010420040000100000000000000000000):=⟨k 8 15 0x14d1e5324e0c51e14518494ae25713415a82466749a2960512899766e3752ac412d4bc52235ae19f0db651f2b7b9848add385b70e6d14d34cbb0c88bb049096a3373e37359b24e31e25699de31d09c6094d092e68ab95bbde4897ad729c563b8c470cfab4469ce6096df68608db26286d36eb3725814357182d104704f92d9d000c747e4c50e680c16183a208fab0272913cce0b884f1766608f34ac11e36d1e38c1a249426cb6cce87cae394c68a9798ae765a09ca509c41ed4a3da606b336cd882769b03cdc257d5b644eeacc822512b25ae779bd4cce879b52f10639ad4b⟩
def b170:Cert (0x40204100010000000000000000000000,0x100010420050000100000000000000000000):=⟨k 8 15 0x46669e6873024a99040d2f30db5c9a8cbd09f53b7b8d2f33afd6f5550169d3d029ae659b71d9898e62639fce5649ea2be13b1199ad0a76cf69c3350dde85c0206daa3d0399b77b96d976bb369cb26875a7379aab62983156cb32e551468130db5496030b875b56092ae0014abbd004af94ab993754a1ac10ae97d64ceac5ac123c31045e17312d56cd00e634e6af39a09675b0dea2e42d0a6f4f72599188a8c9a69c6a063b3b2e5444e44f11d5c2d63bb335124a11fdd461173962aaa9739672813b33af47890a7834d8767c92a7194b464e152baa3a82f4ca9286ba56a08c126041544db3fc17312ccb⟩
def b171:Cert (0x40300100050000000000000000000000,0x100010424050000100000000000000000000):=⟨k 6 10 0x692eee2f3e7d10ab8c9550c15fb8178b58a70b14ca695aae521e04c0152b3260b259497c4d5e7518e1394305589688901e546a3a9861c29501ca51a1623⟩
def b172:Cert (0x1040200100050000000000000000000000,0x100010524050000100000000000000000000):=⟨k 7 13 0x75871b95729709592ef008f4f66f5e75ca7d47be9157e4cb599ead9fccdcab4bc8eb95661d18e09ca99c112a19ae312b1e02f4ecbb5ea07c9d99904846ad82fa36a750c6629ae675af3d5acdf480909ca2d75b709b4ae18c1daf5c1e729b2d6998d33ad4a70e85c4c54102d690bc032cb24e042f145ca448b44b4a89598fae53e4616a14a89582689a0e6b⟩
def b173:Cert (0x1000000040200100050000000000000000000000,0x101010524050000100000000000000000000):=⟨k 8 18 0x5dafdcd715352446b8a884db324f4121a1509ba75af35a02c9157ee68dc96bd118598c8868d391a59bc7635e6b0ccf7d659d63c91538a7f346854a62d194ab891e859b24c9197158d752859d4a2f3b54a5afd126c8364b569d3172212989e001529894ee71cca3a6b49b6c0cf14747b7098a70bb2f24df3ad79ae445ac93b33272896b5dcff2ca94dd716ad76db5a69cc93f5e092fcf14c467f36fbd33734c46665aad4e745aad91b1cfa2d30dbdcf86ca74969a7329b09be75432c199a68ff3917a8289635e558fe305be11659b0599ac069825810e6680d39c26128cef865cd3⟩
def b174:Cert (0x40200100050000000000000000000000,0x1000101010524050000100000000000000000000):=⟨k 8 17 0x46debf1698710c2e6634a8c5010e32aa8bcf669262a121db1ada926daf3b1abde59ee4cf4d33add4a90bc10b87404c36af392f4e5528f98c563f71a8a550eb69b541a3195c4dea026b9ca30be115a8f08af835b562adcad69dabf1e894f9a3426ebf346733646f8fea29b2bf78a20f145c2740ced9ed304cdf799af2cda3d32e4abb3ab18a35e995348395667545e7099a963ae5719ca23316e13d29a5e64b5d8e7bca3179ed35a7c378692e32a849b5db8c8a763519af335bb4e36c1259cd01c6fa535b45a675e6dea5a0134e78935a45caa1e8b14881231d8d5a6572c925eebb695ebd164afc5bdc3d08b51aeab4f4f2b29a27e01a92e19aedc6690305b6e51bc551152c6a73062f3964cd822a9a7899a2d33ad73d4295a604ccb⟩
def b175:Cert (0x40200100010000440000000000000000,0x100010424050040100000000000000000000):=⟨k 7 13 0x37254b4817b9a67d011510b958e3d7718807b4d2a6a9b1a454c2d1986d9a1542aa7dcd9b049a52e15e70cb328ef529884c9995f50f7ee045432d17b24da58fcf7225c480b6ac56fb91438009c26d6eb421ad524585c8d41daff298fce4698e9ad2422a7a3⟩
def b176:Cert (0x40200100010000400400000000000000,0x100010424050040100040000000000000000):=⟨k 7 13 0xc51a43f4ad5a8d96a203226dd0f160b9abd3021332b4686902d0e2f1ab4e7e54b5526613440d1972cd76af2598b8cd0f6cd0f48eb35a9c2cd4c40a3299ed350232e4b951a7ca83acd6a9273299ed92eeb⟩
def b177:Cert (0x40200100010000400000000000000000,0x100010424050040100040400000000000000):=⟨k 8 16 0x31500109408639acce83ae4ad5c1f009a5748256d223554084c68f681016b731a9aff27c02a264db55d059f6499ecd6eb4b0b1a0220ca68b510090c68d0110216546ce9675b654201a26497395e1d0132bee66dd92227c932f9dd3ed26273a9fcfadc6e549696500874b922fe7d4c5aa5a0e32452465833fcb6686cb4690b54810309b14d26735de6848d0615005f10b3ac12047cc085959244845d5386abaad3a1ad140969aa54013351be1aa6aa04df8a5aa4489cf72a12f32085a1335559b7ccd6fd6d5c235a3e1aa7ae746d599519af5341c23465cb3⟩
def b178:Cert (0x40000040200300010000000000000000000000,0x100010424050040100400000000000000000):=⟨k 6 11 0x1e9ca2a63bb527129b66f9f4c34033059a6bb4ab7354c2f09582c1081f188d3264f94c0d6eb07a5791d745b2498a3⟩
def b179:Cert (0x40000040200100810000000000000000000000,0x100010424250040100400000000000000000):=⟨k 6 10 0x2a5a93895f28434689469ab5c8d193eb6cf93c654a2c96d14d329a744a233212668606b0661b659ea498088de8b0668f510b452c98a3⟩
def b180:Cert (0x40000040200100010000000000000000000000,0x100010424250840100400000000000000000):=⟨k 8 18 0x4ad4602424891eb11b94e07863c8aa5254b4c1502578305557612833126d43adf693342cd61cb4068c60e0dd9ee6c013a93078fdf7254f0649c074f5ee6c68100b2a2134505a54cc9acdc0994a2a6606ba2f8682db3e8454e7e055f9d1794e1583f7c0541a365fbe0151a65452d73a32628d7360c8a29845954a9871268a2c56a9e16fb4a854eccc99374b5e9c265ed76596a495fa4a94c6a8e27169a53e54389008a6810a6d964cc1e66c96bbd6094a26e04b27552cc98ab504895a781150eb152a181ac19fd65b7d503f2d70553fe7b91a152396c5226352712992dca609d2b04c2a1164a026a9e162a54fbc126385ad27e093dc95106434a8fc618333db2dd29db6f834740ce69ee469608ba8cd15f8d59314603⟩
def b181:Cert (0x10000000040200300010000000000000000000000,0x40100010424050040100400000000000000000):=⟨k 6 12 0x4aa57c29a11f6358674e353264f1f1612b85614442118d729f0eb12a2f94486a8f92c13e44cc7304bd32da7dc0794e958312694782d2e7637c9445c6ac98a3⟩
def b182:Cert (0x40200300010000000000000000000000,0x10040100010424050040100400000000000000000):=⟨k 8 18 0x34d24d87d2dfa92600cf296352994d00cea6a19277faad2f30da74a59328b55aa5646a647a51f149a59ea4bcae7137129ca28a19e8596bcda70b95e4839f2a9f479277a80cdf314e69d5e6498b4c93b0b65a93551f348a1d63db85eeff369963ef6a1a616a213b9f3e535114d55aa13aed84554f1caf6a3422d8253855a451e8ab569a14734d4d2d3afafc4901616942e6134684a1ead4f7da3c4be8190684843d2cbf51004e19552c0904e55e8042e76a2433a51ac16d92a3e625b3768dc827967590d0271b4109c2a9c7961882582231a5e745a334688290e173cb05124150cd688c0c988d5be26956ab4b9ce5e9896e905aa6942e08e12606b0db540659e0a964c7a250b96dd2e252081cd2bcce2daa032cb5a651b⟩
def b183:Cert (0x10000000040200100810000000000000000000000,0x40100010424250040100400000000000000000):=⟨k 7 14 0x2327464c3f92aa996694f736358b9913805ee44bc658096d584dacd8dcac6ac097f5c8d95afcec793c70bf454e8b24df28f9a6e97afe40194d76e561e56b53286b3209082e2d2686b65bc523334fe6cd28b6ae54c83421693432d768884ad3266a3⟩
def b184:Cert (0x40200100810000000000000000000000,0x10040100010424250040100400000000000000000):=⟨k 8 15 0x6268b2829a3f29e582d5553e59d8d40a0c724295194d5254a3c14c490339a0a4065342743ca9ca90a5580b54a862354bcb966bb4028ca6297a3861e5193149abd583188da05c2a61aa8324b74c5019b96188d262928f29aed0e1732b12e1543abd03305a94cceabe15880085c9660b5a8a32982dcac4709ca51debe2d967938e56e50ab1194ab3411e46367f596f31254d9ebca198c6b9cd5156a9253cca8c174aa9fc9a2895fbfc3528ca68ce56a70192961978b418a369930106e9452f19ad3cca71ab4037ccdb09265e82daf5ec35745be729be744d3f56603714db4d627de5424bf2c78e55aba3dd314fbfc3500ca72b5b9d40b4b9d51692b94cc5a45351ccd9a68cceb⟩
def b185:Cert (0x60200100010000000000000000000000,0x40100010424250840100400000000000000000):=⟨k 8 16 0x4adca0ef04d9abce336586d2e4b3288cc1452a329c965252332ce19ce566a97995af2dd9c64380a962ae32a7a03bcf25ad09e2d52f32f70202dda759122d2b3895ca207305c3e3752f3384de6d96d960f40a54a3070cd158091b2f5ee7c0d2685454c25194c1a335a77349b8abb094065384e170cd53c4401b4cb86ef4e36973d1b0df69845a79b70213c5510612d15729fa5068c39e283c0328fca22926165a578b778d462567084986df266412c92bccbb01994c2faf16e17dec4ada540ddf9630849c4dc2b24ac06a152edf29345185e95003866d9fe3664ac4536cad355ab452d0a39a366c516f42ac0c6a570594eb21b449e168cceb⟩
def b186:Cert (0x40200100012000000000000000000000,0x40100030424250840100400000000000000000):=⟨k 8 15 0x29962f7b0ee8aa7565c7a010a6a96cb4681be155039e270aa965aaaad8a7d94a305441b2dc2c46d531a02429554b2ed376a7c12451a2063ecd4e9210954a7e6c3dcf901bcd309411763668a259b253994f19ca8d2576ce07ee34ecc15d914d45523385a2813f0f994d198a82cf0a98d0165995a360875af09994223e6a950434010d6e17e316065e946654e158e34cc66b4ef96111ad322e7d2061e51c6d9a5ba238d49c22faff8a94af9446605d0c923402b05b518ecd52408ac6b0cc929d8d4a7f36561d95a21a026194d354d8dcadd6c1d645859276d9fc4e2cd3e233ca7b99a42d8c684c51c33⟩
def b187:Cert (0x40200100010000000000000000000000,0x40100030424250842100400000000000000000):=⟨k 7 15 0x6265baae53a2c389309566663da3c7b8904a0a558654e569d61c55862434f328c3a966561d818d12e080b5cc10b824cdc0f6a72b95d28d4321ad51449644d2bf4283af2b06b9ca221267cf33ea0ce28f9ca6f9c2d28bb7431e08a6e13aa2cd52f19e6546ab498947a01148a3649f21069b6c1a7234bf27008685405a94d876ad4c48f48ccc7735461cc8bb58680554f0cc48e3⟩
def b188:Cert (0x140200100500000000000000000000000,0x420040010000000000000000000000):=⟨k 7 13 0x74c70186c8561d2e0f002069923a80087fa706e41da87802278c36a1ea0801635d2e205f85069f0c342729562d21ee40241a2368bca61e01198dc4cd6e906127faba480bab2ceb⟩
def b189:Cert (0x140200100400000000000000000000000,0x420040110000000000000000000000):=⟨k 9 18 0x3527370e844325a634b0f8594d423e446c32dad547c1a85c516d8a0a605d845b743799054094a868b42bdd08f32b4c12230392a771cca699108213b82d1fc084242a149105a70335046b358e1142c0d6982c1c46d5c2c1e10a740d442d10bd252d478a883a2429c375a4f996252866a231ba5169030e70ad2960a87b5b2d5a4d7b35288a879920b6b0a43329b076a09b64cb99561b5698aa6db11c29628b8af0535478503a5b01c96e0a101585aeae88b853419b5613604d433a8b964c46ab04e0d0ecb2263b516814738a85686472eb47c5536216a58ed421aa9765e3a9c639a8f0a061340ae9e1081619f34876a03e7d345a7c4261a59cc589cc07e9b2a56ad382952e94c9ab1f29c52c3985650c4211e994ddae5345964fd203b2614703c0eed058f46aec8eb⟩
def b190:Cert (0x40040200100500000000000000000000000,0x100420040010000000000000000000000):=⟨k 7 15 0xb50598b4e0f904b972775c289fd4635c875a16eb438742b5c61c849013d59739f06c42fd37580a1fa5c90477e960b32586acdf19ed59fca22e6d76dac39f2479d4942564dd29c5075fa59b9ae138f6949c0e112a0eb03523ad3661b43baf1ab44d17841b419913⟩
def b191:Cert (0x40040200110400000000000000000000000,0x100420040110000000000000000000000):=⟨k 8 16 0x20d1db84a2b8b45272961b8ce4acb454151d7cadc5a5930e42808e15110a68f7920e72b658a478849464a512c52a169d935ac4688d562574113af4ba5f0234a6f86e5935194da044c26f91571c6666ab4ae4a59984fa9b9737ab0b7641c8548b34c605a6dcb26e305f0ea840386f8414a542e0425a764d168f76e0203b2ce82a59a23c11b85acb09644acaa723c12e81b7a503d9590aa59ce6c98475b0e442866dcf97886a9565870f20786684f6b⟩
def b192:Cert (0x1000040040200100400000000000000000000000,0x100420050110000000000000000000000):=⟨k 7 11 0x18c77767643825bad7af6b418e25a172af47626684730acd7b2b4e43665b4d9f5a0203b7f89dd8603a5f1e9b0e4754e30e39f2a91e99e713dcd08bc5a097e91a031a68569c01dd72a00b6d3238401984e1403911683344d9a33857260be68c71380c61dd053⟩
def b193:Cert (0x40050200100400000000000000000000000,0x1000000100420050110000000000000000000000):=⟨k 7 15 0x252e198f4c2720015b95bee3aaed70e4badd6ef723508205015f27ca1686742485a2d7a38019ab377a38226dcf56f800836f30e29599a1331a45d11e68565cc6b87a0570184d1c6eaa036b4ca13d38666cdc699f56f9111d5066764a5e2790f33571ad3⟩
def b194:Cert (0x40040200100400000000000000000000000,0x1000000110420050110000000000000000000000):=⟨k 8 15 0xab4d429e9e94b156cb01914d72b95e78cf132cda3488125e7e3a50e1d38d32792f3666ab4e9c9aad3ac2c369aa17ea0e673429d9a58c5e66af5d79b52c09b431979b866ab61a0ac4a866b4f138c422d2588b504ad61991b99d69ce568330ad3fb343992dc2855a0f259e31d60909e9c33d9a0cc29542eeb4968bcf6a15e093b25569856ab79848eb6aed31b7a806ad86053ba6e2560b878da0385bacb683029ad3acf85ae1582b500e99f17588f9265df3d58a47803a846858263659d9f6eb19388ec5e6e3578ac923733ad56f85a5df0af9366f95a6858962a27f5b0cea6e2574b5b8bc12c89d93⟩
def b195:Cert (0xc0200104400000000000000000000000,0x40100420040010000000000000000000000):=⟨k 7 11 0x894a2aa0091169fbbf33841e761dda1b30943daed3b4ac665a4abf56650d79bcdae66539b4cf2d5a2b561050011030e64a0352c3b1078cbe7eb363042d669b1008d61d0e46e13550bad698ad5e3e439bd3⟩
def b196:Cert (0x400040200104400000000000000000000000,0x40180420040010000000000000000000000):=⟨k 7 20 0x5aa373524c83c8d5831398a00ad8229b3c490d61f560082919a27a99ad36649ad7cbe73c1a04d5d3086a1d8584e60a832be8095943518aa10130e4d0cab2db434829d99e773d5f06fd233a628ed7e982370ab60338cb1fe93980fd2a935ae4c0760686b4186b499b0c09551815c73⟩
def b197:Cert (0x50200104400000000000000000000000,0x440180420040010000000000000000000000):=⟨k 6 11 0xa5801540afcdaa32db84037483029abbb82e04a6e76598d2a30aa5b407b5d2d0d4bb498d562160ab10a86f4fd214bb4a84217e9018a6eb05a1af3⟩
def b198:Cert (0x40200104400000000000000000000000,0x440190420040010000000000000000000000):=⟨k 8 17 0x8ca2e3524c95609507149d98edae26619d97260ed41049c7200da7bb6d814aa54b50cc040cf360dbe13527099295a7062061ced2c34aad9034480f6bb48500223d3c4e27126cc89ea6c10bac2b5245db90354b02003b2fd2ecbce100c46cd5d6153981a9695a648e8014a2a5202de932474162068a05808980460aeb31a61eb9e402ad518138d10a86fe4558a7c94b42c6b0502c002cfda5e071d82372b05e9d802cfda948734aed5abb0c02aac42cc3d3eced2f0983500abf54a53f2bd31e15003c8176aecd4ba1ee58ef4fb4196c02c696076e0d66b902b748308ea0d864a085aaa1ee49c8718775a2d42d4906180d10a52d19a9db65b5a0d2a001cd4a0623⟩
def b199:Cert (0x4000048200100400000000000000000000000,0x40100420044010000000000000000000000):=⟨k 7 10 0x7ad4bfd6a938672f96ab0f90f3120add6a93d72a8515498f3120a7ca6410f5dd6a8d16484b755af2b0e411a3bac52378a46f867295242756ab0ba3118a6d3081e09685f28f0c6a1096ea22954b518ab0d1f661b95743⟩
def b200:Cert (0x1000000048200100400000000000000000000000,0x4040100420044010000000000000000000000):=⟨k 6 13 0x6a140c9602cddc5df410969b9e656840f3b483431e3304ba5b00434e53a4e373c62e419c32cf46b94afbc29d9fa5d690fc5dee94e4510b61a15bd3⟩
def b201:Cert (0x4048200100400000000000000000000000,0x1004040100420044010000000000000000000000):=⟨k 6 13 0x4aa1f75a5caa7f561b5d974140a4bc985b54055d215a853526226b81bd45b744d675ae478b99aeeb4839d2c0d9a0e1b3eb75b144e1b28b09acdf8988d41c33⟩
def b202:Cert (0x48200100400000000000000000000000,0x1004044100420044010000000000000000000000):=⟨k 8 16 0x18d13dc02a1337251e74331b77d04ade68f7aca17d2caf70f35405205d257691192937a1ca68ea5f574acdcc1e4f6d860ccf12dcd0ec31e6dd2d2b61ba1d897ced0a1ad86e87650dc6b44b85645a119e6029f684c1db014ea4e1b2ea44e655fe5dbe83db62869210540848532adc08c27359a88fcbb1b895fe6cbd86c6610ab61ae75a1079d2b6f957849ae19ba718eaa5d5830d5496879a247924058dc194028ab0598259ae31394783347cba2599a853b30e703655d867eac36d10ab44ab325c20a40baf2c38896ee899674a7ccb6f9f44d2f19f2649e455b35b9c3344e120d3dc18a1c2b04ef2b547a36492e9689c2d0e39aceb⟩
def b203:Cert (0x2040200100c00000000000000000000000,0x40108420044010000000000000000000000):=⟨k 8 16 0x45a82575a1a980506d15dacd99e7001033a483028d814ed68b33ed3148eb4999d1ed5268c4f8dd69b345c9ad1599ed6a521b01700cf18d2d0898ad7ee42f8b901b5315ae426ea4d07595daddbe067b549c8348b5afa6166262978c56a940e8b519cd8bc2818835588d966aa4cf3033667b54901470a6c5145c53a5ba2d2c0d9b5f5464dbc531db19518335529a754c12c29dad8506cf145a73⟩
def b204:Cert (0x2040200100400000000000000000000000,0x40108420044810000000000000000000000):=⟨k 8 14 0x16a2ed02f76ae5e9f8f0022582456a76f42a855bc53e1c9b2f5011d353751a30c070cc12eb538f4d16a7654b35c9e02b85f25a0da4474e4c56b9730c94e2d6d4dd586039af92349608d1a3d395f29e72b63b5f0c0369101e03d160c73903c878d0d5c1f261b8c46929b3ab9a0da0c6ac16cbc4e8d6b2260806aeca07c1b44080c68a37262b529c0ad53c516bafe98d87a920e0c60c156f12e060da896eb14b25a34db3d6814c17103d480d86736053e99b45a08f41e5dd1d554298061b93b5201358202014d546bbf08f03c18f355bb580480f564e7401ec3038c1516aef4835e825948320c00b31e2058755af473991863ce862356f70235c5831b1d57cf03b0726bb5c397750610318978eeb⟩
def b205:Cert (0x60200180400000000000000000000000,0x42108420044010000000000000000000000):=⟨k 7 14 0xd4b9ca9d695e9953258610f14b94873a1aafd2979c2834603cd1a3c2af0969aa554189c7a1516dfbcc7e354a053b56aaf42a618d116e8f08ebf4aa853126ce88d283f1e27cfa0469d61614faf720c71407943746f42a6188df22adcfd634d2b⟩
def b206:Cert (0x41200180400000000000000000000000,0x42128420044010000000000000000000000):=⟨k 7 14 0x2ad550a3031dabe5798731fa60cab5f88f95af4302f421791a43998f2b9db8814e48e4cc79c281e34a1a92198d2b29a4de146bc878ac5e6695ef34e37c83998cab0559c95278cf24894798d0c053450f1021a18d095bd3⟩
def b207:Cert (0x40200180440000000000000000000000,0x42129420044010000000000000000000000):=⟨k 7 14 0x1568f72dabdd473976729526fb5d9432b75b9463bced2d2534330a5aa83286d4b311e78c857278bb731a568933aad30ecceb55aa49475ab508c625b290da94cd38e1482b179ae54bc8c65584d71408a72a473fd6eb546a95085f85ca914b96cb21bd3⟩
def b208:Cert (0x40200180400000000000000000000000,0x42129420044050000000000000000000000):=⟨k 8 20 0x15b978ad8c91107a31a567b7c88190ab09b0a40c895bd39cf9250ad1ac52b4dc6ea75aad548d0f6a96892de99ed9ca96892fcb6bbcb70393f959a1eb951d4f3f4a07610f4873d188712bb25a15297a50133f21e67c21a4702b551e8b9b2952d76cd6bb5878951fd6e35da47406c51a1d54131e6a529759763d3fade6bd0eb31d0d72eb5c7a7358e62454c7dcf5fb54514221a6a5f8c3c2c76b9f6b4e60abc70a0be279b91ce535ce94544cd925346998d47caa43de387460ab5261464381b4da3e66c579c03cb6b5789a2f19a5c3f775f2303583037272698fdef9e4f1f2569babd0c3932b518a5465091b3cce51d5cd2ac1ca5659290e9e990d0b⟩
def b209:Cert (0xc0200100600000000000000000000000,0x421084200c4010000000000000000000000):=⟨k 6 10 0xdcdaad70ac56a9f995a67414c569cdc22d35204980e67503e534930ce696a804c6663c5a60a1cc8998df23dbe43ce4843486817f4c3c8c743⟩
def b210:Cert (0x840200100600000000000000000000000,0x421884200c4010000000000000000000000):=⟨k 6 11 0x10a47051e38f29eb4a7245c00f1e924d120349e8c6ab5c2b0382352b7660be1e8e6bb379a1480635a6b3513e774b5be5993⟩
def b211:Cert (0x40200100600000000000000000000000,0x429884200c4010000000000000000000000):=⟨k 8 16 0x2a53814e7662ed31b56341a34e48c68d08b8330023418ebe5e966acddc6d3d004ad060708b80ba6834078f14be86bd7de7b548039acf2142672e500d883cdd4181455fae5215ba80e865365967af3aac81c262ad52644cc605fe4d4c7035aa8ea41a30f4e53e5243157dafc078f0c50dc689d201f9de68900633ac36f9509239e13e2494199fa479c0df1633592b0630095b53751e6d3d0025eea1c0625fa594d52031c50e55211300ea1c819d1a88d4ace9eb4b31b0eb28b9d49ca59489e9037bc91219a4e315b44599a94964a4434af17a9206d6a924dee352327f973a3e5983acf9bcdf3d48c653d0d2a2380cb50a060d029ba80d2b521d2e746a57a5b93⟩
def b212:Cert (0x800040200100400000100000000000000000,0x421084200c4210000000000000000000000):=⟨k 7 13 0x5346bc84a142a6b55360b1a87403452f520d1d0905339b2b638592da90384a2b53d2d5518c403fc6893e86437c357deb9ea21be4066a345e915c186cd168b99b60684f0a685c65121401a495a23c425a74a014994dd3d08eb39be232032212f12b9f2d12e3450ba1b0c17ebc21281a713e312d16f81acd3e04fa085a39c6388d9678e150b3aeeb⟩
def b213:Cert (0x800040200100400800000000000000000000,0x421084200c4210000100000000000000000):=⟨k 7 13 0x2e44b32557c75aa3167ae656985311a37894aad30ac79c285f0a14c022a4f36b50771ace6bb1699ed0e7573594df053598c34bca6805267b7881c12c8990d0af7ca22199be7d6a1d4688988d4c02afd3d6eac3a1ba428a199e3286fa0abe1e804e686a4f06f9d98a4ca0a7d30be09673676a928c84ab56b4f1fa6014a2be2a8de01871284533ad0b⟩
def b214:Cert (0x800040200100400000000000000000000000,0x421084200c4210800100000000000000000):=⟨k 8 15 0x1069500766812fbcf374f79f354bd58c4dd7e379be4621b312141492c0586a6a90189badc9fa46814a235b440cdd70f1a3ad06714d875960848b24f42542e9d6d042d99a2bd464f691361c244fa001e9a90b5a72ab4523272b63a361a9d654bd042cd9bafd512a5ebfc94d2276341b25be41975bad1256fe4fa22624ea8b42fc769f3ba729f3f5a174a01a98d66a35cdf411ee804ae9e568f1a6c3f1eb53407e10b81a26eb292f448d68a1407a293726a3⟩
def b215:Cert (0x40200100400000000000000000000000,0x8421084200c4210000000000000000000000):=⟨k 8 13 0x2e769c1aad1598f0c69de7b548f4dc353756ae3c618ad7a68d622b10f6662356b8f312e55d598c3c4b37f1a567b697cbc156e026bd297990a262567cd76a9070292f2679213cd0a0eef4eada12cf2978940d6b85cc88df2dd9f27b2b4fc8c9a369f1a5799d1e06b29bb4f4526e4f94f824ea4c5a7a152cd5a01c3314aa583d7662567c055ae6bf5320ad0e2d04b1e70a97a90684689644c26c93d71e357607ca194da0537c0d6bb54a8153e5698968ab048eb42c0b⟩
def b216:Cert (0x50200104000010000000000000000000,0x420040410000000000000000000000):=⟨k 6 13 0x8a8087ad914d167d951a05572640060baf91891c112d0c87d6a37d6466344fa195e8da06342d16b803d8204575aa483640887d2a70b466534598576941628b⟩
def b217:Cert (0x50200104002000000000000000000000,0x420040410010000000000000000000):=⟨k 8 17 0xd6065191c85422be48d467d6ca4315607c02fa6512e05f4c0698282a339a130a9900a649d4653095c8f41a8e7a902e631726211031f663bd308b91a8781656536388298c351aa4f854218a174afc70ea7c7e10d86ab56861c9a7321b02f8f480c1518390f8044ae5cf86ac33502dc66424e710b0581f116a16430afb2c108162b99e42b2c15f9caa1303e20c6b322129c9833⟩
def b218:Cert (0x50200104000000000000000000000000,0x420040412010000000000000000000):=⟨k 8 16 0x6aad14b294eea15d0d22dcb8626c7c2fb304e2e829925cb9bf588c32183079e468604b653e68305c081a822045633c90d51a168a41c1a9724150901789f372425462e17e521664d56a9cdfae950bcce64355fbb130ac18c7d5200c21ae018c341bed621105ff405d876609511790c7dc91eeac3faf9a7c7e10ca814f1750aefc22c52c721071a66b646e545362117d785e2712e37550bc866aa0c91aa41b91302ed4821783353ee618e4086ad3e942ac8ee88805ccdfa6205e0ac451a166a40fbe002c489e1761eb⟩
def b219:Cert (0x40200504002000000000000000000000,0x10420040410000000000000000000000):=⟨k 8 15 0x1ade6ec4048d5f391bf5d899a41f9ee469c8d7e0d5f0a9a27d51bf331a581560fccf999a66a38529c56d4a31b2981278b2bf3c1a8d4a3e7795e1f1c2d69ccd64ef4e510b4f4a01cc13e607238c127c327d921b566fd2a62a831f2d03e68b56bb5a44694a7e635d93143126bb6db9bf519d061857cb40ce2ac1c653528f9ce56be96b5f952c1c0c16a460ce66fd052809a0c6ac0b⟩
def b220:Cert (0x40200504020000000000000000000000,0x10420040412000000000000000000000):=⟨k 5 7 0x72b10814d9afae5412e1870304c0138925113d2⟩
def b221:Cert (0x40200504000000000000000000000000,0x10420040432000000000000000000000):=⟨k 8 16 0x6abf01844fad2fcbf01845a8d22fb923ca8c48e81afd7a424d46a5483523f4b65faf0643706e7eb7ac1a9b9cda88bf2fc627f5b931f4c5ff3f445b933e4120dd222823e0b3c0f443ccc154d652a707755a7211334d04ad2d46ea44d27e3920886f9621110fad06ea545c11a5c118a4b825a512b312a87ca0cb2c86bf733f72c45190954a623f706723757e767997ce86bf0c8a9baf333ba8f94699ad11688b99a44e1f8c4cdfafc621b721c0c76e2ad24453acd037dee4f845c718843419fd74b643d4729691dc40d680bdfe5ca4a6c738023dc9f01825ea983e03395c7430ad878aa28a86c5076916c4e59be814d4aa123b67ab6c8e66fda3c8ed5856798a1be8e04d6adf243c48bfafd6f25c0e08c46c8a1eaa576444c0b⟩
def b222:Cert (0x400040200114000000000000000000000000,0x10420440410000000000000000000000):=⟨k 8 19 0x868d72490c8a54a9f582e0d24f9119917435a8c2c113d5f31a7d02936627a975cee07f2155f309a1c621539a665a20bf5341a1915189926d9ccd0a4d722f0b4501042259aed24103d2118f537ccef9590d21a8ccb350d9a6c385a2a15c01923322d460a4a34c12e4f273013ccce6c421e26f989f59242ba0b045d4dca4738c351a7305422034b14b4a990db025d66c211564350f89167188c342519b3aca02dac3aca03dac35190d639b31a58d490d61e171cf0699f848b7c84399a235c792a97c32d1690d03ad0f2104e7d603753e2d3900ef48442328351a241eac20426e62a84558225b56aa095087745a24b13e99c32cd87c7afa54a0c944bc5c221cd864962272d86c6a42c2b⟩
def b223:Cert (0x2040200114000000000000000000000000,0x400010420440410000000000000000000000):=⟨k 7 15 0x14ad4722d3856e94b3703910a95c83cdc18e52e0c50df20252b5b886f65642e74ac055469530d0a19da5c885c436f64e947802cbdac550980139c8aa139079b5a960b61bed2ab07263836a41215f6c16d87ea70ad020f31da44ecb735f2ede8b93e57218ef215b4b5811171873⟩
def b224:Cert (0xc0200114000000000000000000000000,0x402010420440410000000000000000000000):=⟨k 7 14 0x1690161e8c25ee3428c156b58aa29552d563a2d1689e552d094c13c12982d874b4b0585669821a6eac0f331c8f76d8ca1ef415944f293ad182e6295aca30f467d0da0fc36fb94e634618ed4e3558c86b56178a54c26a4e00e86b10db8561ce53401fa7a32c295951d670bf4d8c11a6aa0311b040ad4b⟩
def b225:Cert (0x80040200114000000000000000000000000,0x402090420440410000000000000000000000):=⟨k 8 18 0xad31a3cb26634f8b557bbdb3592e00195cb226a36099871c3e487044b60c8835166e5845b15b0489a3ddb8442a8a77364862098691005977952d06c714006a0ab22e7b48c8efb79b6692c5282157d3047bb700112733597010e729a9c02475cfcbd4dd5840a951a45c8b8e0d1d608dfec485a45a8d94ab2a30df24443c60a8bb7339a42c61351537186d739af16a966ab1c2a2a056a9a2e0971049ac9240c986f99661403867a90a6a4cb24c16161574834867920833ca8d4e603b666a419bce74b5531a3f4545ae0954c954067cdeb⟩
def b226:Cert (0x40200114000000000000000000000000,0x482090420440410000000000000000000000):=⟨k 7 15 0x1190ee8e5173948091d2a0b001c6a48a010948ab31a47ba8240f56108052c118c103b97b18a14a10bc5c1c138c568070a5a3058315405216558d7d9426a60156a01079ab20838e7a559b8039e57f9701ca2654a50b5630d63e07a4282dc6e5353305cc547b9e47bc179b47b98c55590461b9c8d32dc59a85814600d353879a97c9a582c14f995743⟩
def b227:Cert (0x40200104000010000000000000000000,0x10420450410000000000000000000000):=⟨k 8 16 0x1aaf403d98b4bb4c67c2a03f7906ca87043e8c00ef367aed7ad1510cca80b54e17e932fbd76d92a4c9c964e21980d16980390d2bc1a8d90790055e2d5cf88e160e0a866b213685775a954f978b6cc0695993b52ac0f5757915866032520f41588e96c680eeab38285d18d42fb36425faa268403867636bb85625ba5eac1014cdf2c42f944b0aebc50212210900ed4a8d474a164a8425d2cb30ac6b452080082aea8186a467ca48cc30540f37214342d570884e6af433936535c65c48fb2aa6370428603c52db40a8032a21f5aab2fd6aa5465a23422c2f4be49032de634303953151952178307f3835a2ce9f324a842c5468ab7af572b55586303eafd78a828270ce85828562ebc481c090903d7d05625ad3⟩
def b228:Cert (0x40200104000000000000000000000000,0x10420450410010000000000000000000):=⟨k 8 15 0x26f8891449e2540160905085e0dfa4ee234cb2602a148f54990cf5682c8e185b50b265b312ed4a848f26485e20dd3685673539926e884246580c94abda4a845954cd462a429831529ce57e8cb0a01c5332629127d212a75265ea833018ed02d12a4a951508b0a78a47e163b448542400192187a9704350bd2d502422399300666cfc80c2d96f86cd506614f10a304e76cf060d308af98a8c600cf1748a8d9e16e7e84f01992a65415bd76a54d572660d3278da4cc4b95bbe827028a99502dc9235492d97202b3260b634807d028332ce82c8d47f9b20591856f5c73⟩
def b229:Cert (0x40040200500100000000000000000000000,0x420044410000000000000000000000):=⟨k 7 17 0x5e8e34e90847b1c0ac3d2e7c6994add5abd676ac093600876b0c8bce6072780a67348994867540d4e91980d334356c11d7a5c25c8f56069e116917a4b4e19469e039fe569c00c46b570345a47bd00c1e78ad0c491923⟩
def b230:Cert (0x40040200500040000000000000000000000,0x420044510000000000000000000000):=⟨k 7 13 0x65b8a9c5a408668982430ebb0eaedb0dd5e2677a6135db0cd4996d467e4c055b7c0dba9866297d5a64824add4466cc26c14010a4b6d8af5331ce8b47b993e22d3b270a247c92c706e4440b1546e4208637cb3261345b82f9a2e723dd70604c3b2c76c521480032156d34d97cca69959395f2009cee6b0b2d799a704e5c8cc4134e56d9c6d5e723⟩
def b231:Cert (0x40040200500000000000000000000000000,0x420044550000000000000000000000):=⟨k 8 14 0x72d2200b09dd1402335222a001e7928974247537ebc270a8b4e1ab46196d2da6301c0f182b5fbd8603974bf36596d02f1ad2c66afc24982003d2052268320ef701542d381b566ddd58a7396e390836690020e97992f8fa0084da6eac120dc96cc122e8c5a73936ec51b9db266f8dbe59751ad3819964350e67eb7c56a2268cd2ac80f92d466f8ac16b710aa7752045418664f463d28529c9fe7526301c0cd9c2d02a5129a020842605d31db07914146c30204983e29d8e4209d6b54802deb2dbf5d9589a87a2db742269bf451c0c070813062ef4d400d2e5c09a845f829a2594d2281d8c2b⟩
def b232:Cert (0x40200580040000000000000000000000,0x40000420044410000000000000000000000):=⟨k 8 16 0x7268f2704a8ebb56095881dafc03916e40fb922d46e9e6113f3c6c119aed23c6b28ce08d0f04a476a45c5ccfa43c5a622d47821e8acd89ae55894542280d6530d554b134b22c52943ce1493a07845b280cc7e5fe606ab281d621492b92f4e0be52a5a651f755f5724735ccd3919240938f4e123ca0fb539953d63bd10166321e2d26a6bf0cf1166c01f28d42943cfd6ca198ed1a9ae8485a2802ea6d111505a54d22a4cd744fcfc6e9f3ca7401116a1874b5fb8114d7e273b590a4c86e3⟩
def b233:Cert (0x40200580000000000000000000000000,0x40000420044450000000000000000000000):=⟨k 8 18 0x399d2f73cc920648f73278a71e26445fca44febc79991cab49044d95f927e59391341c93d6ab57d643852a5f1890b7c2a025495a592f806151c9238aca6f8f5f024f5529420f9748a9eb922270a25feb32e93235265a83626d9ae9c1a1b0a8fc7a39119a2d1a3f314a9873654ee4ad5a8a1a3432ccfa6cdc6497e10f069112e65aa6ea94fcdd4cf7e2f2671e695e5c721070a6c3ee547e12a836696f583301e255647aa0dfeb7e111ef95bec06e45c598ed73b2b890f40cc06059ae3f58d0cc6f4b572627ebc418fce46ab9c727371a3f007aa0dcd80771b0d76a5e756a7c5e3d0d698dc50c14881ba30cebc7a32bf0799ad33bd286eb476cd741c6038cbd1c5e7cfa055e2d9e95e29d7a59a5c072cbf89c268b50627eb60046504e47a3⟩
def b234:Cert (0x48200500040000000000000000000000,0x400004200c4410000000000000000000000):=⟨k 7 12 0x18d4aa035d921aed5af1aed3ae5a0635a8571a0f32e045e4a8449158e0c1d6e4d97cfeb7cf04405b28572b412869da8d08bc4dea5ae41714179aad52ccb12629a2e2912c6bd6a7491c104ae4b21a4781136ccc53a3c86811ac535ccd722feb50c3⟩
def b235:Cert (0x48200500000000000000000000000000,0x400004200c4450000000000000000000000):=⟨k 8 14 0xe57ee0b8f1eb7852a40f974b24f81a50c1148a4eb9ca57a5d055faa005bd70ba5caa7de539f583432da6aa5e96a451f28343e57a696d5f299c1f2fc6b75cd024a57a5996089024c1d111532490d9588b94a2a665825c78e0683e52ae097034f1a1cd40b126b794d00adb3997af9507a58b321a67c299ea36a657aa1f5926e897b1228d35fb9aa57332a196ebcdca8d5c2d04ae5f9f30a883ccbf39854facc9470375b3e88cbe81714321ad405e2dd385c077839d2e68714f154615b0d94a83432359e33068e173a5ad78e57c017f97266b00f8b4297a251d696f5e2a5e34243492d971f044d50395f0d495acd87a3⟩
def b236:Cert (0x2040200500000000000000000000000000,0x400084200c4410000000000000000000000):=⟨k 8 18 0x39b61e8941803c1b3c7042856d50d4140283d6f92210d0a6ca440e352d02b016375750e312c68a037a39a64d2b11ae0e69935ac0b29b02ce81e84b5da734921590dce0d3250198d11a033a0434a83455ab4b18f3250ee0c5aef30156c614329ffa2a04480cc779f2d54df17e32414371a0d06e343c44ce1ca1b802c49ea75214c17cb8d6906eaea14c864a0b8a014c0b44951f87340b44ad603d4805a440bd1b5341b34141400c4200cd0056a471e789d06b880150cce735e99281586535ca00849a0d259ad2b6a38c943b9179ad01480b5b0db280d8a114ce4be595079b05516586053416cb1e615ca46bacdca518502d402ca8c029e2e89c9d797043222e80e68a2366ac986e381b93⟩
def b237:Cert (0x4000000040200500000800000000000000000000,0x420084200c4410000000000000000000000):=⟨k 7 13 0xcb4886bac0a110cb65a734cb3afd5e8e0eb69de52f707564ef297d0bc9d7659e5c0b088a4c11bcc8291e19219bad3251339ac0cac900304b753ac150f643543b1a17830c916852b215f735cfd050305864dcc95c96cd2b91d648bc6e7ea399b138e196a50d38be457a32db17a89ca90d9d642bd5d541bd033d003⟩
def b238:Cert (0x40200500000800000000000000000000,0x40000420084200c4410000000000000000000000):=⟨k 8 15 0xd5acb0f0ccd2fe55ac4976ab394ea8707895ab04a868b07182eaa8c16c0562cd1492205356aa03ec871825e7424c4cd458097ad800067aab4a0ac3a00948b52849820f95a98802c7c97acc9a2b04bf96c206064c038e49be50e2c61e0df52758eb52a47499ada9eb224da3599f7c3d2e54906a0d803f522b0f40115eb89b13bcd77a21e48825a28f27f492ca8895a0dead54eb0e6635449c6fd57af88790a32bd7d7c4a26b43a3ca6db0c08985286fd6a97ad2b7cd652b1aa190f942b88d4bc2be272cd7394bc89c2893445f795e59053050ac050dc663⟩
def b239:Cert (0xc0200500200000000000000000000000,0x420084200c4410800000000000000000000):=⟨k 6 11 0xa6c965110a69116b89be5c489a44d523ccc6f4348f3eb43f0c9091e29e09c8e1361f8b40ad796640a60d0e93f4fc93ea583f017eba1833⟩
def b240:Cert (0x40200500200000000000000000000000,0x420884200c4410800000000000000000000):=⟨k 8 15 0x34199a46374a498998d31ba5a355912590dc699d9924f2f53241cd526bf2a3324869aa75a5833bcf579412afa3492de7247190d520e0d3c0011be5436818c171a8cd254a1a6334a966588d70d596d1af399f739e5e006d40cc49fe68291abd335561d789528942c0f12b55e6e37d8c1b240041f3634adb2954331f2cd4a52f9266994a5740c6e36a6e3712273f97ab895029e9257cacb35e7b8c06737cfa24e4392310a695ae648e1280663727890e20d900de36f50f039a568ac5f78a922deb120381ac9b19178fcb85320ee734c878b4e42b0c99a7cfbddc6b5bac24a8cdf15aac6f489a01c695ba81dc9aa7cf9c7a220109b0c4eb200e88819b2837f2a1d4d03a53280a1b8cc689891295a68e80ee0c4adc2d6c3⟩
def b241:Cert (0x800040200500000000000000000000000000,0x420084200c4610800000000000000000000):=⟨k 8 16 0x15b548a9c5069ae41666b25aa588f5827cf1a33f1689c3562c948976384fdef906393d190d7025c86fd3892c29e294d12f002b8a45a0cf4050586c01d8d3ad16350824741cd968035a14e09b1172a4a0e36481c19b0d1690d6190dd681e5eb81b9444a97acd34370c384d0218b195c307202fd4968b48614e14282c7a85a340a81e2428686cc0669f3d51c835f40e3835c4396f9e1c20cce13ac220f04bb1a8d54838548072fa321a6b482d00fd6a69d00c68e4c48299cd166cb4195c053f1a44cae4dd607e00624d958b953e8805704e8e4bfcc09ca92126b45ad41e7e7a2488c5c7944f154b1354f8c0256c9bcb8fc3506b949104bb1a73⟩
def b242:Cert (0x40200500000000000000000000000000,0x8420084200c4610800000000000000000000):=⟨k 6 12 0x8b42ba2d01eaa51f7e51e6e45a45a94e321ae45a7043569c995fd0536182403d6eac463c968b56878f5aacc5a70e41e2570a037572e3c3262563⟩
def b243:Cert (0x50200100042000000000000000000000,0x420444410000000000000000000000):=⟨k 7 18 0x28d4a21cc127d78610ac1c7a951f46c1af0d461a0189c20632db89d0fc6045953554e103da40a847a82e67cdb31b7c73373aa4885840f9ba9f1f9e24a9e0c86930872b8df9cae099497e10cf9a8d06e4c3e15341c65ab9f052a520e92a80d65115d150f85c067cab5ec906567069c72ad43e19351a4be0c64cc0b⟩
def b244:Cert (0x50200180040000000000000000000000,0x420444412000000000000000000000):=⟨k 8 16 0x7a7c0121102bc52758a55924f22e669203c4af94a881f702e52a92e16241790308633ce15e78833c8a98f384b99485ed703484f3102f94aa4b34a1653612358f391aa4790ac2f9f46f888780cd57c7d71314917dfc41e796aa83c58e548d7948596d9a1708ba8e4fd170ab55c3c687990cc7c98c86d8caf3d1d4e1271354dab0126ab546ab4ab86703579236514fde04424b9cad00ffa4229a4331b2fd28200c618f371e389531ee0aa4c45c90c0b54811092d5245292198e14819d0b51a3c71bd3⟩
def b245:Cert (0x50200110040000000000000000000000,0x4204c4412000000000000000000000):=⟨k 7 13 0xc912e7b5864086b1c82736570c192c086a333b24f6a56aba1a9891d5478c48b992615ce24cc6f248e636a6134f98225a0d164b9335a5291a983ad1448c3c38c92256792c2f0d358642f28720c1472385b6f0a6ce17465ce0b05dbc780a4c20637023⟩
def b246:Cert (0x50200100040000000000000000000000,0x4204d4412000000000000000000000):=⟨k 8 16 0x265896704988359acccf68160897f2718309225759024aa933061031a6189b0ef317a16bb6c1710085ce501e804b21a0790548120cf990db38d1567f09016293e705f64bb8831b408416c315ae04e82290b326d9b1ab7ea9559d14aa1eea24cc8c912b1f53a53a3054eaf4dd449c5382e967861b2e31184d42eaf354be4d1559d952da2c1989226d402c92490ad76c5239d4dfa15084574449122203341aed83c472c87a38e669966ee0f845bac87a41e20eb7da0df142d06fd58d944998f11045d86a3d5b2183e3806267c8c884c1c030d99a59bda98dc2d305c21341a247a18348977190b66fb541b01885a32e7e3⟩
def b247:Cert (0x50200100000004000000000000000000,0x420444450000000000000000000000):=⟨k 8 16 0x57c31e1374f9ba02ed42b41a14c31670b84af3b56041ad4fcd56688987f5539104bc7f5f2fd117f3814268e25caa97159acaa8d227e36a0ad0649c1ac41af38edfabe6560d08d405b2dc1a44f1b510d06a1fced415c28528c94a8846a61a16a9428e6afdeaa9cc020b885c295f5ed844fc6842da5c6ad5703511722ee906a1ee9f5e7224e5d457a3059503d88c2d5461598d913407fd69912baf17c95e240585303ca8d0b7ac179bcf1f8b95233e52b049c6d6e4ac0b7236d561f385914149838f1500ab1c85cda6a811e03533892b0f883e4a1cd8547c02d0b1dac0d728e836cd6a4c107494e645a3e556503ee84792e652051f57405bd603⟩
def b248:Cert (0x50200100000000040000000000000000,0x420444450004000000000000000000):=⟨k 8 17 0x56d5f8a360807f513222298570b20a8cc3e1851bd6fb44888692a83c419334c1e2577a664860b93491913cea341a45c28941e20c170d8d5dacd05ea088f5d8fa69ed9ad4e6aa78ad5646493e3dfe37c7140a24d585683a9b344e3f37254c76c574e056c34d54b75304c9134d4679212aa5bed2a30dd76bc2b073ea9f36e62b4c296a341a65bbcd14893e0890a55bedf0c412cd9bedf675726d07a08a114576381c2d52d565b65b22136c56a941cd6af246448a66b7af9aebc44852968451c2d36173c2f538423b24592b8c173844a345a432dac72185d34b847a8e0bfa2a7b2437add547d20a0e44c1a135488d58aa11a94457a3⟩
def b249:Cert (0x50200100000000400000000000000000,0x420444450004040000000000000000):=⟨k 8 16 0xf9b380c2dcc901227cd0688f22b8b32dba346c615c7446f11da70c167022b9ad360ed0ae066d36290b3440b4704f330487214a02c357034273351e5d216f092850325428181950ff505ef219a371fbcc0da6a504f3369b45808561b758242d1a8f6b29acca1c92a5a26686cca268b85a07bd2a01668a1e244d93033183e980b4521e6cc3e689af32b4538b3095607a0eb64e1c0a4beacf24923d2b8210415b548d3e2138e6e75944414a341e214134828daac6ea7c4380f150ea7cf3b520c880427062cc548809f3058b112d4c19484a3d1b73⟩
def b250:Cert (0x50200100004000000000000000000000,0x420444450004440000000000000000):=⟨k 8 15 0x5cd75321003fd1107685702d519aa404702a02314689120117e09ed60a80964a87d64aa02b04405631d687b34eb223226deca8d4906037cbd192682089ae54a4281551b5c0e29c24d6a9e6b71a446b8c319d12a89ac06cacb14dd4e8c28e07d5a2488ab0700440a6aee6891029192534d52420e14894676cf03aa20fd5dcd53c1dd47844d69a3d5a3650391028d9973⟩
def b251:Cert (0x40050200100000000000000000000000000,0x420444454004440000000000000000):=⟨k 7 15 0x23681c1406c7201e32f5f8862174bcacddebbadd4c10225a2158ec913d644d16d29b741b3095c8cc6e72385a6c5a210a680c2b052ceb1c28e8c75773d485151f8c7d4852518122a20deb7234019b3751e597c22d3818abd20d4291e3f9a408b426ab57a3⟩
def b252:Cert (0x50200100000000000000000000000000,0x40000420444454004440000000000000000):=⟨k 8 18 0x2fcd02e65642b45f666ce2685773059a63b668847a68bdcda1d6a50364f4078445a68a8574016859d9194d523a8185324d6c8e85d7650e035ce5216150350906881fb3457a600a85c9e32750cc1519d2bde002bccc0e29b73acb009a44d5e058f4c2c1137c913d264c58da6b0feb05bac2682d5bd03e36085a2d05366443b7d982c530592eb4e97d8f48362998c06493e18427bc9580ed28c67b166722b80c2ba561cae0dba9413e543ef33cc510f6023ec894a5868b40724ef343883c36ea53b56998e074360ef40be3226ad1ed76ba26f31ab43bcc2ed3135b042c76b040e45cc335db3580ef3f4c2eb44ce899c47291a6603bccab5a11305818d30832a685c913021c0fab⟩
def b253:Cert (0x400040200110040000000000000000000000,0x10420444410000000000000000000000):=⟨k 8 14 0x7521248fd30048b9214b8c860dd48847a92a10b1b351cc932a54fac00d0861341a3e7b8229ae4935c448cf14390d461022e3990d40442971838ac09924d7112378e3aa0223665ce6695083ba91adfb18b993a9f8d2cdf6d8aea68d0a86cc931535c9319d225c6182e3688bf4e568cd46b1f49c841d31e1f1cca3bd4eda419c733666f966bb8ca3359a7c662d1939a6a3151500e385bf78d228c7bcc8e28d89ea6288919ea7534cccf670c9acd72151133edb189a530c422d553190d2a78321a73⟩
def b254:Cert (0x2040200110040000000000000000000000,0x400010420444410000000000000000000000):=⟨k 7 13 0x5b38d1c92b4099cacf0492b638ca9dc9ed7cb04c71260720f3d4e5397b02a3ccd478c32004e144bb0c583530535c43068a863aaf8dc9b8e76ced9aecad3d59d57f6c854244445720f38276fd1e1104b898af8615f888e30572133e563a2d4f010cc64903cedeab2476bf190e57055b4c3c4c6d92a1e1248e039ad6b⟩
def b255:Cert (0xc0200110040000000000000000000000,0x402010420444410000000000000000000000):=⟨k 5 8 0xad5ca7333c2514c794748304c8305cc9263060b2786025ccea0b⟩
def b256:Cert (0x10040200110040000000000000000000000,0x402090420444410000000000000000000000):=⟨k 7 14 0x1337450dd3893eb15d04385ce4d0a9fa8d399bf45401a2e82a6a40582a233549add1802a4d322e16a0db2c982d9204d0456cacb54bef1a1579946153652a00e29ea7e8a84312a00d3998de5d2dc188aee27026c167786791477c68c9a7437291ba722b46a4a3⟩
def b257:Cert (0x42200110040000000000000000000000,0x412090420444410000000000000000000000):=⟨k 6 10 0x4975ca726d492922084c9caa138464a088838f078914d4949c93672ac932495c26c38e0b24a1c838453ba87266920e3062993c1663⟩
def b258:Cert (0x40200110040000000000000000000000,0x412092420444410000000000000000000000):=⟨k 8 15 0x152bd668af96e315ab5a2d17006348bc0e0b9baef775c1a36289badd58f2cc6a372b94e1cc6ab0b9ad0254b902a55a29714a441664e53a55b65bc94d38e52e76198dd22632b8c49c6d151ef2370d4c26e1ca9c1f344f8434838448bcb619a5c10c19ed15ba3cb7024c148824f198c9669c3acdea5c6d2e729124a6af7292a1050c39498e46e36593455c17438cb1dc8540049f1a3f37ebfcf8d951467e454cb6b972a10f06cbf434620021a563f3608885128f1e254d07891116e8888456492114822283c08904e6eb95744147e5ba90439128f198db25451e54b7ca6b0daa14b6ca886649218bf3cf15a3b4b0210c5189247059a7c54e92c2f035336de06f8eb9c2f5764d923cf3fc5964b809479c9414b78665cd2b⟩
def b259:Cert (0x40040200110004000000000000000000000,0x10420444450000000000000000000000):=⟨k 7 14 0x4aa55b0430d8660b30eb9cf0d75325b3866634ebcadce6c844b9b65643a12ee6636123c318782a1891d37335107409da12ed9d96e163844cb8300d565fd1f26194128ea769d133b98a4491c016ce76aaa30ebd1f56d921a02d9e02a38d52574ee6d911808967306e9e3008f7183571c5182e1cbf805a9b022e723df4ffc8f009ced71ce70863c1ad3⟩
def b260:Cert (0x40200110004000000400000000000000,0x40010420444450000000000000000000000):=⟨k 8 17 0x6a948415a25a2d52ce81448e4cee34024b92f58a4a81c70c400f44c22cc7099531f2985629c48245475ea9d2918cc9812c1922afeb558e15116ab7414a97d6a946603ccd1e8c2a66b5c6706bb57d311f6916d9127e6c3c1baa1714ad1930dbb41b4c7436c9d604e86f90a8258b292a2a097d783e51292d72940a5151d0976361a55477074946afc12d873368e34249424c15a905424f5c162356f3074a40459b8106b0dc775855a92961f566b5c02b90c9ed623⟩
def b261:Cert (0x4000040200110004000000000000000000000,0x40010420444450000000400000000000000):=⟨k 7 11 0x89b440a438608c4868b22fe69108d62001218ec0137c953ef7da5421b0328db05d4ba80813a2f067928c2a54cefe00753ccc734602459b82ba305c9a3ab52f662a01a893d4e388c5a6a3⟩
def b262:Cert (0x40200110004000040000000000000000,0x4040010420444450000000400000000000000):=⟨k 7 13 0x50d625d09b52d8e673c75324b509b664eb3344ef904c8b0da671e2d3811924888325489b6b9ea52827835ca948eda2a59b28c458a99051464667304c83a425f65216cc4e3899c06421e3398946d18cb52969d4f875a9313ccc73ead471359275b2646d91bcc822c073d5f5b1475b7305f045a561496840a9d6c91e093018c26d80e7d5813⟩
def b263:Cert (0x40200110004000000000000000000000,0x4040010420444450000040400000000000000):=⟨k 8 15 0x3b6ea7c31229a9810c1acdc0c0d2d4778d0930260b403578ce290ab933bf8ea6a36582c10b07e0158afa9c2c9425f6ee6d924b3698d69c33131a20a460c11d6b952d468b48ed432617370704ea67b2f898918275a94128db9c271c1dd3070244219069b2ac3ac09fb3acc960d22c9802d94c8e7b1b22a248af18e73345487ecfa9c2d1502456d57c621962b1c152a6c4be3523324e9919735c41855c99dc0753eda478e7b9e6671188b7c9dd3739c21acdbe6080c16afe4627ecd46d99488db204e96f530649810c180c1ad428fb5166a9bd4d47dcfab⟩
def b264:Cert (0x40200110100040000000000000000000,0x10420444454000000000000000000000):=⟨k 8 19 0x32907265e2128eb943b92c93082d324391c22495e50df6d9961da2596f96b9c2a40470b4cc4a9adc6c92bbcd1d7ca6b4eb9ab2799b250d8aa25f13875a5413a1a44951449d6ae4745e66442e739260868c8a821d759f11495b73ac8d5075822568b44759920571906c564a8691186d48702d677a2fd88ccd47688c11ad0b04b06a7a22b5be3ce39087d5824182256221eadb92a60429794e34692a4754d16a10f116e50f1abc1891654922dfa318d74b8287eb81a84b84f87a33a57b59a7ab082b959a439a6439954311b9425889129ea12b261b6c8e982675c2f5e5137c695973⟩
def b265:Cert (0x40200110002040000000000000000000,0x10420444554000000000000000000000):=⟨k 8 17 0x5adf21d58df61f08ba6df3ba74daa3567b7eb0da5caa473c4c84c8efdce86a977229f33049f1c19228456360688f1b5b72085c8a13351a94c7ca3a22d2e16044e4df982dc75d28225593f395c652839648218cb99ed29adc31ed7535ab39d5d53f3543ad39dadf273086e7335bc34d999ee3263f3ccfce5660e8b9fd3aa54d33ffd33914c6999f5a88dcc885aaa409d6137abee7537c8d4a9a67b2562f9cc99ece32847554e86933c914e69c0d30ea1c3388f665b4d974f6672e6c30c969ed75905ba35148e847d9ba6738a74a7caa68b528db82e109ba985a65cc2b⟩
def b266:Cert (0x40200110001040000000000000000000,0x10420444556000000000000000000000):=⟨k 8 15 0xdb437a909ce7b3fa5b6dbc54c0d2549ea9d0deacb841bac96628c8c8afe60d0a43fd9c24a88c32050b6e76d2c8c0841b6e74358ff4b364878b4e349f983a434c120405b245cfeaf854dd4b815a1331a3cc6e1def6d51c6a563391ea89e95098a74b54e09baa17b7e9b4582d7a928a6dccd22283aa1390c495c6f6be9b4795056b85ace70b25f56a5c2f93021e1524f943d18643cb8db982e1ebdbe724bab8da6b7a964d8815b5d2c97c159b2f20c622a9bac3799a152564cb9ad32dee77857a9209b9cc2af9ece86b55537cd6589f82fe96ece72093fec4610d2cdd16f96c927fa99ce4a29cd3⟩
def b267:Cert (0x40040200110008040000000000000000000,0x10420444557000000000000000000000):=⟨k 7 13 0x44d916422470d52b0bdc63ab27738db05404a36a5674dccc6ad44d319ac13a8098275b6d92512b9d5040e65b4a8b78543342709a1a208879e95009a24946fb11b64f1a495ace54d7492b1a7ca632da095349c9ece76f738a473ab36609d230e3ab0bbac333a71b64e394363815ad3⟩
def b268:Cert (0x41200110008040000000000000000000,0x40010420444557000000000000000000000):=⟨k 5 8 0x42da0048245786168257d58eddac169884c7562b0cb0db5ad3⟩
def b269:Cert (0x240200110008040000000000000000000,0x40011420444557000000000000000000000):=⟨k 6 11 0x1a67f493b23c66073907408802483a8a60a170a9a4d1d48a2f54eaa9de59944b2e0431ae219ad7e591b652b787ca075b7395109541b94b27a0b4f6b⟩
def b270:Cert (0x40200110008040000000000000000000,0x40211420444557000000000000000000000):=⟨k 8 16 0x53548b6c70d9d58edebd4bd9d0debcebb9f64ef8a72a3c5a354af6bdc89e749515d72fb569d53e5dae47997121f6a92d324b5e9c3ac26c2c96d4544adb99ad8e146bc873964675d5dccf6c30080c10eb90dccb696628dd34a3010936b902084664c71a1ce4054d305a088024d609d70d00e684f533465626e629966e1d4b33f6428979c46708575342a39a9745c0d1e60d3d6b8ad5aee35a3121d4f8ccde183ae06f87e256b94a91433512c129462808da99bf4cf50d37c8ce389c29a04907451dc1cc4e473abee6091226010dfb9c05adcceb919b4399bf59be70d7c096a59475098277932456439f73a2d86c70869be4e68c525a6d6f94e4719687782e16a103bd1754c269f1c5d18e7e11125f9cc31d9cf94c3d714feb⟩
def b271:Cert (0x40200110000040000000000000000000,0x1042044455f000000000000000000000):=⟨k 9 16 0x18f4df1ed8cf9697832fe9be7ace093fc89169a87c4ae67d98499c11939b917534cf1ae3da678df634e86f37c0430608d3a7d4dce18e39833593c8b9869d2e8698da9ad4659bc9e3c30b425b13ec97e35dd92fd25c2d2661f94f9893f3ecc92d33815fcd8e18e37d09627149ccf69ae37c34fb26435c4c2fdccfeb6cad04d12124305ad5cef944a86c16245a35dfd02449eb09b83739a648b7a3e654e92cb6399b2a6e73c86c2a753688bfbcde88e9b9a73c1bcdc12c5cc84c714591494d3f1be72a8f191ad7225ad18dc950686f9d3999a1d6c4c86f33f2f556848e948d915f4d9a730a849b68d84937dc574d7e7d4d0a8d5ad385a6f86b95047f361698efc9e3acc66870be4d580eb5ce508f9919e60d64309a359912cea2ff562e43cb15a67827acb8a97a3082b25cd69a8db5b348a6230ad0b⟩
def b272:Cert (0x40200110000000400000000000000000,0x10420444454040000000000000000000):=⟨k 8 16 0x3e5331cdf34424c56c91138489783688a9be469e212541a2a7c8546ad068978d07098e790a8b912dd32c6afc416491a7811b2d8ef07f872090a8459257305a0be5d013b1a656b48d73f068995a2a70c2b5b9214a905d8dea1c1ea75ecfd728ebc98a88dbca9a164326ecaf8ea68507c26cf14d384499f1d982f1ecf52fcfa356a5f945893e9bfde88a9c4d8e66dda20ef0a54ce2166482410969912366830ad06895536836cb3689b7635b9d4536598aed7d4d86855f106f562a44dadb221011259c136cb5670420fa22c044952249714ea6cd1bbfb256987a9a582ac892b76f2a604ccb4c89352e44bc974c1a679a925ddfebbe0a891a97c124662b6586cfc625d2fee94b24136dd283020ed22cd6a731a7a3⟩
def b273:Cert (0x40200110100000000000000000000000,0x10420444454040400000000000000000):=⟨k 8 15 0x6500b91a8221a774ca5090d08366d4fb48e9dcd90b565b446a776aea9ff3a1b434d9953f20c16e3f254a1c4d2e79ee2092b42025c08c8b657a65a18260846991ad946f726994e029508b24c108de9c89590cdfaf5594bc40d1176375d2c3fae0ce70d07e0971a3e6022c699a9d4b3aa412e012b1f36c390468bf4e093986d9a91b41c11a23026caf57442c4ed82cb9b574586d24b521c8a092814460a01091823abaa663d5a4a1047e72c08db105f44ee23409b5745cd3⟩
def b274:Cert (0x40200110000100040000000000000000,0x10420444554040400000000000000000):=⟨k 7 13 0x10d8e671f689092246e367c71cce41324f88e670b9a0e17394b059edf3e7108b9bed2e4104774e86a1fa990d16c24ccc73f2364aa0f7af39a912fe42a471484714c76f90a86ff6cf90a914c52242a78fa6f9339a73⟩
def b275:Cert (0x40200110000000040000000000000000,0x10420444554140400000000000000000):=⟨k 8 16 0x10d228e112f30a4891c7da45b120995106a153068fc2a1117341ba912c268d239c254e29b2911a6897ec2a273954c89e8342f196d2a0aa1649524190e17a1a2dbe37da4410344584d121a7a22626292a79133e4623d0964912f208e29d8da6fcd0278088d4eb0eb90262048699a917b19449912d27c12d39a0d124ee23409cd3c1a35fce832dbec2221ef48086b91a4ca712b22791b24411b2bd7e2153b897636ae1738c483dc69ae11c2950860ef8996239306d082afe4226e68bed09322e544844152ad068908b26da0dc04454248225c16c35b245e0421568cbe1736ced02a32f934c36c10b9b52cc56a13076a437361aa5a8d9a4b14908dcda2ac09d0df20d091555118a464623560d7ab17cd32fdc4bf908bd4d813fc84436714ccb⟩
def b276:Cert (0x40200110000000004000000000000000,0x10420444554040440000000000000000):=⟨k 8 14 0x466c8892ddd43995f554c269325b9adaa60342658cfd79229d8c9224c72236e92629a44e59a0d9566a134daa30c47ca67d71a94b73194440ad2a8c3c1cab082c1114069294a0a5ba0cd9cac7000288c5b1a508492a94c62169d57a5124d09d28a948e8b6f5169cb3861ee7d4364530ae669575f136c89489d7ca878210a5912c894eac964b4e59bae1c4416ac13aa60c1084cc25a8098896714ccb⟩
def b277:Cert (0x40200110000000000000000000000000,0x10420444554040444000000000000000):=⟨k 8 17 0x4452400173ea63f901a731da9c6ad17d88b2cd721c2108958c0277aa6ca8d97fd9cb11aa66cff9f6448a99c616002102cb3b939b21d070b9eb30acd52848a91822732cfb69a8925432c81c905cd96f8d404fd9d50cb95010b9c38c36c8931c06b331ebd1572a4c89754a5a352c321571a1108aa00f964b2a88346089e845500435412ec66cdf6d86c80db304c32522008e7375ca6388ea9856434c0383821065c53⟩
def b278:Cert (0x40210100042000000000000000000000,0x10420454410000000000000000000000):=⟨k 6 11 0x25048b4533b5312bca973773d4d31b2f3079f5a5e0e32430f49c02445953652a30c1605450b582614c68dcd6e8c105c6b56cc15a52c1254e14cee16812e64cc0b⟩
def b279:Cert (0x40210100140000000000000000000000,0x10420454412000000000000000000000):=⟨k 7 12 0x24815f1462b58833398375a483030216ced48265681854c12c3119174b48a99f90521c73c6dba334cb8208c51d282e960cfc77999ae36669137579e136968d2b982699f2429af696809fe408b5845e28e2b⟩
def b280:Cert (0x40210100040040000000000000000000,0x10420454512000000000000000000000):=⟨k 6 9 0x2eba47581026e0f1e5358204850217361c65cf0a63026d321b144415f7fe4786088482906a5c2cdf0ac179d87579e0b9933⟩
def b281:Cert (0x40210100040000000000000000000000,0x10420454512040000000000000000000):=⟨k 8 17 0x357e5f187d03029d2345a0251a047e7435f80cfc6eb8333e932dbea6c73169f88cf53ccce67b6699ed8680d39a3aad3f3a2dd24c35b9cc1991719102b419608f31a91d2d16a2b25b582d8091d3f7830860d33f4d4a1a216860499ed12100630f01162b193183720c22c49c563cc162ba0840b8c830860dd395143a8ac13e40cf1ba6690b14cd68ad267159ad8a0664595315f0c3c814c98a91fc81264cb3609021e627e84984da2fa6183a58352c148f05b0402f1243c7532e5af88a608f34b068cca6e17da5e410d6c136ba9972d9c7394d9f41586aa5b316916092b86d2c2c116630529064a67cac959b9d6ca82cf322e799a531e0c4b6cd832301060b90ac009a2fd66d263831f424d811779739885c4ad08b61a5e0cab⟩
def b282:Cert (0x40210100800000000000000000000000,0x10420454450000000000000000000000):=⟨k 8 17 0x2669b1ebc310d6c3269dadf08150d22093e4759933225956978de8a3a8c6274590df145acf36d012be450d4684a4b953245702516d3688eb8ad468803d39fc9a1d1ab1cea299bf7e9404816cd67515de4c02d8a270eb7af0a3424c16d6586a34865582ae4b9a704ba2dab856aaa429dcb8046bdea8b95a13525b7ccdda02f45c57a36c89151f2f4058ed01fad5347e1f22454a9b8007e21d1c22405d93952a6835ba58007e266997d3d01675dada9d643b57ab56ad89e28b6490f12a05c97f9fcbf189bd6e406c30678f910273f8646cc536453a4ca80f0838269a05d532582ba7d1769d4534e516435ebc173953a82172e8f98a60cc2b⟩
def b283:Cert (0x40210100100000000000000000000000,0x10420454c50000000000000000000000):=⟨k 7 15 0x2d4a8eb4084d7d68ac086b3dcd840c083a66899c2d45d70b6c02738a3fac8b549003e0969eb54bdeb4cac36a6960b7094329530f51a5e0d55f3344cad3851e110d678e1e6b547a5f8fd203755a03a2c2eb6505562d1100de817c7a583335b05473a4cb77f66b3501076988c518128b15922284cd5022328270922f08c324e669027b582d01a5740ce2b⟩
def b284:Cert (0x40210100000004000000000000000000,0x10420454d50000000000000000000000):=⟨k 7 11 0x154cf6a940c1775aa729580780ed52b59f2ab00f6668a851a2359ad78aa0aa0fc55183d2c55eb968978d8f49c2e4b31a94b5aca00b68f463e5d2d5e3d670a15b0f7317d642bd6197eb540201e6902f54f034ca6d506bcbc38ec6f85ac16bf301893⟩
def b285:Cert (0x40210100004000000000000000000000,0x10420454d50004000000000000000000):=⟨k 7 15 0x2148698d72c02bceb962644b98ae0bb4813950bfc5d30118275a414498ac472d048b4b6182751cfa24c722b02cf2d4e331785096833da6763ad1add416ab158eb302deb21a07d25a9b055f1894960b892556a9ae3324f99ae2b65f0342a2a286a364722b4bc1bae9186a01091ed03d69ebb003⟩
def b286:Cert (0x40210100002000000000000000000000,0x10420454d54004000000000000000000):=⟨k 6 12 0x2b2800973e78718864267e50e0420dcc105b637a6008120fabc56a461025f16099973519281316e6097bd06d7159e44bb9ec69012d553⟩
def b287:Cert (0x40210100000000000000000000000000,0x10420454d56004000000000000000000):=⟨k 8 16 0x176ba6282b31b94b40ad41357640a52518ae9e65f2d54e52375251aa8560b612547e45614ca05dd48886d17e3d66658937c829c74b564c9ad4e5b772546ad4f15d8dda32df2456b4a842868164932624b97105c56f5e02b2da499252c984932c872c9102a3d3c749225390f0d4c2b4b15b14a22e42d11a54b51c2a910d22f0a332f59a0ff2f95a2628dfabae14894f439334b519912e91713914aa280ad46a374e05429970b07906af59b0d468802112a4d805906bcc8f6f4d8a30d52cd26470a360b20d5996b34c902679de8f6c1117a59ed21e7bac2946436ef850aea9e2b77f6f69d6453aa3e76b3dbf420d415c5763⟩
def b288:Cert (0x440040200102000000000000000000000000,0x10430454410000000000000000000000):=⟨k 5 8 0xf69e6c99e70acb861d0a756d927698d4679226166ba4840cdabf4a8d2a10c22473⟩
def b289:Cert (0x400140200102000000000000000000000000,0x40010430454410000000000000000000000):=⟨k 7 11 0x3c4fc913cb0e103234d6cc8d48c8d21c6af0b24ab248c629f3c5007dcc017695ae2b9dad514652ccd682c8cd327d256473fa5ac576a0183560ba79960cf162bc6581d72686d5a2542a9635f2b4cb8adf20cd0b⟩
def b290:Cert (0x400040200102000000000000000000000000,0x40110430454410000000000000000000000):=⟨k 8 15 0x63558259953991f3d556eb913e12acc0b42c17e84848d34ead2d5d50f26c8acc91bac2c801684a956092a9ab4821373939a66b4ae8821593d5bf484a5aadd3cf275d2c5665f27e98841a6cb3690b6ad46639531a95e324939f3e561a5de642d7ab7c9b2054347e848a189e5542123ccb54d7ab344ccc683e49ed216ac04943ccd92a8d53598d56ea696b224aad2b0888588f14293a96929d1a58ad44d348cb14e9e848b091e2c560ce132268aa2f00caa0ab4bc2e56cf0f989962168fd2118e56830ab4b6af54ca680c050b4818d5e11d783⟩
def b291:Cert (0x400040202100000000000000000000000000,0x10430456410000000000000000000000):=⟨k 8 15 0x7295090f00289556481e58c5949018a3b42b8bcf6c53f0a342cf6a9c58c26a44aa96792067a76c5471474a2ccd587346aa5ef3359adaf64b23552cd2940de5429c8f09a0e944af2b5ab1c80a843cc92c1a89588f16f32141920dd6403059aad9632ed721c34d1e614dd42bb0ce6ee4882bc538ce122bc2f074953ced90a4a0c9078a800c059ca6e85844906563c543d8c2c09ce4cb9344ba151e7c4b2f1b4e848cb94d9614cb6857c232b19cd9c9d685973⟩
def b292:Cert (0x400040200180040000000000000000000000,0x10432456410000000000000000000000):=⟨k 8 14 0x1b22454e08a5669d3019aaa4a365b2524e329978a540059d51890a81479f960b6a45a3394957dfaa441e150166b547e10b2da45aaa3e586f4348499ad23cd9f4a079e2fd69790f0ab71c5365bcc9de54791446f2a9cecb95be15112182902665823c92a3b6478a08b044b91b2a9715e67f2e049910aacb50d120f0a88934ea643452e3462145314890e8898ed2969ce769730419c48c997d21625db3⟩
def b293:Cert (0x400040200180004000000000000000000000,0x10432456450000000000000000000000):=⟨k 7 14 0x1b3279a25606c22d2db2c215811095b3362a541b1ab7e642d6cd0a84c0635f79127d037b666c200305eee0cc4db3fcc534666b6d82ce969509497aa40cf3439b2a487699166c493322c4a2b⟩
def b294:Cert (0x400040200180000000000000000000000000,0x10432456454000000000000000000000):=⟨k 8 17 0x49b6e0736f746afa7ce70a855334a85525eac32a99244a4f472b8accbd52a110cf240df2a585c8ccb1ab7c9d643bcc835b0b64f32e29e2c57536e8fcbe46486d5a8df2658b34ff334326bd1328a6a3a54619e41a819aa911a898cb2352c48bc150cb0409b4e007158b3c506db7900306f89e9ac421f8faaa3566c4489798d965d9f045d1680ca83c6ad96462515a94ac5e0df562faa6a465a0d8603472237d2912e470b58865a96a9d7b92a1250b627d127c6d59377c35e646fd22129183b4a5c56a341d254f7926f2229199c33c0f33288a2aa8d5be54603757e45ea0599ad9044fa06ea2280b44abe943a9145665893c649974b7533ce420037e34dfac1be281feaa9be546c3⟩
def b295:Cert (0x400040200100000000000000000000000000,0x104324d6410000000000000000000000):=⟨k 8 15 0x654e0128c21619e485b4ce2008299a4cf638ca70182741b94675182759405a160c901a1ea98cad074b60285cc1700508118f1910920d90e5c59c2daf8318812b1ba8f17394e01be1011cdc2320222f18131276a6771cae7cdbe441c18fc683064b5533aa99c4b84b68128318100685a0d41a541e3108808098812b3baae7081804c49b644a2f2480e57eb950ad06b914cb30a9a16d0664a25cacd626304eb0659a8d0b6ac6b⟩
def b296:Cert (0x50040200102000000000000000000000000,0x400010430454410000000000000000000000):=⟨k 6 11 0x7e6c4d005aeb3250af96b5e8c0673b7968005a8cc38d5a8c53a7a10032f12d7c7359a347482b0b⟩
def b297:Cert (0x10040200102000000000000000000000000,0x440010430454410000000000000000000000):=⟨k 9 18 0x25d0a92007a08ad174f45be718ac16669233a2b2fdf30b54e04291a400cb8522001362bbe61fe932fa9e24a4dbbe355ac560ce32ac625f2843268002834bbac4d520fb1a639248c97580952eb4c98faf101fa60fd2d76e9487498c11af299885b573b5106694b119de54bc4c8e39aed96330f999d1748540018f4ac6989248c1f2123e3f348a8838ad468cd7d1c35b92cead0a35532c1448c4d3feb597940a15803c560a10b440b06769d2d6000662f5785c26c324c801f33583d587c0005e2e2e89628d0b8ac0992c5f3471a35810ac10a2ef2a7d9297e935a364d1e8246a3165a9120a245e02f9d585cedb25591a3a342be033fcf57e419cb0019704fa692cb3258a8e355164b05c19e668fee66419cb256c73a5329115a8c2b⟩
def b298:Cert (0x10040200180800000000000000000000000,0x400010430456410000000000000000000000):=⟨k 6 10 0x39b8b45c2da2d1dab1193e30678a0dc072358869100cccfa2855495624540a714f7240b97cf39ad01c8adbe3ca4f14d478837c6f855a04a8bd5856220c010be28dab⟩
def b299:Cert (0x10040200180000000000000000000000000,0x400010430456c10000000000000000000000):=⟨k 8 15 0x628977ca0f42a8326b7cc722987baf91043a8c1989d1c8f1225ccfc48d0c9520dfc70aa3d1c6df0a9f2d4e0c41be63829fbc8900b0469518ea5e290938a70a450cf2a2785e970b5af32d5b1a8ccc84146d36385c402c522185aad41a5352019ea837c2d180d76f0d06612edd29628d19aad964d1399a453a5cd5052f128cbe68d9365f91c2d1223752444865c851aa455da95785a45d102833d1897aa37fce8ec6c8d47f4d922535c18699aea76bf5a700f454956258b7ce09b26f82565b353029d2cb9de60965939db399aca00a9927c7334a9dcd1baadee273f4c92f732ff201d255f24c3d3124e5b39cdb0c8929ce698a74fc65052e29853⟩
def b300:Cert (0x10040202100000000000000000000000000,0x4000104304d6410000000000000000000000):=⟨k 7 14 0x116ead66504af544b5500f46a18d12d14bc49072b634202e57c9570ac62ce498d4afc849072aacf242dc924cd4d6e859aa896a5c8f4c29f264855e41493d8e0be4f250b6a1a5c6e411a34a80f9ea806a68b934582c09be6cb5bd9e76cb179656198e40a6aa0272046635685973⟩
def b301:Cert (0x10040200100000000000000000000000000,0x4000104324d6410000000000000000000000):=⟨k 8 13 0x457221352944b45a8524e06a0c96c357b4b93420269b616a9380a679322bce6852871a16737466a24ac4aa220e942828a5a2c705f2d759fd4f9c885dd08d936781a8392d626d32d0a0290b61aa249050fd3390a77598d9369020812629126832060887890ac493260828d0b9caf268290a0f300a1e23b18225f46b0789189a42f132c0ad06d5acd722cd72013793c4124567035025673458b343883b04af951a1663a5a52ee80f9da58681ab081150b3188d427a60f921209189603⟩
def b302:Cert (0x42200100000010000000000000000000,0x410010430454410000000000000000000000):=⟨k 8 16 0x11502ed662f0c6f92b2825373e50208ada87e0f6bcac56d9355acc0222e16b36b9ac945845f2dc2dbc2b4c882024142431af596d4c8111013a511d8d3287cd5e42b41d170d9d060aa6bb5c084a96789c16902002cd92e000934ca207fd31304118d98f5a0d45ae902c4804c442479275935c17639503e5469950936a549afeb5da078254c07892268369ac3742f22b9a20d9a2a4b778ad4fae66a3c541a019a0d0212e8e8b64817339555ec16d1f64d5669ac9cd9009458326b61a3c4571887a154b342fab⟩
def b303:Cert (0xc0200100000010000000000000000000,0x410012430454410000000000000000000000):=⟨k 8 14 0x4dbac04a810e6f490a355b2089acb26e64b805438f490a36e5176a640305242a8907a01988daa73b42ae88929b2ea32532d00ccb9aed90a7a5c1eb094944fbc825182e0f0b6b81b0581b9a2a09a29d39828b25510582a9a2a0654174bad602e528deb455380f0611738674b743cb2e6a3c6188da262741a854107045b408881880970ba9a87a8ed3aca0f598c142c192913d342f3073865946db265cfab⟩
def b304:Cert (0x40202100000010000000000000000000,0x410092430454410000000000000000000000):=⟨k 8 15 0x1582c23570a3d6011bbd2e17c10420082a220808a305a211c1e17acdad544e04b38ed0245f0a8d07caf5cb37da442a1540a3a54e68a04e8b34ad29e8a68ac43fb284ac7ac13040a239cab12bb182bd58c2cb9c2f45381106bd24592f22982d8a37341a4af4026bb629aed51ea811b9d17caf42a024b39c89c080ced2bb6685442c038dcab228c185ceb992492c286bb66fa0c0070352f2e082260b796eb14a52b359c244c058c955904b47c7ac579bcd1103180b315a541e1111556b91464a040371f25e9a2f45ac144f80abc4ce6c94597342fab⟩
def b305:Cert (0x40200100000010000000000000000000,0x410092432454410000000000000000000000):=⟨k 8 17 0xd5663d176a8cd249026264018833ce1033428ea3e015882c46bd276871466aab75eb3ab3188db2b26305e50cd06eb218c9bbe19acb27d5973552afe16f04d81276900c382a00be2efa0146334cd505605650119254a0c68588c16b0d96456eb2cca2a95a04cd699173066bb4085ca2f5628dca241a5cd4754d1a1dc9841eb82957e92e68cb71638dd3359485c3394f9e410a9fa050c1e6136898bc9498dc6ab70808f4c16c32c8b9d8d2afabc4917ebf68b92971a5401ae61cd86913419dc3d3687965d6741575fa7fa5eab935d935da0780b2390f83c05d2d116091c729b2387a6d1730b866992115b374372b98324695fa409d6080b46ea43af1ee0d0dd5c90cc078903c784a40c644e720b559b8da2e590523c9af17aa063ca42c4783⟩
def b306:Cert (0x10000000040200100000000400000000000000000,0x410010430454410010000000000000000000):=⟨k 8 16 0x2122dd3bd93ad288e492465d2a08284c939192d91948451228225a907c3c816856b1942cf88312c07d912d532826294e68560e68b0c9472b428289dec8cae6c8d06b36bf0122dcbe6989d7258735a89588f550e642c2da64a029c1664e5428cb54c947ea17b64cbd53251cb20b89a7c821a320949d54cb419adb226192108debacc25093993195c01ef2e2488886a0d88cca1672a54bc9ab9b34f4d76b4d71a335dbeae324e31c8959527375b2c2988d9a5e387a693ae9612288cd76ed5964cc2f94d5e944d16917d9cae26d1deb95254961b52fd2fd64fca719969b448ea14c533c1e391b2f405a2d21a8d2a2688b74429a2dd251aa8936cb8f2be51243cae172971e912c692829c9723c196d910b4cb997eb858a70e03692029813⟩
def b307:Cert (0x40200100000000400000000000000000,0x10000410010430454410010000000000000000000):=⟨k 8 16 0xd7597485399ae48d74e6564639c99113b57222a9353122ace4c7348580f336a847b6c8c60a120c0625b6773e783346c9849962cdd64a486106cb2c25a398c060babd2cb5e1ab852c298a7cf0e031383b5c80432c76a335db6593089de740bd93a8f14b264d7e984996d9d1932724c324af4b4cb9de8a454699a3054358334231242f07089027ca1e666bd2d6495add2f9f441003346c20521674ab545f4e902dd283d198d92a3e9196ab74e65f952d4609408a4cb211913f5114ab58137ad148bdd4a5ebad082a7014cd5c150f038042228a2f150ef4836c72ce72f45294d87a2ad680944e94580c0a0053ec89935993⟩
def b308:Cert (0x40200100000000000000000000000000,0x410010430454410010400000000000000000):=⟨k 8 14 0xb1a9c52b2d08192a5640cc9808124b5987bab90c053e5a44b1aa9170a2920f43265bcd12d84e5972dd198c06359290021db4351983701a2a42cc169701bed3d2c80e93d1788cf86af2689ccd3c494d0e53a5cd29614c76a37b2149a68734a59ad019ed52d2f0bc4f10d38509067439642d06613d26b34e96a9d2a2f47831db7c20998a010b9759add2f5987f674a8bf512cc812860b66bd2c5017009acc1982d311b66ad368a6dd78dcd29659352519a8a8126bd2d668deb⟩
def b309:Cert (0x40001200500400000000000000000000000,0x40420040000000000000000000000000):=⟨k 7 11 0x395a11d50e26ea5e61c55f220640e5a6c1221531425a6cd99a941db3b26eacc73dd74bd1a8039e4b5f0f135e20f335827e50b7533c561b331f248f34d0d99815ab8d4982708135c4f06988ea34805a027094d4b⟩
def b310:Cert (0x40000200500400100000000000000000000,0x41420040000000000000000000000000):=⟨k 6 11 0x196bad84ab0f89404bdf2484d19fd6eb4e90844b485aa5fa990d16e27cd14463442053450baad4e6bb44acbc6c9a67862a34ba786a6a5c9805266ccb6d93832dac9b3526a3⟩
def b311:Cert (0x40000200500440000000000000000000000,0x41420040000100000000000000000000):=⟨k 7 13 0x8b54fa5b0b34d3905ce44b4552eacc17010957202c471910e40245a6c82d494b5326cd48c329a74436cb52097e069cedb244dba933e7b9438d000ad5e411d234d5799b0d56c6aa05a13554e59729a6ce1d33⟩
def b312:Cert (0x40000204500400000000000000000000000,0x41420040040100000000000000000000):=⟨k 7 13 0x549176d9a74c54a08e76b558843e4d13220f8434504a95d38241e3ecc708b467d9fbed6a07e10c8a984a34fc5168b2d43b528bc6344e7e9bae34114ca2b5b648cdaba9a34b3f43536d83d6ac9a931c9487534b3293568a65ad42531398d3c7d95ad2019b3⟩
def b313:Cert (0x40000200500400000000000000000000000,0x41424040040100000000000000000000):=⟨k 8 15 0x1a94a6d6204a5c4b28f986d4a210686345aa5f2a19ab046f0863d355bb4a7e55aa575af33d7c32821383d31daa36b52f4f0949cd78a73c35283632d83c269f312ecc91062293fae57cea10b82cc5a51b4759a99d987c3571b7149a3372d5614d9a2f8467a902426510c568adc29aca302a17755a1e58eac423352d8b99a83b24301a7c8a4d3ebeca3722c0868d351bfde81399ad521ad52d468b516bf33e0d0d980ef3c765238ab8d49a648683ad14010121ae9452d178bb820a5e552ba96db554f99d68cf4b⟩
def b314:Cert (0x50000200100400040000000000000000000,0x40420440000000000000000000000000):=⟨k 7 14 0x56c5038ccc648dc6f145a593b53e42d33926a0527339a15c336ec51380cc4c5119e8cd6b56d3419dc89b5582ac86f2cdb6ed1f349b9c4d9a5a6a4ef21486590a6a7329b036aecdd2b2d7c433ead18131c9f199d4bc9a61abcbaa1040a9a4e77b7a978b7c16a4c01381da68394d68fb2cc5e70d09ea4a690e48c6ad10b04ed40c12bcda824d62b058b373e634d2d96d0d4b⟩
def b315:Cert (0x50000200100402000000000000000000000,0x40420440000040000000000000000000):=⟨k 7 14 0xcd0ae82ea142be8d40b42ec8852ea72719922d66a63b0a93efa5b532db949435ea98f899a7d7890a41c3996034d0814f94c2a4f9ad5d79cfb2045abbf3283c2d520b79984c4c1518459f735aa503461785ac120cc289569f9929f7d2f920dceba1643⟩
def b316:Cert (0x50000200100500000000000000000000000,0x40420440002040000000000000000000):=⟨k 7 14 0x7a78a391405b0d7d5427eb00d30254c07e0110ff9aa552d4e98a9c2e46c708674c17ea876598b4e4baf16a1efa16a5a40ae4bbfe90b4a6b548d10be69bea61110e0708d76aacdd7219132d560802f59d1689067e9f4fdf436f981759b5a2ef8fc21c2d63e002724508be1b09a619e9a78514f18e48ec30b4819a33⟩
def b317:Cert (0x50080200100400000000000000000000000,0x40420440102040000000000000000000):=⟨k 7 22 0xcdb18525e214a370a8ce17d2d4c31a013a5aac725acf520562d4392482da30b404b147f8ea816f905b4046ae490b05b0d4d010df23eeb577a13510056ca04347e025878c080941d819b4cd3235c890580292da814d17cec302120926a5a58205ae060b75b40472e9789e81287fd5d60af53cd56f03e6437e928698734b⟩
def b318:Cert (0x50000200100400000000000000000000000,0xc0420440102040000000000000000000):=⟨k 8 15 0x3f37dcd54ba5d28105f65978a8bc26a92bae33cb56b34884ae5ab5d06a2960b74149674b7404c1500105584282f96096909a9a5ce6c89cf4ddf59d2e8296d5f93a6dce39a2d81caf5ace822d3ee2305acf856216e46dae4a1a2dbae96072cf93e47de97c999985275932792b0d27cd13837201315357268b70257a5fe600505109059568b68ee5a569961aa15d213c66fb65baf34a72a5eb3fcd5292126b31bb48ab5b9349790361b545b6ea392ce152d08bc0a78b53f9d40a057c3⟩
def b319:Cert (0x40010200100404000000000000000000000,0x10040420440000000000000000000000000):=⟨k 7 15 0xcd25b4325b1422c53a1f9890ed1262c32c45490dc12f963b4199130ce915e4b443d3ac9ae414514062500889daa508b9512d7a74334d03efa425a3359a55e3b2258ed7a64a942261580d4a2002c4195592d4004a9e2c18258ed061160359a5789113400844889a18703⟩
def b320:Cert (0x41000200100404000000000000000000000,0x10050420440000000000000000000000000):=⟨k 7 13 0x10b1695046e0342b868314d779f2a044e5682540cd2c3c5de83469a66efa19a4d305f15de2580d13d2992f9fc47cfb289dad7823b8dbeda139f213c8a847359e3c51c0adf6cd6c36b9841104226fb5180c81ad34566815d2ed70c5d00cc160d2d19eede501e8359e3d39ad922b1cc040fab⟩
def b321:Cert (0x40000200100404000000000000000000000,0x11050420440000000000000000000000000):=⟨k 8 15 0x853220ab4c814734480ed5a88bef61450983c88d9daa37b2ed50179be6ef3e7551264d9d9625aadc2081dbd5c3a50cf4619cbd92b5e90279699d6acb050231a4b4bcc38259d314890a448e9c6db2c5224d594d13c040e16bf0c9004b4604c3680ba72c65a44f71f9af0979027795e70d00e6c9b4997a02119b543a0d9c3395ae432cf0ade9c29561f0e2f026a371ca5e8b166ce19fadb8d0cb4dc3411b8241223b8d9adae66b619d9321ac741f4fb44a823370ea270e6ca80c99ad02ca68336acd2d405027211da9937c897a304dd7224a02ade2381913⟩
def b322:Cert (0x40000200100400110000000000000000000,0x10040420440004000000000000000000000):=⟨k 5 8 0x95b0bd35212cb7527f3848978c0440409103441913⟩
def b323:Cert (0x40001200100400010000000000000000000,0x10040420440004100000000000000000000):=⟨k 7 15 0x197e6e4c98701884056be04ae9b855ae711c295e281f3acd0b5ba52689a0adc6974c5928109725dab16044f813b12ad12d0b074a59e70202033ec98b00464c326471956391047a0eb44a4bba7a75a2422e88bdcb108f873a115d0d385c809534450d876966ebc30e3c7a97e20fcb4581e11506056a2762d16b363c680084b25b005d47cba4ad6b⟩
def b324:Cert (0x40000204100400010000000000000000000,0x10041420440004100000000000000000000):=⟨k 6 14 0xca50908958e2d3950270016f874d130ac2c40a6030084b6502f271c7a2339c8128b844809a922e469d3ba1b3⟩
def b325:Cert (0x40000200100400010000000000000000000,0x10041424440004100000000000000000000):=⟨k 8 18 0x4add4f501332e3b544150fc2edc60f636ee5e0470b538c43a5f3c1b214d8a3526ab1c5a6ab0a6cc4b11a535ca59812f3c4a4e540887d16c902291e82487ad152ed9acd9ca9d37e63932e94b434f250baa225263912f9293541f3554a74329a6a94f4ce8bb76949cd7f58ac90a956249504b5a5ccd453660b4d8a34aebb578246a2525bad126a6eabcf2d76af0ab5664b416ed28ff984c156fb0e076bd39608d8bdcb978d9bb5fce1569b4a31494d11a51cfc8252be33a6aaa5d88496804f72b453f896775bed55ab47212f12fcb0940222a1894a200222f2625b4a14994d53ecd66792d0d6cb5e157898e72cdd6cadd395b4cdd6a5345021dbe10b11a4d5e59756f4d19beddcfd3b4ff3460a745102d5fa168a302703⟩
def b326:Cert (0x40000200120500000000000000000000000,0x10040420440004010000000000000000000):=⟨k 6 11 0x724f9754785aaa044991a6a93e639bad499abd7822427a97295ab503d282ba4ac06d8aa224491069c8d53a24d9f8c4b⟩
def b327:Cert (0x40000200120400000000000000000000000,0x10040420440104010000000000000000000):=⟨k 8 21 0x62eb60b494b59028b414b8029c2ca54b966942a9385f2c087c824a7acc81307a902c12cb5a99a4f9c1016022fb3800805432af1fad4816e923dd34cb131cc12b3aaa9eb1cb512b22d4ab3a949198354dd23029590acf9f936565be5d196e88cfc762142baa452202aa0a6a68b6b48bc63436679024190de3e086ba0b1894671411160b60a980585312f929484525d5012b491634ccd02381110d38bd4ea69985328ec31d68537e532d955bad5246e1424d6415caa1c8ae86cde98cd5e5a4292ccf284ec86b2dd089ce550ba330cad12a814dfa0a426a586d29a04c12047212dcd1fe34270351a255bb29f365066435c5d7a2ee997b387ba11516ca0cc864a4069f64694c0a659d06586a24653146aa4563ccad196b9c354d03ef74a4c2bcca314805913⟩
def b328:Cert (0x4040000200100400200000000000000000000,0x10040420460004010000000000000000000):=⟨k 8 13 0x12b556cb7550270304c2c17ac35966047a596c360facb26298242ecb7cb4cf9217ba4a50c5339803cc320311a973b43964bc8c812199d3857213dad0d2b1244050b0581109e8d96bd176c172c5295aa4bc7a05325aa7cb206c94cb91f239eb3ccff7b632c0ea6bb608d9857c3c1b408a051fb9a6557b94103803365400dc066b65ba95530d81a8cdbba39498b0f4562310f620100d99b77cba80015a93⟩
def b329:Cert (0x1000040000200100400200000000000000000000,0x4010040420460004010000000000000000000):=⟨k 8 17 0xc49b289d6cb11994d4a11414b0c8882f96c00ae5b011215c16dcf72cb34dd6bad02745d52a519ac7e0334ccb042d7d3f18997599b3c4a1f6068fc5a81d64088b005655c8d61b62a9492945a6569998c524b0f86cdb6a2719a5019cd38b9703172c121317930af86393eeb50b6c054082f1337ba4188cfb204fc0605329afc060566a21ce3c7e5283381a96734a6bf02b8752fc31832281cb3dc832787ccac4b83e08ce9a28510bb10138e6cb442912928a93ee0cc73f7e24f9f8e66c484034e8947e74ac41580f520ad0ed327d5cadaa360570cf26c00958edaa0a5d215280c28467340051b2d2459cd36556a4de9a67c11765a8fc02326bb72a09c92b46e9c846e98582c8a07a3⟩
def b330:Cert (0x240000200100400200000000000000000000,0x1004010040420460004010000000000000000000):=⟨k 7 15 0x396b10075a844a216eb7eb3e60053542fc8d2a4dd69f37e7f9620174f5d96211448442dd707d95a7e7ca23f305d8fc6594bf3284eb28583c949b3365bbb688028796052604f96d138e09022f0e9a0d0a6b14bfcef7150222eaa82935a6a947c0842c16e9251f9c2d8e14a1a60af1c60e06eb5093b4d3828296a45a6cb80d9bf297040c2b⟩
def b331:Cert (0x40800200100400200000000000000000000,0x1004210040420460004010000000000000000000):=⟨k 7 17 0xbb659ac8e0661758235a5af5f7495d93a5d287a98bba5dae5e26a969aac70d90cc66cd72b5e814e15298889ba759f0c76a5eab48aa8466431a048e6ab5e9bed5a674d96b132d4a5d2566b429ac5a6a5dac281109c2a562346fb446f0066fb4d8cb780334a7d31db1c65bc019e2529d7325bcdc76db019d87e6b1974745a0d8e68a67037da444b60888d9f1ec819654a2d352ef6c0c2b⟩
def b332:Cert (0x40000200100400200000000000000000000,0x1004210840420460004010000000000000000000):=⟨k 8 17 0x1aa52d38680ce96c996794194a7a6840c980cc04ac06f8a1ca682d352c868118d3174d93a7bd198610800f0088a82b3353566684d12201a4405433e6a4d76aade0ab60895d03e7c97188c26e015a1a27883c66e95d2801e29e74e1a0fb88c8688618108a68051a0f9e570a637c297a296c40e5998d70cb543348901b1467cd547863a06bc445a3dc80d49839996689739852794c598d7045d492952fa259b961b4f8db52844c32a30c80dd20c65aac8e70aa301036da943e2b001d3a53e76406a4fb3a30268a147951a9ea41cb33c68f816741f382fcb⟩
def b333:Cert (0x40000208100400000040000000000000000,0x10040420460004210000000000000000000):=⟨k 7 12 0x15732fdeab01b744a60c96a133bdf096a11d4467c7e6c3a5f2e19523330c8852093966b833244326a4127e6e402f7381c80445aa8120c3269e212d28894963c1bcdfb3a44581f99abf0d5c64405aed726eb54ac7e3⟩
def b334:Cert (0x40000208100400000000100000000000000,0x10040420460004210040000000000000000):=⟨k 7 14 0x6b4493b9116df192a974240066837409325f991465f91922621f3c4ad6eb58b4b75ae4c07835c11393c6cbe359633670b608bb29178e7f1875596dabcd9e106a10198539dba0e6f0e16c69f81131cb31c71de9baf1d09c2879bf48819a2a308b8b526a3⟩
def b335:Cert (0x4040000208100400000000000000000000000,0x10040420460004210040100000000000000):=⟨k 6 12 0x4a993944b09e66975988e5652a4d59e64b3accc8954aa4cf9c6d9ab3b2b0fc42a0c08b2a40a799067a109c275cd3479ab0a5a53⟩
def b336:Cert (0x40000208100400000000000400000000000,0x4010040420460004210040100000000000000):=⟨k 7 15 0x34a90d7730189ce265a478905687ecbf74e16daadd691706709f148fdd47b90a696b10845b0d54b6d561485f2441a58bad09cf9ee7327cd09b2f65f9dd301dad36e6b538a3e5a45853aa135258dd6bd1cbd885c68344fc1c396950521f3f1dad3e08122dbc2c94909f66e8a4c0b⟩
def b337:Cert (0x40000208100400000000000000000000000,0x4010040420460004210040100400000000000):=⟨k 8 15 0x154d9d51342a694ba5b64d483b4e99e6390355d1871f6e851c5bad80740665b501132d22b000286ccb3bc49cd0a31da75d38a5a1080ce16a806273c6835482b85a440c527994205fe0068529e84519e7c072c8e0d9a4d5206789506cd1c0ae635b4415a0e113802f04cdc01340bb0cce17268913ae8d632d22ec780d98edaa50cb55ac4e68a44849a6ca0cfc65b7cf990ac0b32a4067f952031468319a878019aa38828890894b1e64d81790d51a0c06b2d80e33e78ce6853ad51a2d62683c11017f9429a0a80a7a248f5260ceb9926d7680d060129312712a649e66aa7f56636d419a16b854141c684ed4e9a16fa57a6e0468a05c41433429e9a53b5afc039142a461a065520168bf3c6147cecb⟩
def b338:Cert (0x40800200100400000040000000000000000,0x10040428460004210000000000000000000):=⟨k 7 15 0x6e7409053ef363250f51ee50faaed2fc63d28d3c4034f8fcc4bc488ef8c3dcfdec196bf7d0a3aa7ad9285d922363b908bb5bb93676b7884fd1f5c2459ad220114947639543f5844620c8135542f4b4cee87c7e7b963dcb02d552a0081241a0dd2d64044eb046948a218ba57a427e3⟩
def b339:Cert (0x40800200100400000000000000000000000,0x10040428460004210040000000000000000):=⟨k 8 17 0xa50a711cd8ef55f444c30cb93f040500b39a8345b1c4015ee489078ed6f870c40e2a78b421da0cf720c466032502f1d9ea022d2142909a730ca97994223351da52f05f0056a831191341ac70084837c6820769d2d5516a56cac75023324205e8d068968a5621f116eb99345bae8cc066b40ec70660abb4886cd3214f4557894601f447088c722c16912ce8ac33a05126851f9df08bc68358ebb53bf84cdf30605302d33896189328978c0906737c3d21509910b35a50ba735da444223341ba351d33⟩
def b340:Cert (0x40000200100400000000000000000000000,0x10840428460004210000000000000000000):=⟨k 7 17 0xb3cb52ba10b77f53162bb79f3582355b6463691786b38025c2ab1790387150c094c4e4d2d140a0b55bcb6cbb4b1f41294b7a60370fe20791a6c84b027a9707cd4d568e242f32f443fc6f484c13e693839be38b061902d52c5c5e50a7c71dd6f499b1a93⟩
def b341:Cert (0x4001200104400000000000000000000000,0x40040420040000000000000000000000000):=⟨k 6 14 0xe9c22049bd3c96ae543b6cb4af070d360d6291ac1431da234663b48f3971a5f8a1e233a62a9421abad3a4d835db314b92d3859a556584e12ba0a5d254557a955160b5585a93⟩
def b342:Cert (0x4801200100400000000000000000000000,0x40040420044000000000000000000000000):=⟨k 5 7 0x2d2812ad2c59d052615934bcd9b650caa0e623⟩
def b343:Cert (0x6001200100400000000000000000000000,0x40840420044000000000000000000000000):=⟨k 7 11 0x94536002031ba98f1fa468a98bb5c2164a40899da9567b4a92bb5c22a62d8608f101371a3503df8430e60cd43954b4e5a05a0c69368f0a4e6ab71b53b5aaf12b6a9ab0db54e9eaaab2c86f9538cda2c2835aa8105002ad561441a9f2713194d1e64cd0b⟩
def b344:Cert (0x84001200100400000000000000000000000,0x42840420044000000000000000000000000):=⟨k 6 11 0x2d64bacd606369b8c96051067b45974d2c1ca409668d20f102c1c93116130c7a5d5ba81492d706ace06a6d2a21834034c5275eeb⟩
def b345:Cert (0x4001200100400000000000000000000000,0xc2840420044000000000000000000000000):=⟨k 8 17 0x1514b53021620598c5509e9598a5cbb542ba33ca5aba12b3723daaddc9eb4db8a10533daa39c85634c7af221a357b923b5557835a7a35049193278b09854c3679d6d148f3eaf062a6484f56e5b6d84f56633da2cf055871a6db4e6e892c790a34f0eaceea867961548434dc8d0874914d166b64b7490c0b7572a3c38432b4ea4a37585a1ba40f1a15629ca71408674f1d3a9590524f02693408d58cd6a353a66b5405e16c5d24687b7ab853da148bc0b42a50221aa68e34f0788d1f2e90e0d364c560586dd3a8da6d1752d2a945d331d2aa7c004231daf80084d4e49e260e6e0c1ebc288581364c5f741a61da845bafdf0b75e280b1a20ee86bf4e30f2d484dcc1927d06845415975458aa105381b55a93⟩
def b346:Cert (0x400101200100400000000000000000000000,0x44040420040000000000000000000000000):=⟨k 7 14 0xb1ff583c212b0b27cfb255e21424c0c42a5b0a58d6ab0769a04a029c35292c95801764abca59ca8d62a1842a17e5f57a9b0048555928336ac66da83353c66f0f12d58b37cc0528a0330b⟩
def b347:Cert (0x400001201100400000000000000000000000,0x44140420040000000000000000000000000):=⟨k 6 10 0x8526fe9f493385c3c9914f19e22372b0b05ab704c6e66933b3015c9a87c027182cc704ceab3db735abb255b642372eaf11aa6053⟩
def b348:Cert (0x402001200100400000000000000000000000,0x44140421040000000000000000000000000):=⟨k 8 15 0xad44226f399562b19ed42d79caef066b9634b0852cd64f32cbb7adeda9932104b2e558b06b3d2d405cf3256000b2d56780b6a63485cb67ab2c32f21904ea0db4342266632cbb7c26a0581abde828c99aade0db57965d021bcd50149c90e09c285082167ce73c0c8c42589560f106190aa08c32521631244a1864cf7234638a456cb219f369b678510b1e75b5a68512b63faf8c16cfe1018b0cb1fc4e5ab8016d4e16a9abbb02840f9faa16e3⟩
def b349:Cert (0x420001200100400000000000000000000000,0x46140421040000000000000000000000000):=⟨k 6 11 0x2d4150eb34c8349405e13b572621a6a96a30056a20c72d402e79be7c0d00f42ce69003cf6b528fd24c419f3ba⟩
def b350:Cert (0x400001200100400800000000000000000000,0x66140421040000000000000000000000000):=⟨k 7 13 0x26dece1e2c4666a3c5e3cd6e7541389bd4bc3193394af152c2c18cf965aab5713578b3599983e70e9234561373e7a9eda1d831ce7524ccf9d504fb3c372d368d2806e8c2085045278c90b1ab0a82f0e6d0e0cce587ccac11a456a6084cfabd27cd4b⟩
def b351:Cert (0x400001200100400000000000000000000000,0x66140421040000800000000000000000000):=⟨k 8 14 0x4526ed4163509fd9cae269f772d49d6a913249c8d2ca93b31652b57ebe28297244b4a266638526f27a126d260d3d4e96db559ea64a034cc6f9fbd5234f7234618960af4412b39bc966e854a639cf928a07cc87d9aad86570966fa43cc4f99852f06083834b7cbad6a615414c1c26c231488aa1ab05266637c8b24828d4e1897a9c3c0d1e7c2087b709a82c76626e925d81a426eb31a97f9b0347cbd100184c0f9e5645838e11f36dba798ccf5e3ccd46bc0d3ac9f372ff3f549ea1a797d3331e4a6c7d18e15ab0a48f98960d8126034f49f3cac368d0ceccd2c708f9a5683⟩
def b352:Cert (0x40000101200100400000000000000000000000,0x444040420040000000000000000000000000):=⟨k 7 16 0x26d92b2f65d78cdb6596c66c33f4c940c138525a325b4fac9249e79f24a5cedf2b243c333c1a31ab309be4349b5686aab9cad0d69033f54a6e30da2c8499d8b6499c0b8706ac4db247cd294334adf65fae224e9d5a5039d28d79512aafb57219412855db7536d96f1809eaf320cc125494d36f25878025abe69b689d57c3⟩
def b353:Cert (0x40000801200100400000000000000000000000,0x444140420040000000000000000000000000):=⟨k 7 13 0x767d4294e630255ebcf88331a80d90cb280ec1a9cb1694dc6a2a002f035e25f683141b30929d525674d17561f8b00b63c116048140cd3a633436d55974b034a6239cf5e0b60dba530da9462c76bb30da6dc36d961b7c62325a14ec1083c4e294eaa07c3⟩
def b354:Cert (0x40000001200100400000000000000000000000,0x444940420040000000000000000000000000):=⟨k 8 15 0x15921d19bd81e7059aec1a319298f2c53e475d2881e68520165530348d34a60f4b09a344b706846aa4e0058ab107355a634b025795f2b1690d38c5608f37876ac4d4c104e115db6067992d97d425fc0f9823575f506d925964bf36c04bcc60f961e86b35d9c34a6a5a29aa000d4fc327076921a946bb1a586192f81a02c52d46a1dba3d60178e5a0435a166715ccaf2e986692a1a42f583ccb340a9d814694a76a8279a25000f140c659a05504e733ca100a97992b6d61950f3423e78d9f4cc21a163540e16aa076f0e8b85366140a51aeabb51a424a60a7c05b0010051b2cb6ae0ecdc623⟩
def b355:Cert (0x11200100400000000000000000000000,0x40444040420040000000000000000000000000):=⟨k 6 8 0xebc148b3ca3cc004a582b8db9f64d294f839fe91a05766e32c88cc692b97978434a5c13⟩
def b356:Cert (0x101200100400000000000000000000000,0x40444050420040000000000000000000000000):=⟨k 8 16 0x5ede3dede01cd36d704f09da5728669325092867d9f2563556d13ab16b2a1592f8669a01ce59864c9eb24a90a285a9242c8192122c92fe598c116f24b5c3c50f13bd2df2435e4acf32696256596d469338b3b5338d76a624ba19a65700156d338f10b1add38a8a2e1ba6cb056ad1746e96a81ad7a922c0800944961cfabe49cd06515972b4abccb1e05258d16459e1413⟩
def b357:Cert (0x1001200100400000000000000000000000,0x40444150420040000000000000000000000000):=⟨k 8 15 0x63e5242a13c294a19ed5af24bdb6c950cd6bb6bcc76f876eb36496acb04c93b2db7c379af346897890d5041dcd76e97d002c14a3e60fd5d7c818edd2b54bb7a1a5359b25442c158bd280c767c36e629a0273541e004a8c12d4928759ca679a4b4ecf875ce56ba8de95f69a27ca484989c596eb90996e94e1c1325b3dc78b50a344dcf6f9012f3a7d60f68f35a4ad56e913104edb6d6497b92533da97c93667f99e250449286634793cd2da713f20cd08c9c33dab34c82c264a46b66629ae490b38704fab⟩
def b358:Cert (0x400000001200100400000000000000000000000,0x40445150420040000000000000000000000000):=⟨k 8 14 0x54aff240ecb4d84202f3da8322bfcbd6c5593215ed44aff257d907312df2c37232aa0c6637990cf040e60e95831a62c693b32502b125c2d316059864c960ce7c11a059576a943165f0dcb44929333da878e6cbc11787ccd6e8cbd5f609a1130c789f7abf81314f33da3cf876b3c8256f566b568c940b319675987311f244ec9d64504ed340badac1070b5fa09606a344a530e63914a5e2086ab14bed4fdadd3c6ab2f78aa8372801ced7cf146640c5a9064ce1606edb2c4e85f0d6b⟩
def b359:Cert (0x1200100400000000000000000000000,0x440445150420040000000000000000000000000):=⟨k 8 15 0x34f24f894a1b9e69804c44a534aca96b128c3573d0782677b7135967b4f6c32b84db50d5e248ed50311c24ab582ccda5071e46473d9502d6dcfb2197aa094c96e938c14090b031656b344b59abc0a364a5586ddd988e098e7956b14b90964b8de095423d664a65e150307664b4098b59be5a454958ad04acac76a0058b14b0d4a67c4ad6b19a44d5d97e300a5d452cb1542b0b46cc12d50304a0d549bce486d5e311cb3e1c3c128b7b31c2f3933ccda94c956fe1b7325ae792dcae16987608de689dc7a504c9728a9c39029599283b209c1e6f011eb384b04202cbc96d0f272cb2816b25aac4ae59873⟩
def b360:Cert (0x4100200100440000000000000000000000,0x40041420040000000000000000000000000):=⟨k 6 13 0x14b820b3ba64abcce55121ee3884b3305d306b85b0b549f085b5565faad14b21cad9ee9aa36293a5ba1a29725a2d60e45b62b0749218916549058b3⟩
def b361:Cert (0x180200100440000000000000000000000,0x44041420040000000000000000000000000):=⟨k 6 10 0xb92ae003539b4e07452eaf3327c134db24b509f2f3305bad5242f320cf6bccc9f0b6c2903059ad3⟩
def b362:Cert (0x100200100440000000000000000000000,0x440c1420040000000000000000000000000):=⟨k 8 16 0x529f24847246b3a5a353a9674b67726d74ab4ef2a45a03614f3a2936bb299bf43472f74854b631ac54f96aa4f662cd5204810a1dbd69635ac79da8b7925ad4c55d27036a9635c64ebd914847eb03420ad52743440d2775202c0ceb51c2614a58b485b4caa066b0332cfaacb4ced6eaa4e595e5b4b492d96f52b2e889d2c70db5485f96d08d6b0db0442f55b4da961d62a6df681b54baa52426dd4aab6b15104554b4c59f0ca6cd39702c4b8e23e292d619040bccad78fe86bb55a607c167f963ad664f9fd54d62c86038615cbe061d9fae73c1496db4da84a4a2fa75b65d56594ca93366eb7890f42735c4d5275b65f0967c9152182e00679913a915885b2de105ed78c92d1d14858b4cab⟩
def b363:Cert (0x100200101400000000000000000000000,0x40041420040040000000000000000000000):=⟨k 8 16 0x15456956f4ecd8c2bc95701daf4d69e312baf72477cb0c0ac4248eeacc30b525e3840b0db4535635186dda5a70ed6c5aad312d8b5cbd2d2b4f4bb5f6e53719d5c32c9d028d00ac756b412ca9d2f4f598ad5a14dda72a2d212cab7347bd3d4db7526161b7b94514ba1158e16c2d1e7a5edca9e843a9aa43a292714715f2db38ed5115d57d98ed21b5cb2ab498b04cadb1bf34869e3603b628689c9a694b0f9cadc25154343e4ad7181603⟩
def b364:Cert (0x1100200100400040000000000000000000,0x40041420041040000000000000000000000):=⟨k 7 14 0x65a943511e04a022a17b7cb2f28481f4d28358ad4a03259154a5467723e7930568f9b7cb32bb54190c368e44aeba6508699f36b1cd096725de59940486fa5723e09496899a8ab22d7d7fa953d3d4a250a2b107cbdb35ed6bb66ac894e8b⟩
def b365:Cert (0x104200100400040000000000000000000,0x41041420041040000000000000000000000):=⟨k 4 5 0xf54ee59d194d29b15b571b74f6452613⟩
def b366:Cert (0x100200100400040000000000000000000,0x41045420041040000000000000000000000):=⟨k 9 21 0xa6f1ed359138845ce8eeba2188c8d5644e40c0c190488e18a3af4709d3a7109a928bd4e8eafec868bb90d166e38b9a5a2d399b298a46aaad72b46cea69d72c936552d7c3b240eadd6c05ae6c14ad1d68c19ced74c0da92992dabe0ea4bdaa4e4c5433a53af47493e116aa06297367b5f25cb12adceb821ab908ea520e74551d75b4ab29590cf6b15af4dd69b7d009aac569d2b364fd7359a4696959d3628865534b4ce9cab250b2581a4dabf180cead0534191c1a2a81b2606d643d9a9419ab4de9c95a2246beafc690429a64fb39532688ae06d6d5de51357c5169bd19253607b5c9784f869b2ab49af4e1d01315a304928d7250319bc749b03ab0616529cd7047a12dbaae75089a6bc66cd1d3a4b54d68e1280a8946b121103daf129dd16dd304a7548daadab84c0d69873⟩
def b367:Cert (0x40000100200100400000040000000000000000,0x40041420041040040000000000000000000):=⟨k 8 17 0x1f30073614bd23a44d9211a4a752969c34d72cb15b6484d483cc33040c36e8bac062514b9a12d42754a41540c0f885e2aac79799361a509a92aa4bb49904552d6993271796370db3cf4ac22f14d3fcb8029e2137db559d7c3f5ebd38d42bc3f5101b4684433864b8765b2d0aa5265b5a94935ea90875bd3058fa53e08e163d84cfd42859f087e5da558214884dad32c7223232e0c0b0bd4df388172a07c21d82292e9768c11ec0131f4a04235ae948e6910c302b180ebd18adb6aab8fc32cb8edaa4e633616d5573b2cd223466be44b68e355cc96c3381d2f11a587e109b2daa4e352288ba8ad1ecd0640cebe49f108227864b1750dd4f2c51344b1ec01253e1a2fe58774a4cab⟩
def b368:Cert (0x100200100400000040000000000000000,0x40040041420041040040000000000000000000):=⟨k 8 17 0xe58a84569e1bbd8b88e5404b8683163764c57c32db834aa38246cf18af08484eaad343a9c96044568d920cf6b0520ac09aa4122a72e1562510b848e45e189758edd115a07a74982608872f512d162b4f5475f5efb6d2234655b5ce4e8a8d54820eb6b7a674e00e516c1c69c2dd620f8894265983a53a5b005e1f6e17a22b2c8f25479a3845729c419a3e103eacc6b8e05504fd21b64ba4da61ae0965134ab7a6a582479c3466744560920c34fc20704e4f508721244ab278941e655b59ac9f85b454346a237a61cd73c20855c92abacf4d769d32c8a609bd14b0e6b3⟩
def b369:Cert (0x1100200100400000000000000000000000,0x40041420041040040040000000000000000):=⟨k 8 14 0x23c404c3c200ca294a186d42e16eb360cd4a22c736b7a4d63b7e9c044a0c6be9b3481d7a53b6c73b9fce5b65d564b7586cc96cdfd4b429ab58d14d2ae11e250a34dfacb2c19dedb28ac96cdf001bd51b117a1b22be9bb92cdec8aff9ed6437dbedde9d5045a0ede2d11c29a0ce6b5dabb6d9f11b3447076ed74b78929c5633629fcee40ca6bedaaf59e177936e7cabcd6ea6a06d66b2ce96c023fa7eb406ceae4b⟩
def b370:Cert (0x100201100400000000000000000000000,0x41041420041040040040000000000000000):=⟨k 8 15 0x52757b439dedc46a39fa46806b4eb558558cdc668d53579d735ae57355c13f481c57c96813e5858f3f489654b4d536b55805f803aa74625c362f13d5374be551a56980cd8a98a3668f0b7dbea25b56a9b13cf28e5280df69b3464344a6d5096d362b4675f57c96675e94bce165579ebceb7a74be95a557b30cad08723a5a473c4e24c835e24d985e24d87ddf8844301fa826cc2f131c3610f46eb568ac2adf334f4f6b⟩
def b371:Cert (0x100200100400000000000000000000000,0x41041421041040040040000000000000000):=⟨k 8 20 0x5ab5eb5e28f9a6556f9d12cd28f9b24e5e62b47b59a442906a4a1343720169813258ccaa2b06e8010c64c57d5c6d8a84e13137da55a0010d925425058336bd9b04c7bb0df19c362b7a7e96a13c0153d3598a75e9b56c23c9685dba07bed5da636ef71afb6610015b85a38ad12a7a6b30e6a9f2613d272d574c28e7394e3d704f0fab9c95ef45491d6b8694e954b95f397a71cdaed2fc625ae396639833c4ed6100c5683347359b3⟩
def b372:Cert (0x10000004200100440000000000000000000000,0x40141420040000000000000000000000000):=⟨k 7 12 0x332ea214b2b6b2accb82241c91a532280bb2e937420d365ab0ebb492d9e23562d6b94cb14f375c3b12d01212b3a51a7752584d7ae0be10846eaa4ca5a6e74ab56593304b82a3a8bd122f16494b474e159b53⟩
def b373:Cert (0x4200100440000000000000000000000,0x10040141420040000000000000000000000000):=⟨k 8 18 0x1ce56d780395a1488ec98e60928522326639ca2a5a1165f295085261973d369312b2a5a44d92d42aab0d08998a540b311af39daa41c88c2709564a400e5565ad387c53228a6c5293b4ea734648d4e2b791a9cf2293c0d375a9c3e6aa9c524577501b9ea6d30b2ea4820b68b15980c19ef74ac82bdb045608cab91b15db629b9a323996d022da234182cb3aed48b88769d28d0415ad840e4953921ad13006a70eb8af9459247cfd406b1020580d56c1068e9468982e3cca84774a5bada04dcb6d967539a67995226d4e644bcb2408b50ac8eb821a6b94daa4d59dd2e548bc45a0920c3f0858e0ecb11bd3⟩
def b374:Cert (0x4200101400000000000000000000000,0x40141420040040000000000000000000000):=⟨k 8 19 0x397923cc8ec3c0156548b43aa0831488fb2fcf3d802b51055bd2d6c4734670f64428ca9e9c945b80478a0821a67c1e6ea8b446ab87f034d54f9d0c2b0498b0206809baeac8572118d00b55025ca91067cc06eaa5e4f3d8004028f834439102729a94b3240f98d00b8204c17811eb375a2be000d356696eab46146082bae5b6c9494cd32acca6af1a91405960a02c2962362fb21931c288d72f482eeb⟩
def b375:Cert (0x1004200100400040000000000000000000,0x40141420041040000000000000000000000):=⟨k 7 14 0x39589abad491a8df2561b1cd0251a0e44635ad524288725b58ed2cd0b9e2358bd228df2a91b6d0ee6ed68b1c36270b37565b786bc0e4564b68e1cda25b634bab108cdd992d761934a9294a192d1e504ae942a808c999e60b9e6c41780c1a4462a60439e85d2e06a2059a822b151a7a5d2852cd8ad56f011d0ceb⟩
def b376:Cert (0x1000004200100400040000000000000000000,0x41141420041040000000000000000000000):=⟨k 8 14 0x2a05694a753458bee929e4de69d2b3a1a77ae5d9c97d7237e837fe64b548d02a2ae95875a73f54aa00b97a4f4e4ad749bafa561d7a334952d724eb7670e97cbc52a6162b4e7c9f20e63a467493bf875345a8435c562b0ac99bae95a6d6a7329a356b7c667a2bb498ef623345bfcfebb5f17574727936aff20372034a99851ed4a65b5ab84567b46869a0c96a7096a169506af95294461e5a48540999ae8ed5c9810a870f2b⟩
def b377:Cert (0x4200100400040000000000000000000,0x1041141420041040000000000000000000000):=⟨k 8 16 0xe4dd4371c95507ca5629526bced2296a526bce49337a69972308133e4b524313cc73ca35a01a60f9d0f7256639300a0cf9fadd675d87578c9b21d7d5c6df2c4abcb4b8540e3fcfd752e958816b35caff375e101d7c3f1a84d420227924b414d2569a93b24ed522f329be026e525386a6b34ab5dbcae3ca92f86597671986f69a1d1f0b26d7f94bc41a5cf70549571d8608f6bfcb82a4211c3e510ace0f4c99e13⟩
def b378:Cert (0x4200100400001000000000000000000,0x40141420041040040000000000000000000):=⟨k 8 15 0x15648f0a9d82382a10404a1c0e4b42685621d984db0272ad69a254ec5e6f34a949da40311911a1f55286d82d13e7b98a6add82359b61c88525959e4cbb1633a96be1bad463ad6a8ac3285c75263325bdde19a2d5fc2d6285c1056f4d970204a0aa51a992d5ae97c6040941af960f4125f2d852115a51d9a9799b6053b74a3d117a3b2198260fc10df47194a52ea6afe454795ae4918a0a767c3a4f1d28d5873⟩
def b379:Cert (0x1004200100400000000000000000000000,0x40141420041040041000000000000000000):=⟨k 8 17 0x72d8a9e0af5633529bcdd6409284c1fc53cdf68313934aa81d5f2d627239580067df18e4ef2671715a26370e35a24cf96bb3921a62b247cdd6d0e154150129fd619c140d758fccd533acf4999f2d00db400bdcf17a9c19e6a929d280d02372e93541434c3f11aa530ca508c6ba48883c8b53541583a4a53818a91557178c87a901e06a48730788f043bad6693313e08be928ecc816dd6702d69f2e9282119ff187f9d600474919c006fd94a081a0566bf785696b213e00d39ae5140bc3b379a3db01a42c01233868757076f0be5cd406ec3afb9c5683⟩
def b380:Cert (0x4200100400000000000000000000000,0x41141420041040041000000000000000000):=⟨k 7 17 0x65f004137c988c78216c4901680175d596bc51598f629abfad9409769d60d7343ef73d99eb60965c1643b9a535cacbab6186d46e9e25aa99a315a0cf691450110250acd715a7d481ab4a6b96a824a5d68a37b602804e65929bec2a266159e6d9558a4978774d58290aa6ad1ff3⟩
def b381:Cert (0x40002010200100400000000000000000000000,0x40145420040000000000000000000000000):=⟨k 7 14 0x164a9d829e0ecb26f3609d650879ca4a8e6bb35e76b4028c2c3b7e545f2d5803156a68ca85479a247ba17b5d66c013b7aa0be5214d928b40a8754037cb50a8690b552a8198c1478e4c1c5042b6a82885bd3⟩
def b382:Cert (0x40004010200100400000000000000000000000,0x42145420040000000000000000000000000):=⟨k 7 18 0x66d3ae2c5ca4deee346acf2d54c53f772662c6e60354703aa0340cbf22b48694c6e1d509e6b3678556475415982f1f2401a63e084e06f084c1775d162b6982cc49336ab7ba3a7b5a2fcfa720d10e44c086a90b00bd4ab3076ac0681505bb33dbb5442c014088ead5449208e88a8900d3b57e0b000a803ac769174159a66eb0a76a84e9501482eab⟩
def b383:Cert (0x40000010200100400000000000000000000000,0x46145420040000000000000000000000000):=⟨k 9 21 0xe96aae0b226e05a1333dacdcf9a4635099b2a9f2bcd36c4d3e7a4bc26256ab569a6d52d47a9c3f91ed15b2fc92b81ab4d583ce33d942257eb3ccaf2cc60d8ef3dc964d439a4cfb3a4e36c754eb14099ca7cb72d96ab0cf3c651e795ca678dc825b6a0a5f0c1238d226ab0b253ee2cc1072b4a2660301ad4c2f2ca34a57e952eb9a35531a34561f3eb057814c574b00b354200282a182e0cac56b3621863e49f37bc1345a619905c4de1a67cb65a67f20582e86e582bc52dd98abcd82d26f9703686cb4c795d9ec8041c4d3eeacc19abb7d10598447860e9a57b59664980fb8a9cde2ce8e4ccc06e09269703579b2d49b0cf818f68ab61bc7b6d6efa3b255e0cd5bb952f7661d36db7524de6e882c55150ee4766882ce924daf36b0d066d5528f1355b403d149d2a3d182c76704ceb⟩
def b384:Cert (0x400010200100400000000000000000000000,0x40040145420040000000000000000000000000):=⟨k 8 17 0x31354d5c96e0403592ddab5e00cea8864b024b954ae8dff985965e8543c2c8f2bb765a929c6a6e7e94a7b4ea42ab3a62b655082f804ce069d634896a6b98bdabe0c36989446f1474c969f36f3a52f128c25b15c0c26a355461d206df540cc61b33cae4009501e4522b6ee7b62b81633e4dd6d6396213c7855c0082ae94033aa167d949a55aedb2c66f1f6bb5c19c3ac1da15b15a10f8d4c1703cc0857435ae406a0221a603501f3ba92c3324d461800859853⟩
def b385:Cert (0x4010200100400000000000000000000000,0x40440145420040000000000000000000000000):=⟨k 8 16 0x293aa5b4fd0c66d675cb30c3c8141351455575ddac59bcd5e7ad76573b4d1e948275419a12b75ed6a58ed5276e8aab6798d352c18b56087592fa221a4244436175d169b688e9b5aad22a3f86d129694eaacb95aa25ac580d4a5d789320988852376a5683574a75c5699422643315a4c15422ace98211199ed6a056a335b22ac76b926a2966a77da50a8157b58a13533a7c973f1d2ed4076ac286792aa0e425758b36e70ae983ec7ea7524a0d4dcb13f5923f2d98162a0445da80ed609070921c73a4a817860632292328d1d1082c168b1cc120c69d2e90f189e68b1cb81b4356659921a92217260bbae978fb40a858079a650a19d094af311853⟩
def b386:Cert (0x4000010200100400000000000000000000000,0x40444145420040000000000000000000000000):=⟨k 9 19 0x132270c8d38f2b944655b778769b35ba13866838ca859caa10f04f75802b8b1aa89d28bb0d9c13a6ab4e61900842ae7420a62473516dd755ba8302989a2d09f0d36d14134a5964b51566979a81d0847ea6a03e0e345110484e0ab3a66a5994d0add04c10419e1a8cb214cb22ccc6b92ef1e503e250e9a57a9b9c94aa816950947668def5ca9c19e1f134ca50e893529755bbecf0e19a2de382c1680e8891aa23a253a1b8cd72b6e76981b438630d5e29d32604273aa0a62ca505bbd09476956391080674f41d68b5721242a7c0014d92004e9481b24015095d6aad4212b75fab90063354e6cfa1bda92485ce46829ca989260c50847031e68b77902d4845719122af498c69c2c1f75a118bb6ec55a967c6c1cbc15ab579490d0b11a2d42bac1e084e550929d0d4b⟩
def b387:Cert (0x10200100400000000000000000000000,0x44444145420040000000000000000000000000):=⟨k 6 10 0x1cd4bca9c08442828e76e7736cae6a9f9455c614db9af33501a46b17b8ff28cc28ab42be957352f93420a4875964023658d611307364796e7736c979a6db23add9c13⟩
def b388:Cert (0x6000200100440000000000000000000000,0x40155420040000000000000000000000000):=⟨k 7 14 0x3a76856952732dabccb69d74a6dfc39102f2d3f84259af865904ed385e7843a6b98cc33e04cc11e010d1c80a04e4466cb554407b01a19329abc03c7904e524ce52fcc03455a0590c17c3906805c5ca40b288216e2cb⟩
def b389:Cert (0x4000200300440000000000000000000000,0x42155420040000000000000000000000000):=⟨k 5 9 0x972213126d12fc1142910d68b56a154f1acea0b⟩
def b390:Cert (0x8004000200100440000000000000000000000,0x42155420240000000000000000000000000):=⟨k 6 9 0x166d8dcd12176b608a4b160aa15290cd64b62cad36f1ce885a59ed953a6bc9522e1c916b048b1c9c78540e43ae0b⟩
def b391:Cert (0x4000200100440000000000000000000000,0x8042155420240000000000000000000000000):=⟨k 8 20 0x54c09413b73a5ca109353164289e4cd954201aea6d842d221e2a38a4b79b345e6d317644da2f8858a5e64491807f8c0c4b542c59f34bf792c31268fc21fcd7e1669a71765ca9172894171b5470b78b26709125a42a5a43c60b1652d267c5c304ca933a9afca2c5874e86b511499aa4d680dd98b139daf3268fb5fbcd0e9c2d267c2d5399d7159ada5b15daf32f8030c92ad7a4350443f549bc16b01a259668f4105f8f06df0a96bba7c96cc86db2f8038cb0d3996d3bc99c126bf7be133b9a8c57d748d7604e67b5478c175592c1e6ce99e2a7c5f4b579c14a8bf52aa5fa1bca8e8c69ce1395a599f035fa89675c5faf2891333a51a6d13ce9daf86045cafaf8dc88309b092a2095c244b85a9c12fbe8af344a58d68b4eb41058d3⟩
def b392:Cert (0x4000200101400000000000000000000000,0x40155420040040000000000000000000000):=⟨k 8 15 0x957592f1e670b21a99e652d3b31021afd2eba982fc70ab504438ae56cf24fcf3b51002466e5baba6cf05f9e54c834d3235d860a434cb547119dc868b02f59aaade204b98ab677e78dc54d618d3a6a77508c02ed468c2ab019ac30e8b275400847b32dad56c36230b2a5ecf6bd4e1e0b86816ece18236556158aa53920883079a2434de6c12b3aad2d1480e5144b6272b99b0cc71a434aa82fc65b7ce44345154e4eeb⟩
def b393:Cert (0x5000200100400040000000000000000000,0x40155420041040000000000000000000000):=⟨k 7 15 0x63a22f1a212bb9acd0d099b7759b3c35ae7b4b8dc22fa4cd701a779925738213a2eaaf34249cae286939109a9a66092492cb2b5c0d8215747a2d1a32210af4ae142b9f57ab5c8f384cb224c7965cb8ac1e124a1866d3e8c7542822115f578c5e195a05634f36d126bdad66cd50ce14da043e1b7fd296b25543d2e145a53⟩
def b394:Cert (0x4000201100400040000000000000000000,0x41155420041040000000000000000000000):=⟨k 6 13 0x1f947484b10ab438b42ad33b5de4cbf1c492842d16be1ab4da6e4d133e4d0823005edf1bda7cedcf66cd757b35b9d4bc8a7b569a0b4ceb⟩
def b395:Cert (0x4000300100400040000000000000000000,0x41155421041040000000000000000000000):=⟨k 6 12 0xf5ab5d09b342a18d54cee781d4251755b581d856084f1be6ddad5355e13b9a39a084ca6b9f4159a661834ca6e716a082b6e79b68252b0569d79b709c3f5f084e6b⟩
def b396:Cert (0x4000200100400040000000000000000000,0x41155521041040000000000000000000000):=⟨k 8 16 0x12dba24d4cb4e56d66b52bf53572376969549ced26b7abd1e6d8210d4e703609a34266bf9a169b65b54b44e7f96acd6eb4b4675c4d3ada4e0add19ab975432e89425a8cf89ab5e6f94e377ee1b2a836dd6d3da85186cdad1e6d7cad253d1b24daf4085e65b76be84261b5390360b6aa84357a0eb9aed22128d352884d786c5a3a468ab68e9399a890d12d5a67589d11b5639baaa1bd684845e68695d2b0eb8da75b5e8c39f8d25b9424236ba648d2135558ed7a391bf419ad4d39acd42b5bdcaafad01aedf2595890cd11e935784e552bf55504d126a0c90f6b15b5525b25abe6d3668aa5af66ed109d5a2a8eb9adf28228cb68bd03b529d5053a6aa4b69a15a2a8eb0e7c3⟩
def b397:Cert (0x4000200100400001000000000000000000,0x40155420041040040000000000000000000):=⟨k 8 17 0x43c1016629a7396a728b74c310821ab6baa2dad5490ae1a5319b44ecb4ba759917e921e1538eb35a4630dc885543342b82cb6a14536f2db04a2d1767541423dcb01a22d01856b289074b0de281708823359a8415a53b2fd3d495c123495c96a0f69aa5092bb563346f5a7627379bd483d07aa076273451a0510608494f1ba0015e096a162382597a02680420aaaa50a4a6b7c2800a76725c39ade6bcd74bb0c6d47211609f3b02185541505a34348682b68a2b048d4975fb535f2eb34cede15a0e55688cc3eabd2d40ad29a97e912b3e92295a9ad29c52ebb35b58a6112f165e336b59459d3⟩
def b398:Cert (0x4000201100400000000000000000000000,0x40155420041040041000000000000000000):=⟨k 8 17 0x85bc785bdc023aee6ad399b743412c3e98535ab91b1c6ab2c986ba50b759d6092a6a4af26e969d964cfce3759d7ecdb99eda645272d6991585b51ad25461308457a98e6b9d3dabee7d5d248be8688b4d6ebc634b49161b683f1c1d7d785c53a4801a10d8be29f78d08b0bf4df3e9035699428bff2d590d29b2fd781a14d7e0d0866b7968083a8a78592d6eed5ed629da4a5d2b214af63d4fd2eadf2406809f1a66e8c9fe707c33da4b74b592f86a625c2ddee5a5ac4ac36ab3c4f2e836a9133fceb0abdaa1dad82034f0ca3412f175b27af9e42895d634d2e82cd12a094bcdad6675c2c2a1742e8975988e8b⟩
def b399:Cert (0x5000200100400000040000000000000000,0x40155421041040041000000000000000000):=⟨k 8 15 0x4cfa7c7160348645f9a0832cc120a781b784d7e9aaf041831645ea4742f5974f141e1f960d7afc2d9314db6f5413c50588e1168e1fcdf6611041c5c564a6036c534e7e48457164ac297c754ca43e2e1a132c96d1ede280a364b1592eb31a72a1b44a09864492a0be5a063e1759a897172d8cd7ef02e57efc2cb3cca9a6bbeb09bcc61f4fcc1a1dd694a59bb8ca2a4250e08590f9453431572697b9bac8b9c8d153b069a53⟩
def b400:Cert (0x4000200100400000040000000000000000,0x41155421041040041000000000000000000):=⟨k 8 20 0x7cc1066a73e225c21a4af7504da69911a3cda84e95af4e714134085e74b049df8a0875f2468e40350b89bc515a109982426adee5a67c61b4693c4a089a21107c3a4c51086a84b66e34ea194099f6dd1b57262a150213e2d968d25507eb6869ccb6e8564132dad4c7d0405b75988e1a23b1fb9abb3c67b5d914d66ad3970cd10883e1ca914ab569ce094c39a662a28b98276b6c78d134aae1a7156e8e2fd529f994c4ec12d670b1a13834c5697af3a82c5509f9e38704f5fa7e6e62be2c87b92cb1f4cc3285d58d187c91a7085abc9af53acd070b544719a410b11b4d225ca2d22e09aa4898784e72b0922c8313c7174be1895788f5245e2ab8775865298377cda9788e1dcd7894ecb⟩
def b401:Cert (0x5000200100400000000000000000000000,0x40155421041040041040000000000000000):=⟨k 8 15 0x16df4c56847db8c561585b596ddac28aeafd3ac0a15c3d03522bba8a6a9d6452689cf4cdff7de506422b7662b680962eccd44b0ba4c53f4ad02b79a9cd29b4dda659a76689001b8596d02e088d0d2d0449c8a7d59177c685f14f89d84109fa62bbb22b01b14000be9e3628865342b29a2b4312c2d29e299c2fd294eeb467cb429bb8adc29aeab19b14fbf08f6e145615e94661b5d9844385c2aa0a3ce13b069ea6aa73d590f0709e5266ec95c2c36a57021c1679f0430aebe5a4005ad82115f81a1ad8a4ad08ac698594de015a0e551bdb3d2d40aea929f73⟩
def b402:Cert (0x4000200100400000000000000000000000,0x41155421041040041040000000000000000):=⟨k 7 15 0x16d5ca12e9b9d270fb3618750588ee739d1dcb2cdc26526e8461714fd6a121874236b05e3f0525070421d994d425a446f35a84ba094cf6a10e97284f6622924dec841d213471273ab7cc553088284715b293a301a84d38ecd56b125509e2b10820e81539ed7e9ee5b0d4407315abcd096494e6b⟩
def b403:Cert (0x10000200500400000000000000000000000,0x44155420040000000000000000000000000):=⟨k 8 23 0x59d28ddb53b9660ae1969d8ae46855102cd386282a09ed7530dbacc349361569b8749ea3e0d1bbc2345e688d269c2b4d3985305cfa00c93aa2b4b8572608cb0c29b77466db598bcdae28ce0c1324ef3bc434da211c6d12a1139c16794e6d20f42413104a344a82c09ce20600d00c2c085ae66cf3ec884241370499c81414e1cd70c137268b41531042119f2dd24659315bd5f96e79b5b935f0c59c28df462ae7661cd0a5a2f1c1811ead460577212e26f5389a82ecb15b69ac9651366a8000a267790ad670e92998a8a233e5b45e8c3998de1d7ad0576b0da0ad339a27dadcbb59eeb7b8662f36844d6894dda0a6993084d66988ad16edeb43023a1a64b3350484d168d34c988af4b0655a8e047acd4b⟩
def b404:Cert (0x4010000200100400000000000000000000000,0x44155420440000000000000000000000000):=⟨k 8 22 0x30d26f02d35ab5046040db5b9c353b15f2420a54ee2703583913eeb39b05f96dd7f0289cc0769a9d4ae401d0d4b6a09a414f03c1059a26e9122cba12cd6ff058030e70c11ed800209cd6ab5334218dcd32dcaa0e7d983e6b29b085304440fb37dd8261b4f905e0313b6fb412a708dcbeccf044d74a05bc829e54e13d0d4b51dae082e9c53d3369424139af52398023ea51e8d146923429c2af168a485d0f55e2d2eb9a19b61b39bd91034722154eec347339a8542b26483d286bcbdd6dcd668361cbbcd0726a7f2b50d5c98d70ab12b2b018e759429585d7c9825a11c335e8ce9a6596dd377b4c14db688839a778bde1b185396db61fe7acdb6d0d32396605775d25381414ce6b9352cd6e9338cc28f9d6674d16851d1cfa4d0f19ac167c3⟩
def b405:Cert (0x10000204100400000000000000000000000,0x4044155420440000000000000000000000000):=⟨k 8 14 0x3536c134dab4c5335de7869375275f47c1268b3859072d4468e099666ba2ed7920dc07c0a8b21cc5304e02ccb33582445a9d712ed4415745dad822658a675c40726b478ccb21cb28568a5c2b5003d58027cb0ce9d57f903c4d12f925580d13caacbb24e6082782811568cff2616bcd04273251161d5a75c9a52e15e5ed52f8614e55d46b259fd242ad2c121cc974f3afc26b55a8c4e59254e965f00a6935a93904e02cfab⟩
def b406:Cert (0x410000200100400000000000000000000000,0x4044155424440000000000000000000000000):=⟨k 7 16 0x1ac309bb540c6026c9c92092ba4b41ce06889aeca26b9fa54204d28358175bcc124d5b750209b7355aaef302e99bd91560413ead4b9db652b8255999f04424c6b4a5853a485268599cd0daac51e33b3045e331c54edd4ab05c37334cd2f02ba9ce6dd3735af9395c40a03045e5d6e4259d3⟩
def b407:Cert (0x40010000200100400000000000000000000000,0x4444155424440000000000000000000000000):=⟨k 8 18 0x7e57953f6671682a1ca506d6afc4de68072cc61bbcd4b1c8d6c95ace9fe778558331bd53c31ae4ebe79a586d5aee90924d26fe5c4735a048dee48201ed800cd47d955d2ec96b198abd1f349c15609718cd1c17693e764e9930f6b77c60333214e024d520a403e77554a3ec9d2c8991cfb274265a4f814fb20cea806936ca7ba26c8f9dd15799816415ea9098cd19b95bac1684d1c136da1b4290445b3df2b266699fc9378b03969370256e378904a7d05b2d3e7520ed3d4e4d16ef279e974b82e8f88b53bab9e3932b48560f6481c905b8f93753caa6dadcdc6cf1e899d5853943814eaec9d3c66b5f0c36d5630283342904d16af3c4d575051c6b423⟩
def b408:Cert (0x10000200100400000000000000000000000,0x44444155424440000000000000000000000000):=⟨k 8 19 0x13b7470f581a65069e8931b882026550b25d2c94064cc39964b2ccd169656ba4a2b9386ccdcb01ad4600971c792414114643d2518020c5504123304f1112738ee49241208af4beca122b5b91ca0909926397270dd60b1175ba418395a322549147cab40106aa43860c6683085892e3c16ea2381a96637871731ae5c053ecb9cf104f825243d569f76498d98e2eb59bf4b35f9eadde79e612b478c52fcc660b858a64894ccf520181a7eb726a9722520f4be52ae1a34fecaf3e4a002725d58e0cccc39674cd68cd5e0089bc5a455c6de26e64cdd50baf1b969b86eb57fe5b98e44842f33a764fb44802ad51ce4ab10aa0048aa09aad8270d4b0a7d9662d1889ae4a78534c9810b424eaa3bac00b3⟩
def b409:Cert (0x400000300100400000000000000000000000,0x54155420040000000000000000000000000):=⟨k 8 17 0x25a3dd9924278e5d895d02d68a17b1f6833c3512681ea42b4609e7942e3f2619ad7c94a083ca0d6f3cd0d4c0daa484b0e6a3854682108e934152c1537cd0bd4d539625da90f0e4b59d31c9ad25cb12e9214e4b58b3c4b705274f551a530459d5f25d9adf3596d4232d5196d508ce576f4a7545789f7c022a82b55464505216aa95c42106689c2b9dadc4663351904d36a8dbe2b72d550f727a59895d09d48cc2836c574365bd91a450332da0c8a9dbb451a5304e6db20f3eac73824861d9cd6a5ea558b52a8583d9002b8761a180a62488300ad051cd60a95f04a6484f4a5a5628c12830e60b6308878c0a11be8d312455c1cd62a158af820a22b52f922cf4b⟩
def b410:Cert (0x1000300100400000000000000000000000,0x454155420040000000000000000000000000):=⟨k 8 18 0x47520085134ba014a4d1e9214f4ab9fa88850ba5c0db5b6ef315a9d8962b14f3529a6509f9739c4a9d9bce7353b45723b3cb11b9679c2feb822b34a53253e77b689e484e7371dc260a15c290ab988c79dcd0ab9b8782924572a07e082721521492c8782325426aa010253a1ed7737c8f8221e263c25e20574266b5cfda253d28260bcad4d012b93e51285c8807985339a37b9040f742ed5c49353c3911680f142d66b93c10163cd1e51715c3e1cba647885853a1e8dc0e0384b2482a1e97d5b2d9e39f4b82b9b6d3e25096bb325aa1cab3620b427e5d11d214423b3d2e4074a695bcdb6eed456f3679d2a535503ccf24826a21213a1a299a1a2dc0edc39a5728f3eae6b⟩
def b411:Cert (0x300100400000000000000000000000,0x455155420040000000000000000000000000):=⟨k 8 16 0xdda8c56f427a223fcd042e195b8df2867055827400053b31531a9419d0d343812da3b8d2a0b056a3900909d96a8494f2b65a944bf4b79a945ae6b05f107a020b3080d03b058b5d2d012ec7b010697d58aa52d7c0d1074955b6adcc69daa5253aa5185214e9a2ef7aaf279b43e01b7832da1b8d15cf0a25705bcd73d585b5abab0ab82e1fb60aa9474439a00108e99a802cd53962cce6bb17bd5596f343988c145bc37650b542720d609d152d4610129ab12b44851cbb5156a82885a21461bb047958e46b9820fea5cf5e6f9a6557a3769c1cf6e70a2c1e8179c043964adca1da60a70b9f4228155b54234014ecb25a3d25588a2372c59d2eed56427cb66396cb479f507312f6b⟩
def b412:Cert (0x1020200500400000000000000000000000,0x54155520040000000000000000000000000):=⟨k 6 12 0x352672a71a99e212866abcc33053c1a39302cdc0e4ae7c395a1c1298e50b8d133474a73598df107c9166b930157a9c3b51c6598275c1b97d5867ab000db00082531a2d3⟩
def b413:Cert (0x1000204500400000000000000000000000,0x54175520040000000000000000000000000):=⟨k 6 10 0xb3529688a08a6f04a74831098176a9ccd5280f4e620505daee4876387159ab84a83c698224e44bb5ad00f29a07b86a623⟩
def b414:Cert (0x1000200500440000000000000000000000,0x54175524040000000000000000000000000):=⟨k 7 13 0x40d8273d885726898b134426d36396c62428022e670a248731c08ac72be303f35491004e62a449c829a71586d5a4d2f1c635de69686369b6c362736b1a779b561e425836bbcad233b598c56b1dc623⟩
def b415:Cert (0x1000200500400000400000000000000000,0x54175524040040000000000000000000000):=⟨k 7 12 0x359af4f9c85adf0812f8e8600560956f0dcb71da99279045fd6a787265982eae15fb81392c396399ad9986783942c16b5fa7c58203c9c84d5e75de86e5e9062538165cb9acc68b533f7a30586c8551a298f04362c56540bb0e4308a042345e1b96db533e7d1129a1166e011cd6a9d184a96a00c0bc5afd7821d0f6b⟩
def b416:Cert (0x1000200500400000000000000000000000,0x54175524040040000400000000000000000):=⟨k 8 15 0x18970c463f161580231a43f0ab496b3325bb5ad0c12dea5a5ed5e7b484314381bc1292989362712bb33151a6845e32d31b2ddae6bfac521cf292706e429b0680cc29ad53e0d89c5034d4a8727636b28efb1144e349ad7982d8025ad1480d0c6c5ee798342cca705409e96a53420d0199b7540b139aa418349a7a99bcd980c728108e19984da9202598e482c56cd21731e015a0d0c128ae3308b85b5b968b4a6f52d6034a63933a2e311a33⟩
def b417:Cert (0x401000200104400000000000000000000000,0x54155520440000000000000000000000000):=⟨k 7 13 0x767f36008794049a9955e51e263c125ac691bc9f3238d0a4d3c41e6b5d976b81c837b50f20caa3a1b118391542a1a8c87b5a245680100123a4562a24c40ad52045400542b8a15b402ad62b12d199b30b⟩
def b418:Cert (0x1000200104400000000000000000000000,0x454155520440000000000000000000000000):=⟨k 8 15 0x354a1024895389797f9725080558a5ce35f2f02a125ae8f048d202c90c02855467f4e18a86eba1a4092a81e2c480a946603c2cb26a03b2c538983b2926f94484586da9caa5082c89797cbb4e1ca4442c40caba2c52028acb44dd33714b900718d79b509b9f2090081ca85785c13b48dee5d42a23b4b922d02ba1e08cabf5100345ab405043788a545be5c1528540118f3acad41010df49aa0a802372d478c540c1b60b3f07a2f864b7437a2b9ed4e93f7b0bbdc8868081e162592b025f2c788944a8c86348b7015624892ab512f0b54e1e400743dafd76b8ada388f270a27cb59b61ba5b0c35d8756b1c8df411223dad46a9dbd686b95cb811f16b0b0192b90ed8015c565dab9e82051f618b6c5596d4dd364b5f0e6b⟩
def b419:Cert (0x404001000200100400000000000000000000000,0x54155520444000000000000000000000000):=⟨k 8 21 0x695a7a63e17a72e8065ca85d54ec12d43e39502ac55a820096b466a857425929d2d4476ac4c20b1e619e221028b35809191ebc8f814812a8588e564998db4f9f02874cd5070913e0b0cc0de70ed5084f6a84c20be03ce79929d208c9c2d62f11c23df46a5478c5fc362fd2034cdd6b34821629a3f06d90b3922ca82a21853816335ba62eca10f33a423de820c338a1783753270cb329925a51c0d26e04014d798ed8a49a6cc2fa6c50b394e8a2d1d4b17a942c26b1e135cb428ad66c0d4729f2e556544b56a3dc0281ac29b93⟩
def b420:Cert (0x1400001000200100400000000000000000000000,0x4054155520444000000000000000000000000):=⟨k 6 10 0x1a68377151124d1a6d20031c91e49a9c32a1ccd59714cf33e65352a68aa4904db786b59670215d0505784150e04d333⟩
def b421:Cert (0x400001000200101400000000000000000000000,0x1004054155520444000000000000000000000000):=⟨k 6 10 0x94b70ab802579edca3317a92221759666bd48a44bc6a012431cc158e2bc7d8a380944de14598d123e7930a76ac1c96a1023e603⟩
def b422:Cert (0x400001000200100400000000000000000000000,0x1004054155520445000000000000000000000000):=⟨k 8 16 0x16a8006812092ce6e1d98b4806bc4cd1186c2c80d24190f129c5009921aba1edfe54fecda6e94d2d7b9a33048d0532ccd7f4c46cd12b91c694221a1fe4f8544344d0148539a5e0d7036089786b5bed2cc8c3676429c975ce52fc107cd0cb5d5c999c39491392c256242a4404e4a1de6854ee024236a699922539cd33c66725c23de390445b63c088228e1d18e6e9284a82f3bcd066635dac17c1c37688f7974cb440f381bc0790489ae5d79b1740577bb934b860655b2d3209254aa0c5324c46c1771d410198e4bce1ad74592cd2f9dde66833a9c7032238f3a5163b406d171c1edf2d0110dd62b0542e999ad1f0970416968ccd4560b4b149f314c739609b8c068802c08179c0d825ae2b0520220a062b042133804717f9661d39af0b⟩
def b423:Cert (0x401000200100400000000000000000000000,0x400054155520444000000000000000000000000):=⟨k 8 16 0x49bc482527cf018d2ac13a200788e9d94190d6b558a552a837aa1adbed9a2701914b5aac936d4c1235dcd25ca8262a04a1076429d86cdbaa0d9d90a75ce4b047962aad501cde2f01cde23e725daf0e2c0291e1f70a709101033aa218d1cd22e2b4c90918cb23c1241ad765aad2629c37415140ced22029c3558b3b9b0435f65b32cc2c8be2814798a9ae2ed227d046702392afb51940580588e5a2c24c45cd40e20670e0023a55785d299da8242011a210111b17748ae431bb4f8849fda2d4161ab8b06a490884f345a873a60f2dcb1cfa648c759320d709e6842cd4e11dd2d713c4192709e60a1381b0442207cee8e983b3808e84231e6092cf33a52c907823ba0509d0f6b⟩
def b424:Cert (0x4001000210100400000000000000000000000,0x400454155520444000000000000000000000000):=⟨k 6 11 0x257ca80804d670b6105c270bef6005ca680d496120e956829c3407bb7001510c18af0a9ce8bc7fb850c6cf359b3ff31dab524ac7c3⟩
def b425:Cert (0x4003000200100400000000000000000000000,0x400454155530444000000000000000000000000):=⟨k 7 15 0x129dda543c124000599aef740e4426a70a8087cb6282a6b0bd5be575342a843cc6b65f081800421cb931ca9c736425801674a07d0436480f2721aecb7890239aa3002df9680450b6a6737c00ba221ad1d019251e6a339b84c878571b4582142955176296c0d78489510f1421e7033cd9f0b47ba726e42de53e52902a9ce58e4f9c110c32e484e46a7c3⟩
def b426:Cert (0x4001000200100400000000000000000000000,0x400456155530444000000000000000000000000):=⟨k 8 13 0x267cf3240d720f2086b94897c0182322ab524b862a4b25897298262420cc1056e48035e134c8df43d22c12f82289f40c96a82086b4c8df43810cd70bc27158309e3e53163916193c64906384c1d0e15049fcb459e10966945b43f107cac178926ab5c81535831ccd050e9cac10178418d634c26a7764a6dc29212e0b09b008aa7331c9c371a64a08b56bc390d7c0e9dd78801cc07260e192e0421ee259f3⟩
def b427:Cert (0x40001000200100400000000000000000000000,0x404454155520444000000000000000000000000):=⟨k 8 16 0x9cc0304ae433993f5a1cdca8888b792b2f4d96d355aaa20a573809b5368330a45639f1c527e1222cc6996d823a4278bbad2b7572665ed4a8273b3069cf2e86b64d4e4cdb6e736df8ad33bc313cd368d495d74381b09c231aab702904d09a6d1a53dc76b9d9a9de385a306639ae4006e3cecfa147c31e91a160f3aad368d0531182e34901f1c873802a798931eb1b6830f9d974962d2b5a2db90b800829fe6ab16761d82217ba33cf348f925b6d1c98ec6932d6e70d56d4f46b912fbbf94f9ad7c3⟩
def b428:Cert (0x1000200100400000000000000000000000,0x444454155520444000000000000000000000000):=⟨k 7 16 0x5b58f048b2484b42025a86442333705b408e85587126c084b50aa09af117aaa0a61b4515c95d0d0295ccc6985a6a49596e26952134ae7339827a9422551ffcb2dacd855ac9679ba4184982ab9b2cd22819094e614d4b2cf2240a64d8859b7304c93290da955826c9388029f0f19240e925c2e2bba0509d0c4692f88147c1394d77aaf8165ab8b2cb6290a623⟩
def b429:Cert (0x200100400000000000000000000000,0x55155520040000000000000000000000000):=⟨k 7 13 0xf35390c0c12540cdac271e0053464ed0ca569ee4034c8b5c656829ed70db9acd2a92072f7210e1d9f1e6b9db894a2dface1c0ae613b039bcd0a4235dab139cc2f32bb50e71c368338716945aecb⟩
def b430:Cert (0x4000204100011000000000000000000000,0x40420040400000000000000000000000):=⟨k 6 15 0x27227a5413112ad6544041a910d72bc12968aac8b9aad5365b60de492292c29d2f2951550b55f1c96c2ab24f801334aac68352fc61d53b3⟩
def b431:Cert (0x204100011000000000000000000000,0x4040420040400000000000000000000000):=⟨k 8 16 0x2e9e7372b110b81bd6883530aa6f35cfca79a2379ab4fd5d90b6294050e8dc5ad2896c0a5a8690b0211f0cb3d4b4d480aaf602800676009d987396689249128f1235f9d5214192418a206b5c66182b52aec6d5866010ff2b4fddcbc31e8ab47e7812f941bff1440e4b8593c92347e30c0a66950158c9234a65851bb32e77b5bbc26b904cd2e4e1bbf5613407edea12d1a1a284320d38e55cb8495765a2442ad5edcae6893208eac39a256f20aa85e4b95a1096084cab2e72a354deb8d57b439be4b9ad30265913d2a841066ad304f570906fd4091155c214eb994dae14d066141489556b344feaecb29b04ee55e99aef040a7d5f4c132509b2cb9a2ded10b4067d52ac420b9b57cac45ccbd1416c18e14b989609716b51a042376723⟩
def b432:Cert (0x100000204100050000000000000000000000,0x40420040401000000000000000000000):=⟨k 7 11 0x49ab79535232741aca68d4978953524966a1412cd9aca86bfa71943da91932684eca1011565350475cf52097261c9013b389b5cea7a5edb4daadda3d26b257202576ceb59a810a6baa4b3f14d73240cc268910da2f84be1168cecb⟩
def b433:Cert (0x204100050000000000000000000000,0x100040420040401000000000000000000000):=⟨k 8 17 0x84337594b4637ab46af349aab6cb5a66249694e5a6cb82625ca801a02acee86b755a755a3a623e4b86609692d4334ed3a42179f0cebecdd4258b4b91a75c5235cf97565aade1897b94035cf99584d12a62d5d71c528524b57564e0b91a74ec1197329bc0b8bc3e16578542335b134af4e6a378675cb309b079646b9149eec12d140645ae12591a635cace46bbae14090846f4ca6a33100c7892b365e3805da35aed2e11096b429a8cc69a367a33926281159e038097d5aaa1e0f8c6fbaff6f1d182302609b27e78659c594296bb2cb99674528cc09a13⟩
def b434:Cert (0x244100010000000000000000000000,0x40420040441000000000000000000000):=⟨k 8 16 0xb486528d23e97f494a912c410d6a7cfd719104302d737c207cdef3490c204ef11950bd31ad8fc40bf4d26a9eb8d6bb44705faa8dc2da9f2a312ec68be188278d2d5d6bb6554eb90628be7f50454c92a0009ec4b5aed3a5cdd6b9a628c6b42e1588275bf12a0882a283bca569adfcab484f4c6b5dab7a5124f99d7ea7585a0fb255c322574b5927cb40d1ab29a74d41554a086c3⟩
def b435:Cert (0x204100010040000000000000000000,0x40460040441000000000000000000000):=⟨k 8 16 0x32d5bf2846262809aac13d5d3335126ef2ab5d5e166b629d4d5f2d0cbf950f24b588044096ecc66c1392b5f40caac67c97211d5e27f223ab44c8aacb2ece6b64a2419d27a94caac66e85bfab9da8cda3b30e675f4d0655167436d909368c6a6e61b6ab08398130c824a8c98d2f0081346809c325e388cb2eccb2046afd74e4a49f5670ceb9670af79a55b14eacef763cd42761dc2c6437951194bce580491a75b56b9764b2d6dd1f041d4b1abb272b656d86d569267668a15095e7eb659fadaed8c5e4b0b3675dad107c9af4c91b2cdabe1c644b944092d654d42ca535450eb856a617a395112ac421ab7630d5e68c2e470985e592f0b4429f8541a3b304a10055bd5ab063bd4460d31075c0cb9ae7368724703a1d7b3149d03914f54eaabd5e1a0b9bd3⟩
def b436:Cert (0x205100010000000000000000000000,0x40460040441040000000000000000000):=⟨k 8 19 0xb33589ae72a22abf5824aa1c3d225b7314b7166e8b2c4f11d5dd74abb93514459240c16bea5569587c100cf19c65a87cacdd32179fad8557e963c66b1ef88c057975bee09623ab3ad52c2afc64af572adcd6990de144025625724ebb52aed7c2d70ac7be356ca040183537cb53eb21b7de4fc2c4f04b17aa947c1e3894a1d6b119735cae719de7ab29a24dccd52ba8a841737a62973dc2d0df891313c2de8711cb3⟩
def b437:Cert (0x204100010000001000000000000000,0x40461040441040000000000000000000):=⟨k 8 17 0x5da843510f5d6904767f93bc09d582daeeb4eac2763735cad3a836bb36e4b3f1becd5b256484d742597a3ab9c990492b142765b36efd206b36cbacd2a12b2d69d2d96680a5be16a73b6459409649714fd6fb3a844b272b4ed2d410b4964536ad179569d4843e596995a7a07395068417c95acf964f141424621d99e4c805f79e6eb407921889cc05a7a30b71ad36d3473f4af79a2d04be52add8291281f289e54ecb2f93c9baa260b7495da629e8c36d93567597314bd0ebf9a30836916d7284ebfb994d021d3d042106bd9b269bb57b7ee14dc2db9fe4435166a0e14890eb5c1496a56a0986ecf368d085e011abdbc8d6a9a72ce6b⟩
def b438:Cert (0x204100010000000000000000000000,0x40461040441040001000000000000000):=⟨k 7 17 0xb5448130c6975234e9d9f5c7028b3b6cd134e12d4066c9ba44e8fac86176a4520f83411ab87b559f54f8d4de90beb5cc95d653409a4d7db0eac8b34eb86ec90d36f834fa4e3f347018739b2709099a626559c81103d04379a430a4a16a7d93ad060b51385ecd66c91d056117365bc014eb066b91a64b53c28a70b418ecc39ff3⟩
def b439:Cert (0x100204110000000000000000000000000,0x40420040410000000000000000000000):=⟨k 8 15 0x1896cdd01be160ad9c2e8ba5b0c116f824eab61b3423b94b60451757c247f0f56104565366a5655698900373c2d4b45a3eaf6000a6b4deaf0b0e68b6b6430d1944cb40e0cdd3d474b17ba6d5998a644030b2e6e92e6a539748539d428d45c51aaab43e269d171725cba6c34b9235cb5353ab69a6f88869b0ef68329345970e907ea41a80c421a00ef6b777dbd446073ab61bdc522e785a8dc6a9fc15688181cef6877c66ca0df3345c13d50e70a593b80e0d60b0922fac78ac12156dcdf354ca80199644883b9ad374b738eb4967c370818a701c36595db6da675639373c649544985873eadb2aad7f97240aa04824b5aa80cd595699565cccb⟩
def b440:Cert (0x8204110000000000000000000000000,0x140420040410000000000000000000000):=⟨k 8 17 0xe55a1069114053255df5ac270d2b1782528ae7fb7083965d5faa570ae72f0aafa8198589c251cd7137a867e24d9a812f96abc25028db9c8c93b92a11196ca55dab69aec7eea37ca84e6aa5420d4840adf2792a11e6589307cf2499e21d9ad4920c15409505a11e10b556a3522f3c410df254f1bb346f90a7491657f2914976369a65e88d9d1e5b66868a25a52288f0b2e60a15470689a2a8d61f9621a6970d2942049b4d124a2e08b1e16635c31f72e088cf1260cd384a41887664a64425af5755f984858a5ce16312d86c9d2b92d4b8504a917129878ba0499a884a41c91a8842c738ad4959508b1cb3⟩
def b441:Cert (0x2000204110000000000000000000000000,0x148420040410000000000000000000000):=⟨k 8 16 0x25235c89c2d027c6d5d91e185a71e30b5570d435fc1a8f04698d69f2e322ccb94cf194386370cab5f64c2d3532a00dd54f2e61192d0021fa4c812433272af9abc2b080093f08ad641ebd4b812e0f8d54014d476b90d4cf3e001d67cd4685ea34cb24a8c8628c36070b8644951d170f1ad68374e1151a84b8978b194dc49b7412335a75a2f8e1478731da07b1e0b98cd9bc56d148db2c43ccbd15acb9a8cb32dcb8a0cb4565a4300b941ae4b9b4543c00a352d0b⟩
def b442:Cert (0x40000204110000000000000000000000000,0x2148420040410000000000000000000000):=⟨k 8 18 0xe553a1de6b572c874b521351b0ed6c5089a818a006cb42b448b97820d4197c36d9880225a785b2803bd5509f04ad18e578094274445c969699d5004a5729f3cc62f9eb5ae419b812609c23265b6362c174006a66a74b442f2bd4d80a62f14450a01cf1098b3c6242513d49d6196a2150e52d43ccf0cf5af878905990432c2b0969a299108c3782f20865a56a5c285301e18f272a079c26394a1a689aa520d5994df2e1412b69aa88cb9660a246c954f0ebe034d4d0d546bb1ec316197232cd58959a2e13055c2760d379a65952b12bd2d96a280f2df2648cd134c958d89824c9831b2497e230686461bd68010933c035216a37cc4d7e2131a213e4a803465234f4b469cc4b⟩
def b443:Cert (0x204110000040000000000000000000,0x42148420040410000000000000000000000):=⟨k 8 16 0x4faab31bb6d71a5d5bb38f248dbd7e30c7b44a3504c66d5304c97823256fe1cd675ae456c97b1bcb3598ef3c35ad143c189525f94c795e25bba284ddcc625c8f5668a8964b69a0c6a6090c538de120956dce5344de180e6bc9abcc8e9568aa49f2c13a2c26f1289c7c6e0d12b9af066cd7a9a3c195504c66a100aa4933ae9401242884560b24400069d2802a1f324c9197236b0540491a030cbd480dd9ea991f109a93e2100493c2d4b⟩
def b444:Cert (0x204110000000000000000000000000,0x42148420040410040000000000000000000):=⟨k 8 15 0x3650bb6629094384a56a7c6680d252d4b3c4bb14f9aaa2d359a55a00090a6bb374d50c96b46c0932b91b2d44fba114b0e550ebc6381515fc6ce9c8032c48a2ff2406aa9f4d0a8afe031168becc9365c6952ce40d6902ad665f0c14058d5a6741c95b47fe44aa9f0d39f2ade359555fd4768545192d7e0b5e2a566ab44a72e59ba4cb82de6a9595c8c46c8da6e4d3b74262ade65db6c91c2de2433dd9f0e169b3133e54561459066ec5a74ad41e1242849d0f1400302a2979e1c112b52cf2c3121ce6b18bc03a42b06296d901c2a99d683⟩
def b445:Cert (0x8204500000000000000000000000000,0x40420050410000000000000000000000):=⟨k 8 16 0x6348e0853d48b3b5a8464997ca34d86e35946805a9f19258743bcb6d31f96ea95ca5c08d07db7c964635c0d1f8444359985e1f9b59966a6724f81a116831272a95258e753e33199d4f0d86eb0af961996f3651aec1a994cb02666cbe0cfb2dd6861624c36993a8530220ea430b2292f94429f0d938551c3b2349862fe0d24599669ce45284708b0b41b2f9d95078e2fcf198d04a94324f0c4bc88b61e8cb9b2f88487a923f80a7c9238b3c51a09251cdead86cbc7044f4a61c97a36893966e60b825828500aa92b1024c269cd32eaf530a44658d7c94ac420de9c2b0755a524a1679970942049c96a67947e4ad6e1c814c9ce95b6d5a702341cb3⟩
def b446:Cert (0x204500208000000000000000000000,0x48420050410000000000000000000000):=⟨k 6 12 0x1037cfc5d1c3a0e026ea686e12b21aa736031167941c296e59d2e528d5cb966cb641d5054b2df2e818f164031c0d12bcaf15e990dba78c216747572214cbd53222d6b⟩
def b447:Cert (0x800204500200000000000000000000000,0x48420050418000000000000000000000):=⟨k 7 13 0x9ac42aff46c1da0cd06bed2aff4445cce97294a5e16cbf414c86c70c84424656a7496210d22ca9a8f327544b95251c552489d22cf8653785e4eb066e9249128cb3440ce46142cf9071c68fc7ea65c380c02e11a31de464c495701f8d626237ca8b78e0c9e35506230abfe7c6c422ccb⟩
def b448:Cert (0x204500200000000000000000000000,0x848420050418000000000000000000000):=⟨k 8 16 0xa901f9ca2aefc62e0092c47e67385e994e08b32cd641ab852ce892235ce978583270528d7310171a96eb2cf49475962439cc88003395af45ce96636c380dae73296634f45da745cd2d2bf19a4050700b84ae59993acd54f2e1d696f42cc0d0e4d3d31ad72e7b9ed09e383188da9964ea82e41b9912b53f95b690a160c6d41184d4a7a7c94a0e5e64929e98d605fe5c0f198956017084d295aaceb36379facf1c332c694b0e989b26ce95f8c76ea9d28c3bfac778a21aa910b294a5e2a896674c4cd54f3a0660596dd12c9bf8166327523519a78251914bfadcb⟩
def b449:Cert (0x2000204500000000000000000000000000,0x48420050610000000000000000000000):=⟨k 8 16 0x372c5e38d445aa64c5c29e821a5922f95f9a8d36fa33276a594e1101686a643049f14bc883824faab038059f059acd3e0168c064348faa02a9462c15a6df096835aab43e7aaa44472f32444ad58392e605ae6429c580c03c4b4da07ad6f5a8d23c925c51faa52b0468df8ab4cc79933d8bb539605daa6d627e425d8f321c7a170e699670bf5f2786b80916a8a0d3de68340faa4468b40454658526948b8090e6b4d1cc970cb79de438645c5a6e3ccb562b52d3b1ea870e948c8869736a11a5c6a8a68b11a9460585893⟩
def b450:Cert (0x40000204500000000000000000000000000,0x2048420050610000000000000000000000):=⟨k 8 15 0x1d91a11e642ca91110d38db568fb9972005aaf9fe80884289116f970435589ee7ce24418974c0987a923c29c96aae183542b532b1385a0e30e2832c46b86ac2c0849b2b2996d58404a07699629cd40105301ea409942b473245e16cb5294f1cc8d978601472ab5df984478032d06e946508a3026aec79903d96a37b180440883576a15be6cb191a9616f5a2f900c37cd110d14e68bf427ad117caf4525a820708017a3⟩
def b451:Cert (0x204500000800000000000000000000,0x42048420050610000000000000000000000):=⟨k 7 15 0x1993acc9d18d76a9488a7aaa584d06aa6f8c346142c5da65f0c73424ea474a3c55a19c1a1a57053ce6ab1e99d2d1936560cb25ae549ebc5b1e66494e6599167990a7c36265364396299d6bb932da1e29912ba49919386a5d24ceb453da6a891896e9161d60cd069acb3a499de99d526e920cea590d36c9cb259a1913c5058814f15880c51c9ce6ad312e722475c13⟩
def b452:Cert (0x204500000000000000000000000000,0x42048420050610800000000000000000000):=⟨k 8 16 0x314ab144bd8cadc2d117c570b52cc121cc5215f40a4599a8932bc55aeb5c8f566ac838f4ce69035d1c9d1b115e264a2fb4c4006588d7084d4b4da1c65aa59d6cb4cecc0566091a8c9966e39074b35e98d26d6a3d6978ac705d18516b649f3e1c2b50f807219932fa30a42824dbf801aed33c29c31278903907ace6c969cdd769c97824840e1ad4e1d60a24163d5813c36ad6741b4e9cbf592723752263991735584f584d0198d72001c7064b190451dbbcf2cd4e9981cc14c81982b8c018d32724d4b456c8b028645add74bacc95adb1b9609918266f96070ebb5b14841a427c19759b0e5e28d18e246a33352f86a3⟩
def b453:Cert (0x40000214100000000000000000000000000,0x40420450410000000000000000000000):=⟨k 8 15 0x65f0144be001105365d1ccdf044c700ea44c0c80093c560010b550a7ae46d11508f01a35ac17421585501bd1562989aa5d9700ae4a02c0564a9dd48c6af3876147590491649f180d19d6ca0be3008917841a10ed01e089942b04b1664ef02d46f582f9e148bd1c2d8c86caca0cc169df4599f1a07ab044a395512a45997258ed0a5cbd10f2182d223a20f4950a2a3d119cabd0dfac4127eca2ed681411110366c3052020d3d4208416493a22c0ac63b4076b74600312fc021270922d96c66590d32411063ba9920881d58cc8028c8ba2229fc4c902a5a3a51e8dab⟩
def b454:Cert (0x214100040000000000000000000000,0x40040420450410000000000000000000000):=⟨k 8 15 0x7a468a84e592a50c0c3970fa4a9bb98c4b34f519dc955b9ad7ea416b2b65f11472f2924110596d340802022651004a1000c2d143911640b504365e3a85aca94bccc2e17a5899521588548223335a0cc80002fd73254c82d124029e546314a9f3423b4ecd295970c8bbcde647a118636b98c9a52d46a974e254fc6aa24626493ee4580419d6891529a508c621c0d7395232c2f16af0044ddc148bab5af56d30cd22b2f56ca6b89b348cceb4488ab0270a03862f860b902c09c64ead815c106592a8a60b0ac0ab0bb5f03582de10405bc0199532045ad3⟩
def b455:Cert (0x214100000040000000000000000000,0x40040420450450000000000000000000000):=⟨k 7 13 0x62b95071d7f074b5e8ce135ba904e23106832e0f4eb3a31b1be58985801c9f20907e96044d5a1b8c9aad76f5735c8cb29c32d157f5032290940d36aa474586dc2c3996d6ad1ec2cf56c9aad929c46637065516dc24668eac399d6396255f279006451074d06551d70a05147bc1c6e77a0e8b7db14c2d4b⟩
def b456:Cert (0x214100000000000000000000000000,0x40040420450450040000000000000000000):=⟨k 8 15 0x525b9e36c8ea29c29514f43c1232289ca2cd6d11b07681f04444369a0474b13f049214445b0dd21596d023600c19c26c34d6190ccc1e21e8d92ad9b0452de8299ac09c2729e8044e66cc7681f9982e283b5e914026b9022732da45045b409b0c16893a2eabc5964beb60fb6288325fe0737da258cea05b55830d9c22474a5142502745e160b6f321e955ed450dbb4d4e5e4e9e8c702745b56d351bb2ea7eb845754599aef277f0b2e8bd1b2952c10926592f6e832db24828bc26cd86124dc84fd3d9e11175031a9698cd6235517ad1273f1ac46a214405ba786e92a118e52b4b294985120de9fa7a9f24584ddfd9830b6dd09224ec3061ad5d560ab1bb9530c240247a51604ccb⟩
def b457:Cert (0x206100000400000000000000000000,0x40430450410000000000000000000000):=⟨k 8 18 0xf9a4b55ad5a2a52a26afad83a5a8cb02729622ae579640bad634196ad46e95037da468d5e700bc56bf156b11a64db994ad7a01146391099022ae8b05aa7326ac16c128321ae56c1ec1888763041366a042a409c26de8816a8d6b54adfcc3e10c76811ab7ae5443951e4431ab4e4a31af063468f9e08843f5f5f1997a34cc32d7874a04016b9503e086b05fa222185341ba30b⟩
def b458:Cert (0x204102000600000000000000000000,0x40432450410000000000000000000000):=⟨k 6 13 0x7293409693630f1f4d475d69ad693542dee4358ed22519999b7451b501304e91d362cf95350f05a75c88a08a89d3e3425ac13cc3e623⟩
def b459:Cert (0x204102000400000000000000000000,0x40432450410200000000000000000000):=⟨k 8 16 0x3d4eb8492e781160911fae101354f80269bf7d12d724c0e98ad724be82d382a9d328eb74ade23a9b745502fc0d62b568f9c2c2042a6247cdd305b746aca2230c923524d4a304b11f048c28bf2ed5f8b4f00471a95959ca23a7647782dc2ed558c525ae54e07810b6a9d8b1ae099aefd4e97263f55a11c27547b03a6195a1201305a55b52434743b581d35c8d51704dd2cad449f160d9be6e9d11d3749f75a11c2be449813f2fe9aed1c8d607dd183a5abeb41a37b5270d98644b28b2f4fb3941de69a8eb5ca96a314c530faba5e4db8d7eaa33a6a0271953d4d1bd6aa6b566cc469b14a8b11a160b58f7cfa99ad5aa58afbb0f53a8e157ce5d36a3a70a70b681305aa474cd9833⟩
def b460:Cert (0x2204100000400000000000000000000,0x40432452410000000000000000000000):=⟨k 8 15 0x2a5320580c5401353d4bf1c2d01d66b178202d948e2505e13205dd614e178117c5222d33a81b2704cb38619e060eb51eac51b7a20a56de144549cba196b993993528c09be5386dc46d16196246539853b4953119619f1cc93ba56fe19d28c46a9848975d1f5421a9c0a68b51b324ea73c3528c0bbcd95cd92355919f158b15b35c8cb21cd54285932c09c16858ed3aea1552b11a277a0126691664f93251b1789d788a02dba7cbe3c9c116a1a9b4dba527c3128d0ba55025aa896abd0dba80e76b5a9898179b5d3d45199706a12c50ae01cc36f0b2326a7a72af4b2e0d46404e0bb1aa588992a624056b05f5449902270d996d32f168fa6126da93b53e4eb51a169937e8171425e21546656395c2e4b⟩
def b461:Cert (0x80204100000400000000000000000000,0x42432452410000000000000000000000):=⟨k 8 14 0x1936126e65466525825a975e912799ca657e48ed34594c3cce1725ae4cac6c4fd26bf1a5a5f8346a0536cf86a00d1d4dca2a787e0d08b0a4bf4d11d350177c88d458fcb59b21a8886c321da652583384d1351d6abd206c0d52ceb6a5194de4ce68753a4bddab5ba543567404f339dcef5ad4c5496d40582d7a2d148e8468598d726e0edb2e4f0dadc6ae4f735b964f4ee6b72ca4fb58ad34f0e4f52c56c9f614fc2e0b⟩
def b462:Cert (0x204100000400000000000000000000,0xc2432452410000000000000000000000):=⟨k 7 15 0x168a3987b51d35213a3aed443249d351a947aa4504a0cb04953504e5b60a99a234d3265853c5aace056a03d1fe486b528fd2d46404c926a631e587023f4c1624f332b5554b31aaa92ad72e80086abbb4d77145af15ab3a02609ca6a02df2a7a205a14cc972a588c56c51aa0b42d55a96a5904a5a90a6f95381793a958ed70b7ca1ea732e4b⟩
def b463:Cert (0x206100000010000000000000000000,0x40430450410400000000000000000000):=⟨k 7 13 0xe5390869bd4e5248210c355864449ae1c8fa6a73a6a8cb6d1714748b7e1bd3a4e1525474a2c32f66abc2298331484551604dd72840a453637a0272ccb39524101b4099640935cad0251e2cb2ceb8502593d4e6c739f1a355c2cd3656704a1609b2d1f56aba755b1a2997c3f4aa910108b19b768acb4675973⟩
def b464:Cert (0x2204100000010000000000000000000,0x40432450410400000000000000000000):=⟨k 8 17 0xb48d2d20cd76c1607907520030db1402e7585ae7162a4f8ca86c51867e9d3e32a01374f9ca8235c8d041508b2491ec4f16201624aa6544242b784d59371566bab7a6d368809c17639545c26270f960cb5a0790deb55022728fc62af09044dac56c5341a044e4521245c08a3559afab2da0cc76fd192d369aa384b335b79a2fea321b66b519d685aeda2aa709662e2c8eb74a15d417a3⟩
def b465:Cert (0x204102000010000000000000000000,0x42432450410400000000000000000000):=⟨k 8 14 0xb589468960b4b92c3acf8b9c2b0235522c3c28769d0070a24b1fcdfa112728b9909e61aeba6c3faf2f54f97451456293747c5db3ca22217046aa6ca25ac0b51a4405a4451e16c4ed20b699c83e45066e9a0dca2e3128fb314c52cd4689f45a0dca96024b9d108e928c8cdd118042eea39c9d28b3ad0b1ca8d3a42d26d128225ae95592232e574e298ba4cad8a3a62ba605b2812d0f98ede6e7dd6a56970d9cca242fb2e40588c860a05c16cb3b5b1575840016b0ef9090ea982d8a2338728ef3a6d9be5a8862f0432e7ab45833⟩
def b466:Cert (0x204100000010000000000000000000,0x42432452410400000000000000000000):=⟨k 8 21 0x16341b05cce8b93ae9c8ccd181b147b936e05a17f9aae84640cf140f05a437dadcdaf651426bb7db05896a4c841508b4c99e058ed03e2b85cf2362869e5cad2c97382e29a8dda964ad8a3ad47632db75fc5873900600d32a0d2a018035532c499666818dc02ed34192369ab4e730ce0a27323dada68128ba02669b717809e1f256997305bc2d4b99928966d351945b52c2e42d9628ceb42d16e88a05d4012a60b2e48d269b2a80b68b1a6ca04a0cb61a8d5a2a9d7858e56b284b5628bcb2e0f4cb32cef36475e8d8b⟩
def b467:Cert (0x10000204102000000000000000000000000,0x40430450410410000000000000000000):=⟨k 8 15 0x11f1bece682340fb0c28b2da070c90e2b49b178095bec9a78ef8457952fad26ff2684349b17c706a9539f590a2dd25cf462b54832047c23d53965ae70b9aa51807d328b74d8fb6870592b539c836ea2a09279b439a3316ef70e9a28040a5c64f81ddd2348599036cb119e8e2b51c4d02229ce9889d34647ea545009fa623e10d5689388c2e76442967402ff275c071cf135a05a4dbe00e2bf5ecb0e8680cd6957ce093e98510176cc1988d0db04f106311162016b4239c8714aa8c10623743108bbcd901335b64a5a0b9e654785cadfa8e032894232d41823088a141a852f13c26bb247828ba6cad08d585cc2b⟩
def b468:Cert (0x10000206100000000000000000000000000,0x40430452410410000000000000000000):=⟨k 8 16 0x12ba73805fd101a00056a4e09bac41f06845aa63b804e76a87604007aa283224e05306673538c01680c802d1a788331670a2cb0c1f6bd106002b148b2d32300935641c2e616236d9348de696a8c9a8e66b43985dac315cf9e31ce8bd48248b01e0b9e8ce68b0b36a54bb5a45a339aa48cfd42bf6507630b86cd0682ce39a8f3234a3f4f858a7740bb7408c59a6d0268aa7a33b3941de15c94bd1a8e2b⟩
def b469:Cert (0x10000204100002000000000000000000000,0x40432452410410000000000000000000):=⟨k 7 14 0x216c5016a736a2b7da5b62b16f4cce1051d8d605c50402bb5b024fa2e282185aab28930660b568933cc9223560112469853248d2684584c3e8284346ca0534ccd52e939c2dc1b94c5d398b321b8596d62e2de2b0ad149519cd2daa33a300665b7403142162582b43405c6401254026a20c15a20e02988d21a33ce80a28b1b4d4ef17e80652538a342c6b⟩
def b470:Cert (0x10000204100000000000000000000000000,0x40432452412410000000000000000000):=⟨k 8 14 0x3ed3aea0082bc25c2a283a01616abf5a3d4b0d36e105680235b1c51d8d170986821aae102d802c21a67348090936311fa647a90210434645a6d0acca9ec60585e9d4f842c0956c7a38ad76a822212b27e1769f38536502121679f082942ac57633cc70286b6a94414142a6f4a4a8d06237cea9f3d8c46a0c82adf3e849011775a355958a4e033e896540bfa0a6737eb462366947e342c6b⟩
def b471:Cert (0x206100000000400000000000000000,0x10040430450410410000000000000000000):=⟨k 7 13 0x8633b7d15b1398fd277b2de9b0dda91fa5401355a21044362f009652ce72dc35a9cb60b73652d2200658132da006842d8442dde9a2fd190110226a2732cfab3cf650a5681068858ccb25026170a9c854241e64478a0de2804c59ad3⟩
def b472:Cert (0x284100000000400000000000000000,0x10040432450410410000000000000000000):=⟨k 7 15 0x15903c0424a842c6e93a0560c4521883009e354c5691e462cfc6d1626455059b2d8c48658ad7a484ca129cca59e8fd359d0e58e6a9842361b6425aaf05ae4e499a1b05bd2d3621e658116d9a1505b80deb1715476349a658581355361968b29678af4fabc71539a288f1409924c3820146474f16c0160b4e985ad3⟩
def b473:Cert (0x204100000000400000000000000000,0x100404b2450410410000000000000000000):=⟨k 8 19 0xf2392ae0504659b28a46a70d8a37dae7f3735c9c06050d10ed4ba202cd5243c8679b3869b1472b1ca2e58859ad8e051ad51d8f0936991b1411110e92cd1a2b57648300bc5362816685af1418a156599ac716995a16d9b104d05b409440d2a1d3ca42c182580e56a10dfc288132b46b92a5622328b5182549e844d3d8500912018b3b549a358b086437e92c49aa545da9f08615c28d24d21c90562142cc19ba44a12275469a1444a5c6d525a013c2deb⟩
def b474:Cert (0x400000204100000000000000000000000000,0x10040430450410410400000000000000000):=⟨k 8 18 0x2d83269ae2c4730bf490d1712c391a2c32c93148e616408bb48d04968eb826dba0e969d00b0aefb781110e40280cd76a1ec05664fb70bf4891959d011635a4d8ae0b8d28ae9cc76cd359b691afca969b3259a609e609e99a4343e2737014d94cbf50ad95396483150f8a858d60cd26a9173325cb66146c0e380628d700c8e785d4d4efd4220aec7a110c064a641569a65ac28d08b1ac29b0b0790c81053b04385a14450a05a038a7891a4731660b4b909170e010b914ed50010b91cf0b327aaa40780b54e68c732134b5be180b71a92a648d018ed92fab51a41eaa927009c0865c1da038e60cd4689c569f351b1435a0ce39857db54f0e111005111e51b97315b1435a6c0666953cb9c73c2deb⟩
def b475:Cert (0x204100000000010000000000000000,0x410040430450410410400000000000000000):=⟨k 8 17 0x296c01296d1115d01029d51e9b4152cb1af49668d36a103176b736aa92c0a064ad42c6b01a38a9c2ac7a3100a42cd8ba574a0d46910690e0cc942b95b4de8832044365223d2583585339a35a9a2f463966208489e201048de82ccc9fac97acb00f21e64b9eb45833c648682b36e91c6a8b46434c84019547a0b37ae569049a05de954f9a048c51a0e46cb14e85a0d3a23258a7b1c2043ae14d668130b49af49668d76b875062d6aa85a6dd085e90662580d93c0e681ec610134da07b185a2462b50829a1e9fa4b9b169364b394cb521a0d963d059caad4b3d5680997019cad7a173460912fc973bcb70b804f0b7afab⟩
def b476:Cert (0x204100000000000000000000000000,0x410040430450410410410000000000000000):=⟨k 7 11 0x1cd162701247e8ce68b1394aa7f3e8c6b8514ad0d28c28aa2ccc9d8d16e9dc28135268b35180c26a951e1376b09b4cdd22cd56d50a8bd1da8b74e6f5d6426807a52c38235451051e9d646a599702b91af7a09241a3582d224d032a5d5059833⟩
def b477:Cert (0x4000200500050000000000000000000000,0x40424040400000000000000000000000):=⟨k 7 15 0x72e078607260a9c942559925cf56092d18955a1e6090af12292f3205c8e16db1388c84a283c70cb934a94003ab52d46c2709cd48e99ee50002220e356c9780588f1be11553f0d6d115304e98a66db32202d94a92599609be72e8b4a9c2df18932f8419264b8ccd75cc538ca33618d3⟩
def b478:Cert (0x4008200500040000000000000000000000,0x40424040410000000000000000000000):=⟨k 8 16 0x10dbe1518e44634cf3906887f483c427ef21b1c02f0b7345e385419d5330c895f0c8fc03c548b65f1c248bebf4813f1c1d782241ba4c25311d12f0d4938438af14be06993f009712a48258d02894915188543445caa520c69b8ddbca8c311714a5579c0d525e257c3d48848498e0ed9b9206951d665ca991c849020db34e31a3a916c3218e0d008e1263f9242b8e13808bfc8ae16cc727821ab3⟩
def b479:Cert (0x4000200580040000000000000000000000,0x48424040410000000000000000000000):=⟨k 7 14 0x9c883593990856656cba5b2c2914568ccb315f93a32e53c2473cbca91118f572b8c88d59ab6a3c565338a65466ca756cf85aa7332826c4cb6b9715a5c2a74992f1696b122b02e33198adf988218cd4e531d6a9654564346ab6e561b648a5996ac10e3⟩
def b480:Cert (0x6000200500040000000000000000000000,0x484240c0410000000000000000000000):=⟨k 6 12 0x453219c1b380022a3178e205b86a649306b809c0938c99da854726ab4c8593a304cd6b352067708b4c656b4c3f4bf0cbc8b3891002a9241881a64c0b05267404b⟩
def b481:Cert (0x4000200500040000000000000000000000,0x20484240c0410000000000000000000000):=⟨k 8 16 0x59b271a0237895552428cb39f804e8064cd146b324c927c3575235c13d49736279951a62466b60cea515ee46869ab0c9e28e58494d490c1714b5238cf2c5e39998ac866ae41aff5ea24e2c6ea033204d6a10cf6d24c9583462629be291932005b6699191a78b12a8cb122e69cc149b991c0646f8271b668f6906a61364e171a739eaef2a5d59c64cb355a617b2aa4d48f554b31ba897f0434831664c5c35360b5c395564ac8db2d435ac4c4869967c091965cc8b35323aa5e645a751ae84726bc7c1974aa48d0ca40d740c6091a3272ad78e898e56a4be5d3d68eb049160972caf5245e1724465134c025ce46c4f524439a1e32676a64c86893e8c99589683⟩
def b482:Cert (0x4000200501000000000000000000000000,0x40424040440000000000000000000000):=⟨k 8 19 0x13439e7aa7532c81648f851a20e521df0694218967984188c37af1804894b4fcf102e478825c3aad2818f83f3c6251352a8387e30eab14855304a7197ee47c1ba90c562605b962a2a54e1597c1533190d23d3894c034ec02badc1f8727192d62e4b43992d326b58ed89ae139b50160384a8cae2818d15a98ada03cbcd071e0c86a5761f8c58787a2a5872e53604b2da945acb6f082317a5a652039be53864e32da6c6a222181615c3445202f7b03270c965690de846a37618162856e5c164b516a87904e15c824562538c8166b280eb82f4b⟩
def b483:Cert (0x4000200500001100000000000000000000,0x40424041440000000000000000000000):=⟨k 7 17 0xdcc2d01a60296c1e8c2e116994ce1e45c96e9ce30f001f97cfa22f9a9cc12fc3a22627534872b2ae5c1699d2deb95aa45f457c95b631303ee8b344ae89ced6e117300437eae97c2a2e066a9a308bb1daddcb13dcb875c1a640bce64076a72f9f4fcfcbf189bd6435c102e5b312aef88c22f72e434545a01a53⟩
def b484:Cert (0x4000200500000100000000000000000000,0x40424041441000000000000000000000):=⟨k 8 14 0x8499640344fa1c2460b54a4d38eb5298ace65684d247c5c10829a94c06e17a529cd66b84cb63e2f4804a65cd19ea44484243222908f5dad11b65c24623668465cb5a9cec6a36683975cd668472109c5ead6448199a7237d1c90c3b2e725ccb21cd29d16cb7c21089360001be7d3021635490f6e044da294554c108d3580d3e2ea9fe569f8048bf280130d46c1616cb87c972b04cb35d013b4d224272a07c56f5dab024c39866c570e28592e5b34e231299b3⟩
def b485:Cert (0x4000200500011000000000000000000000,0x40424041440100000000000000000000):=⟨k 8 15 0x3290b0d3469a2a736248dba510f660fc2a6e9b6452aaf99264f24df2c629b3f88592d8207e6e59260903904909f1ea7066dd627a5d8df5aa213b64b036a97cab43ad2d46d52860ae42a126c6e5a33651237d9cf181816d26dca9be3aa114cd6c15ae0d87f3aafac7234cba7ad384e6436f96369bfc7e60be069c28d391729bbf3334ded8bcfa654c066b556ca7aa48bc52e112862f039d97b39c89eab4df740ea29e66c8a91bc53e9e657bae4ab65123afaff9aad2e6236cbf2a5d16a9be5155723⟩
def b486:Cert (0x4000200500010000040000000000000000,0x40424041441100000000000000000000):=⟨k 7 11 0xc92e0e54bb211aa48c51a4aa5f574cdb2c786dfaec6a969774f36af0eac8388c5662366897e94b11a5c9a52467a484cd6872c8268d095022d252d29ce5ab423047f940342192206368c89b5c18d0ae44665ce544073952ee6248a5fa9d09084a59723⟩
def b487:Cert (0x4000200500010000000000000000000000,0x40424041441100040000000000000000):=⟨k 8 15 0x178e594a92d02422cb2616619404095948f7201820a5b225747f5873fce88cb2d9af06ca24d5245791a6c35491471384352cb31cb25e0cd8e7571940137aa499891a53a6946b256084a0cd9a48c39ce499c3db8cd120cd6190929197325fa4a4779afa9cac9e8029062f1609472c9ba34b6eb4424b0d44b0b47f5d6d1e49336d96c6073d9b6db683c5a75ce59591fe469a52cbc7eb0bab52cb6ea79687dfa3b621272a5ff365b6cf67eaa7d9253a5aa585cd7aa1b64ed3619c21cf470e9ecb0ce175f42694b2e68cc936765aa126c1f6fb0874b7d8d51c65bec28c9ce29f5a2b2d21b072ed690b3a01269609f6630ebfba778a00c46e6dd10cec948e9c919d53⟩
def b488:Cert (0x4000200504000000000000000000000000,0x40424041450100000000000000000000):=⟨k 8 15 0x33323a851bb6db375bf7d5f4ce291c25fa06bb10e96e51111ff9f6d0e715aa40e8fd451110ea939b52239f28d14c6d9c70a6cb0966b2e613568b84cb54838438af14e68cdb2c41a7d172c839a952d336087abc0b92b5af901cc32d796691659643824e7965781ca1e6db291a9605b0a2eb2c273c02690622969cfae55cfa18434aa4cfd10e2bc5823319a45146259fc18e3dd8a7b1afb6708a02d8bacd510d2cd9a65c1a8907311a3962e1da6cd5681dd48a36235c0281416c7fd0a48fd2fd4070cd1a1a5b5e721c5a72cb67e5c94b466a98da8cf68a97e10dd304f321cf7355c8ccb⟩
def b489:Cert (0x104000200500001000000000000000000000,0x40424045450100000000000000000000):=⟨k 7 20 0x7e6284f4a3da4236d0848961cf06334ab195c1bef68975b6869573569d50469555219d91d7518d724dc3924ef68f79fc5524ea5e5940db20e6238446c5e83028270c4da1f5430b9b2d52a8b84209c3⟩
def b490:Cert (0x4000200500001000000000000000000000,0x100040424045450100000000000000000000):=⟨k 8 18 0xeb04cae446640d691ee0832a31c10c2e4b35ac3c1a443492e5e05c7e66b46bbf33245b07189375622308fa4b8216344a2f62605e64b88c20e139d8f1c7c153102e4b95a07a72f8b5f4c421afcf29ebdcb0c12e58e3227ba872560b528ad07096009ea5a0de94248304b963466e5ea5c61c0883281496c0d6b81276a24fa7e3d799726545e83a1baa30bbd6682e52b1241c25d7ce24d00e7c251d3d705f29d4123281e989b28d1c783d2d1743864b852c92e46a3d09185011b65817324b5352e1f85c126c013f4c34645ea48153060ae445b1972d28a997f58b90d22ce96be58cb96fcf4a15c9838d0603⟩
def b491:Cert (0x4000200500000001000000000000000000,0x40424045451100000000000000000000):=⟨k 7 14 0x2d6d70b65b7403c15cf7e76afc8acf6b100f01e93d6434b975c095245e1ec24b21b87bf2d5f841f2c422c2c69f58e54a845609712cca226003354a12d2d077956fd5741a7df0b07812718bd2e4e9453b5b37b287370405300f5241391400232db042088b91c4444534675356b488a09c9e701e348b0bf0820161903e29c57a3⟩
def b492:Cert (0x4000200500000400000000000000000000,0x40424045451101000000000000000000):=⟨k 7 13 0x4e744826725efb1a24073b9a8451b23c5ef01613224fb9a960a24d2b501a64994de696c8e7d754db3a34b101cac9e08c42064acb082febea6d9b0a7a290aa7a22b1572350c8435546933326e60bfbf4883d624fcd8f55fbfd30e8bc62aab891b345a73⟩
def b493:Cert (0x4000200500000000000000000000000000,0x40424045451501000000000000000000):=⟨k 8 14 0x2c6f53e9636c6c534676bfcf1229a78ccd2045144669ccd6c7735a40390534feb65ac791fa4437234f524119ea8d03bb290d1904ca47828e7f5d168df3ebfbe643800697ccca73eb467ea803ba9590d1328cfae8b8aed481264e02804e4d3548026488a76b642101448c5e904d2003fe64a4096a9c56d3538c931ddd1088afcc685b74ec5a6533a3b1a5b26c22e88a715d1689060cb638245a2dd314ea8eafc1a6921c032d111422b1973466d5b26d9aa5cea61c54e9eabd3336e9776ae38a36299ed6238208208b98a08e71452db283abc5097abd538ad32236bf52d9a254e9008820e70a0d154dd5041296993a4ca9714c56e99cf0d402291cb61aa974b639a32e68cf0b⟩
def b494:Cert (0x4000200120050000000000000000000000,0x40424440400000000000000000000000):=⟨k 7 13 0x39a3ea52b048ba49513255ccb6daaccaa0651405da6a765501a7aa3462f29a005ba469146454c8b12ed4a97c514dc937c025673369b94d3af96cb91aaead572b5895405c576b7dc16c115332f06aa1482f83364f1454e66d32e886df119158160c9e28a845a64ab9969943dc808a834c6b21a4799b334cb21b158178a459bf4898834cb2a46454d8b⟩
def b495:Cert (0x4800200100050000000000000000000000,0x40424460400000000000000000000000):=⟨k 7 16 0x4773f5e3946702d0bc22d4229ac31e00b3ce853594b9d5c8ca6a0b2e19661935ba69580f30502d7988c1910c84a5d1970e5364b4c6bdca1e091093848f0a4180848928c3050175896635796aa4bceae16d9e8911970cf18c80cc97445c362cb3bc2cab268461350092e9800a668b5012406c016ebaddd27aae9582242ad9ae720302ceb⟩
def b496:Cert (0x4000300100050000000000000000000000,0x840424460400000000000000000000000):=⟨k 7 13 0x4655bb902a575b7960bc76a00690480a9a640b1479a168b7ebc526a80b2a10d1e2166319a9543839635d2d2f574a0523a5bae16c50699244ba1456a4e15cb8112504168b4c30f9249be0f30242c470ac373f4c0a9a1431464c00bb56034c4b⟩
def b497:Cert (0x14000200100050000000000000000000000,0x840524460400000000000000000000000):=⟨k 8 15 0x45a80111837596de115dac8c5533f485c67e9c9da5041e2a95aa5c9b8c66cd216c119604e3383728463426ef57faca8acc80bce64bf4e41a5262805dafd5f0cf19ab4b2f84e6473435d3305c512a0ac91c911bf7f1c8d9115f5b65fb91749ea6eebcb63ad9155cb00bd50ae8b0582d2628cd056387268b5ce63fcb906804f932047501258b48a02c868b58264c7086cc570b51865bf345a8048c216cb0074cda6d54d22acf467019a6581391a651405953⟩
def b498:Cert (0x4000200100050000000000000000000000,0x10840524460400000000000000000000000):=⟨k 8 16 0x19ab4d54ac17001293e4a518d4b1dc6ea612b280b62c15265193d48108e920403c2b0e2be149ea4098bdcf81182a109ed4eb8560ed48e4b7c9d02262ca9e661983f3f9c1a579932720401373d7884a45367c5d63991a93a2cab05bab49265a09ffb8d926e595c361aa4f143234eeabba97340c8e97c7d0119c739592f8fa1a100ad1f1f4418b0cf812116190a222a7ab7425d9649fa19b3426dcd22d12656599665b4c94b83165b78294832d4cd3b674cc1699e5b6aa69b9abccbb2ef35c52e1cca531cf812423175d2d32f864b445d29384c68541724e062694923a2c6b⟩
def b499:Cert (0x4000200180040400000000000000000000,0x40424440410000000000000000000000):=⟨k 7 12 0x4e56bbac170d936c4e0a56be114b59b3c82f05c38ae949304dd194d8a52f1a24e749e1f5653426b882e1ab32dac5cc8e20bd4a90b014b4bc3dca73b610c46cb6c2396d6211ef844992a635b513315457c222a49665d2c112608886b4c957eac442f582e4ba5a45244391e30453559a6508808cb6f0d1d5f260f2123a5205449aa7057c32ceb⟩
def b500:Cert (0x4000202100040400000000000000000000,0x404244c0410000000000000000000000):=⟨k 7 14 0x13e742126a7d2a54b2b6261a96aec5ea54e4dd285b04e608225caf8c100945590dce19d28486ba4ab0162e6650d36a7c9911574b5816e9ce0901e418bea55896bc70a35da9b022e32878922df1f2b0ca9958786a73956709134b58b0808e14aa55c8c0d70bc710b5b290602ce0b⟩
def b501:Cert (0x4080200100040400000000000000000000,0x404264c0410000000000000000000000):=⟨k 7 11 0x1368d2d32c965b54a4017eb6ad4f3325c1387922228868d37e017a9ca16ea38ca7342f5782b213b5ee7c19012a87596573231ac92c00889582ce0b4ca802f167558c8168596d022261fac51b00fa4991163b54725933⟩
def b502:Cert (0x4000280100040400000000000000000000,0xc04264c0410000000000000000000000):=⟨k 7 13 0xf505a75d2d92e2682ac3bd6939a92901691196c4c14ab14cee435b51564b71ae5cbd52e941112566b04e6a0465ccca90c80990dd39435d586405cb843539951405fa8d7b66558202342c56a974e29197254be84e191d6c20b⟩
def b503:Cert (0x4000200100040400000000000000000000,0xc04a64c0410000000000000000000000):=⟨k 8 16 0x5a4cee5b91afb9ce45685ae4c38c7261a8c4d7317f8266ea9b50b2194754a424644525cf8266a381b4a04b5cc69ced7e849e1a845daf821be0a8e4eb6f862ee049ae72a329cd401216ea8441a988cb3947459529ac8a48a6f09a2063027334a80514852a1169c5c8540de1db34273a9eacd270090f887c272d935f0e9287953c29745d2b90854e8a22f1f5b65c9c791aa75997058e5a82c9259a05828b7721a92718207026aff5e16689e4187261933f51044d5c140845e3fa21faa9d3867e48132e0a5a844b22e2b04685b8dde5a52b14f5f341b4ebdaea6434892bc309145b2ae50bf0c3ebd52e6ac749d0b04705a93⟩
def b504:Cert (0x4010200100042000000000000000000000,0x40424440410400000000000000000000):=⟨k 7 15 0x115f8d5f7275ee48f166aa830b1af5ba222aeb34886869bf166816cb878b06ac7a4c4f5204fc651db63651a6fc21bf46c1a0ed22e83f00bc2c6966f8c0c0599930c865c86b857265c1b01676bccb5c0c58a9d325c020eb22c2dc72ac1d7862394b9faf8606372404cc3244c3980bcddc64ba58af8e6307e643⟩
def b505:Cert (0x4010200100040080000000000000000000,0x40424440412400000000000000000000):=⟨k 8 15 0x12708580b5a9a01a15a55f09a808d62c45ba02d898a468459c5443f335721a1a7a93556774c42405aae9f0fa2ce0d06bd68016633276b53409f834a2d148994686981617c9660d194c6042cf386fd62727e1534da54ce0d38d16ecceeb82d3204041099020864810ebce6fb546e4cfbcce2b16749d0047e15342cc7a34119c152bc6a8b7dacb822ba4a8c59b2e010049b4099714616e31db4444e93601681d3698222e88750b4c714d4229520f95b44fcc22a016a22b266ca8dc97008ba8e72288548ad9a2a16d2ab8cb3b34a20274b689f9c5643⟩
def b506:Cert (0x4010200100040000000000000000000000,0x40424440412480000000000000000000):=⟨k 8 14 0xb468d90499fad1547096221671a85402c969d00b0b2daa00b0886b364869812469a86158c4ed2ac6105b8a4b0ba21916392512fd254418b45212a3447b1069b5359a41038fac3399b67a62fd1fa54989b4d1a7e91a1b331b4d363122f65118d1a9b2e1e4c12c0b548d228e811ae131144cd542859a176b6088809d964774346199325b22d559f2447b98af7247b0faf4a5242b1f8200b3264b24c08a0bc1b8791e9c51f495d5204a05915ab0438e12754902d36df0a815a6d51a1649e1ac4b6112b3dca15b047c363bcd2d9232db6dd5245a5305b25b42ca240fb70b74bf38ac8783⟩
def b507:Cert (0x4000300100040000000000000000000000,0x50424440410400000000000000000000):=⟨k 6 10 0x65f093406934c0223a848899544b2f3d5cade1f8c6bcc9d749a9c31886545a84e5f49ccd6a8e199938ad86cd32f861b14d26cd45664c268978105b6d9c54d00ceb⟩
def b508:Cert (0x14000200180040000000000000000000000,0x50524440410400000000000000000000):=⟨k 7 14 0xa64965c20956f09ffc115491d6cba5724d623bdb145a2b361aac829cc33c6694d757cae4fa62477b62d226cd2d369b2857d1933ca842e06ab20b212354b9d1933739a4c4d53254485aa48a0b4cb131be78c1117456cccb⟩
def b509:Cert (0x14000200100042000000000000000000000,0x505244c0410400000000000000000000):=⟨k 7 12 0x36587258b4a5540b582ce58b31865a862d44b558e76cf495229c13e4a54f2552ac6cac78d18dc9399064b5e93136cf24cfe18b60e3551adcc576c21caa5315ab1350c6c1c939e0b5993⟩
def b510:Cert (0x14000200100040000000000000000000000,0x505244c0412400000000000000000000):=⟨k 8 17 0x250259f0cd6d345ab480418da211081b35058548f852b8828bc948a0a39e8e16c145197086dda82e6986cd41381b35c3b6789d7649901349bc341962c382ca6ad016d3519c3428c53056ae046ac59a5464db0499ad6181490d335ac421057594dc24cc5332c8b85220261b05ce914d1baa40bc38cb6d9e49a6816a18982d1065e1401216599aa556705da9d74e1910e96ce729588ce964881977cc16a73470dae2b62dd334f3ad02bd56845a2d4e60a0bcc162194441208269b66acb870ab41074ed29ce46a8e39b8dba4a5637249c9caed5a8c433a53906b86e96bb4f9f38c505c536533a010d360bbc8b24e9b7470a0b2e09ee5a807a0424cad353c699fac81d38ce776a7ac139069fd104e6d369875e97c68d4715993⟩
def b511:Cert (0x404000200180040000000000000000000000,0x10050524440410400000000000000000000):=⟨k 7 12 0x48d1616d32627ea2c224669364a8fdb4c9186fb848111643fc8f2cf3a7071c27685885d2b90f2cf4da74fd646a464f15387952324e7a9559704e728ccd6a70e964e3d51a523278b27a1714e329c5e52489c27688baf0e9faed0a7488fc2e9865a6dd21222922b0c9c325aa5c8d1be52d4e964b91db3⟩
def b512:Cert (0x404000200100040000000000000000000000,0x100505244c0410400000000000000000000):=⟨k 8 17 0x52db3122e58153340fba24b530ac6249205a74e0e384a8320242f154b8011669d349aa391a04da4e64349a8a05a8e004422cb8e9690fc6b340f02492cd9232626935ab81fb4044675fd1e0d15614938e96b021916c58640ac39348c0f0d6c8528e436cc8b0b8c89fb58665994606b1662957694a1948525ac324437b8c16a82263c8603f5dafe9e5ca218e4abda160e56ba48b1799d3c409284f75e94a74a0480893809703c72423a715c2b07205ca6a654391e5d2d6791ae29d960c6699adeca35c290f934248cc1e18ca6a78b0c968b391b8db2ea1a8572604345ac059a97395603e0886be4d93531ca95910c17c0b3e1993⟩
def b513:Cert (0x10004000200100040000000000000000000000,0x410050524440410400000000000000000000):=⟨k 8 16 0x246e375d2da2963a9022e2bb4c2ac4a5d116eb24b40992be6d217236d807811427093b59110c9324436f82e2b62f18285a4742ead36ab375824205a07bf10886234db23549510929a6ddced0d490b189c2a81c8d62c9271e2d1f25b42c42fb68b2989c9a6646ad9c2d8e70b48b21c276f1641715e0f146fa5a37b1473709354116d601a24b11246b8ac860384c11c2aa1705eb04710445b2856668b1bfc7eab4e00714e46d12df0d135385bbd29206b85502ce1585de9445a2385aa415d7325bb5b2b1e232a86c2bf32a99dd1e7c516b583e71ae29993⟩
def b514:Cert (0x4000200100040000400000000000000000,0x10410050524440410400000000000000000000):=⟨k 8 18 0xe94cb822f54c773409358ad5a5ee5b48e44d327452f1538a5b404e13a317716a85a4d21d96c5ba90dc91dc0d71344b01aad52dcb57da160d49313148b06a49c6e9cced62c42e16b1ecb206bb51190c16a94d62c8e0bc18244090b34270e967ce538292074c5844c122a7421a4d166a5824522c6eee564634db358a6c8e9c8fd22c5e664ef36ca24db07b820d422e58cac420cae301aa4cb5487ab04c8ab6c94b269c709c59043748b10bbce1209b8a190d9490d36ed216e04694a93282f0709064b89c11d3242cf085c1097aa5422cf222cdc2ce109aa26082f490418afd3508b9ccb3c27a920440369652129ba5cb2a68a8584505a771b95238265bde64b3288966e523351a24288a922f2a589ccc9c33⟩
def b515:Cert (0x4000200100040000000000000000000000,0x10410050524440410400400000000000000000):=⟨k 7 15 0xcba12681415add60a63f751a82284a60b6488f04c4bac8b62d54b6cd3384331f8ad83dc3121243b2a1a74f14e7a299d29091aaa534cb8c2614a05a4d51a4d904311e0c330459ac78235b1370cb80688603⟩
def b516:Cert (0x4000200104010000000000000000000000,0x40424440440000000000000000000000):=⟨k 8 14 0x26a51e581169552935a2223d5523654be511d554a599aa526b4b2f0b65baad45cf55481b4425292cba2d692b5681cc46c3178b4b2aa61b4c8e41cb9286b474b9f412b52cab85681df9444d65c55a2745af4c12beaaa5a596a3438336cb72722d246e9e194d4aa572326e9c212d4b5acf22445419645052df38555358240fdb449df3ccd932d9e8ceeb9c9e4894b35aa643d52cd5324e85e9c6a2045658ab92e9094ba2c6b24d01094b42024a94e11152a98f45b541194d74c375e55312d6b8dba92a7062c05d110202e84ba52a2f1bba950f3365c1cbaa652a3f2c996f8c47e35745231accb⟩
def b517:Cert (0x4000210104000000000000000000000000,0x40424440450000000000000000000000):=⟨k 8 18 0x75a1c9552c16e52d1ca2a32d5a738370f3c241732ccd6635039612d0398e44f1ca56db478dc0e489ac2a1f57a569a96d4c4688d9ada7c1482a2405c29a6a6334051e6b08c6e0d44b29bc04ba9cb52f6b31ae349cac1e4c51216d4a572618912bd2c5956b35ca5337b71abcfe72aa21da895a9870e5a0ec3d4a80ed6c55001268a247a00c58cd360cd21b55e6a8a415090e8b42c6b35a47b1c86d8c480ac401bd2af09167aad2d561e1397a5ebf480c39d66c30aa050190d164ee400c9d640f6160800aa6a42d6b⟩
def b518:Cert (0x4010200104000000000000000000000000,0x40434440450000000000000000000000):=⟨k 8 14 0x12b90cbbd602db1403b5b0c0022d16558ad2d4e287ac8a970f15aad2c560321ba54888a709af444a7b1a02139424015d0d214c5380c6b15a54c0eb9e7b85cdd274b2d9594800de8898e749944806990bdeb52f0bb560e20a924443950bd0bc6450ba248911200acf285993f4c8d51ee48fc389094950b12e2b95b1cd800c59fa7eaf8c7b0da1ede5475e56a0fc8958e8be1ae93a2f35a4b1467922a4b73d58a0a70b4ff6b72d9a367cb3a2166d5a0dd52210cf2a444c2c69a9068dfb4d4a321a87802489302a9b145443c818e6695009f8159e659ca916835862ceab⟩
def b519:Cert (0x4000200104000400000000000000000000,0x50434440450000000000000000000000):=⟨k 8 16 0x85fba1e53439e2b8e0b7287b1208a9c67c90464a1ab843b829938da9924934cd06a73a5afcc861b54fc2cb29c6a59a14846cf136297435af1ca96a3048101294a5c10b33262a95ca55f98438ce91b7320a6ac72234c969a8d50443211a52d699c0d4a444c2deb36ec670f6a211b329a49bb60ed509cc46adf852311a5c9a9179b4d2146d5be486be58885b5311a84b5996c5da566df321492ccd6f9b3e46d9426a2966cf328a15d3acd6e5c3a51db7c2202cf244fce462ccb23952d36913548d46d915a6cc58a10fa5a43709c226ea045228dc056b82274b04fc9199635e2b502b532c991e54b90b5eaa9cd864358ed938714b0b04877d282600b9434da42e86a1e1c8202c082cc4b⟩
def b520:Cert (0x404000200104000010000000000000000000,0x50434440450400000000000000000000):=⟨k 7 13 0xe429b2c36294717b1b173901827eb4829ebc1aa648c0a2cf509601678a142c6e7c92a127a3a63b4c86f7ac165a16c36c90f0a7ac5518321d8d61b65540a1af16322cd460dc68a00d72fc1825eb59a25873⟩
def b521:Cert (0x400004000200104000010000000000000000000,0x400050434440450400000000000000000000):=⟨k 7 16 0x1ac82520e5aa812169b406cb44312c55a49a46d008dccb323699b5073592e13d595ae5d97852b64391978a031ac7340a8b5f5a400138a35a16f5a64cf162f2732cf060824400599d04b⟩
def b522:Cert (0x400000004000200104000010000000000000000000,0x400400050434440450400000000000000000000):=⟨k 7 13 0x7551040789056af038e1890563dc81580a5085baa12801a674a885b992855c2f06594aa511d07ad26e3628b4521846cd569b1462c326ab429d2a0c8d9b5d650805516bc54161a9a22cc4b⟩
def b523:Cert (0x4000200104000010000000000000000000,0x400400400050434440450400000000000000000000):=⟨k 8 16 0x4943b9e49438902b1cb8200306685be3459b1d2a31da6732d0b4db2c0252e1190d68e11908d2b064b17e1070b9aa07d842b6516e9229628c72846cf1002ccc9a6700252ba14a6c321adeb11a5cb5c2aa7636cf45ead9c06128da6a8aa6ad52c7846cf46bd337a0bce2e5c2a068151710b51b6454e304aa0b0487332d8bc5aa1b0569736a5a98da1660a28063d6b6a07312f1321b75e5cd50c420e2586582768e997110a32e20496f0e72b68f32fc9b38ab2fd6c9c90012d92b54674a509ab590367358ab9c8072a9d2b8c14a1c12ef322ce40280193167c3⟩
def b524:Cert (0x10004000200104000000000000000000000000,0x50434440450410000000000000000000):=⟨k 7 12 0xf3634131b64552686b51d17ae71a83450c368d98b2399e41234f59e4c9d8d3a024cb01c53248d2a541b2d805aad8e9768f2806b7ac12342b5c92b21e355f1519d0074b6411c060e943827c6439197181e9690f062ce2b⟩
def b525:Cert (0x404000200104000000000000000000000000,0x10000050434440450410000000000000000000):=⟨k 7 17 0x12d4fada24d4cccc313992715486b0ac469d14826a33c2c269b3b1a8dc5568a869a84311a0ad4b918d57f5c0d4208cecbc2cc9b3255bc2690da81912c2ce9a2a7a240d88c91e200e98b38af3320e8d91232f0bd323708cb62f5456a9617a6d52c2e2939834da9c0a3661193b661351834d435a7490a324e71e9859e6cc76d9617e95065c59c73⟩
def b526:Cert (0x4000200104000000000000000000000000,0x10400050434440450410000000000000000000):=⟨k 8 15 0x55c201ea9c50ab85bd7e94e60c76aa6458d36d926d919d0874ad453ce979b2d26d73e9652302f557985a6d51ab64358801ea8012d556f403b540d63b6c6027234e407fd153d50b4e10f322585bd63b7e927b29ca72c60166d91d77db679b3c2d8b15b34a7d94835a9cb29043017953f0bc68859e0c966f360705984004bd383f4db006041af5ed341a2c4e6e9c24e0e508060c24662c1c85213d1b3b2ec687076d978852f0d82ce470ce2b⟩
def b527:Cert (0x4000240100014000000000000000000000,0x40424444440000000000000000000000):=⟨k 6 11 0x92a14af219e65692ba199aa454034e99157435ea446af21915d3011a58f1758962986500e4d5b341e6ab11d2d25a2d19e4390452d09c6d0e509ab4b7354dd5302ad9d52f0eb⟩
def b528:Cert (0x4000200100014400000000000000000000,0x40464444440000000000000000000000):=⟨k 6 14 0xa4cd0574d520a2e7b9ba0abca9e64ba727d624fe6a3642a6f9fc31c31ba91424d65933554987153278a0a52e8b⟩
def b529:Cert (0x4000200100014000000000000000000000,0x40464444440400000000000000000000):=⟨k 8 15 0x12a757422691bf2d05a095d29108c366a2b52e16a95a569caad0e9b99d365b4c3a10d7b2d9a4aad33a91c64e8999d1497b578a452d460e51b742b3ab4cad0fad0297ca218a1225ea9d742ea55b99d37da252726290e9721cd72bc91f59474d96c852d4714ef3794674935ad515ecf55bbc533a7793a066694b51f57aa4c0da8426f0b508a4d73d4dde68bc4248fb698fd290949c1e8e6b956eebc9a63f5a324c4c0dabc9a293b2ff2e54dee8c98ac2ae8d4472a224674fd44a56462296c84261cf46a550c16912d497b509d64534149a121374259acd60fab52e8b8db393a757994acf686d52e867b645d19355a1c02433aac329327afb2c4b0dabcd023749d036a97a149973⟩
def b530:Cert (0x4000210100004000000000000000000000,0x40424444450000000000000000000000):=⟨k 7 13 0x62a932386ad48d3747db6391426779704ca2c16c10981b5466cdf20923b8d1c4d91d534562e39ba3aa2aa6d7538dd24326197abb5cf3b5f54d34daa555a4075704ed50e0421daa1ec13315bd4e352eb267c1494188154184e08a9d2ba8a6097245d1f5e95d0051873⟩
def b531:Cert (0x4000200100004400000000000000000000,0x40434444450000000000000000000000):=⟨k 8 18 0x91bb40a2c71d8da2fad1aa588d492e9334a79b25439b862130c949a3d498b1d691302ed215aae534d5f4143586d15bd7a96c5b245864e721c1655136f562588daa0b0eb9ca91e64517141629382e14498983658656d49ca902a8b11b27d1d4e52e00b4327a991311b479122988c36880dad5d64492523224ae8d32e3a94b0da4cd526c107b646d992f66ea44eb3244415805265cfd48bc569fd56824a5d24dbd268b162931da446ac09e66a8998a62093dcb0f72022ba843d5d5ea456ea4c01e976d0ac59a67efd3888a0a522651783⟩
def b532:Cert (0x4010200100004000000000000000000000,0x40434444450400000000000000000000):=⟨k 7 13 0x5cd84e9b2b0438288ce8ab4e844d0a34c9d08a829714d1b3e728ce93dc167045254e1c880786a3a6a900996ae388c51a4d5114fab65f0a5998ad06a945385ba14946fb7aa2a6f1db6581341be72532674e8b35165929265111a4ddaeacc76c5735a4d04e8acc89ed60b64a126dd3a092d9e56e12e9121d2d9e06d06853de7922fa6fd35600d9b6d47ab52f1227d00d1973⟩
def b533:Cert (0x14000200100004000000000000000000000,0x50434444450400000000000000000000):=⟨k 8 16 0x126d962e28578a8c53810e8d5c713682d32c26b11d38adb9f6d3a01032fca638ac8168341d0091582d511ce8bb4c86a2668d9a43499876e6659ae000eacc62e12bcce9a4dc66ae0cc802cb35d2ba0e714f5740a9964c09a030351d3d5c00059a6d0005ce965be6cb4130e935f56f99a0e0b0c9f3a18f0180e9ed709b16ac5866e9eb41eb6f360c5406d42a00e9aad51f2680abd4d775880c09d53⟩
def b534:Cert (0x404000200100004000000000000000000000,0x10050434444450400000000000000000000):=⟨k 7 14 0x114e844c7a4d13d0e0335ae0991b439e0f14298b870f24cdeb3cd87a326eb040e010cfc516713480714b09b8189199325568592474e2b843874226c80c46a908d7024f6b066409bd5b42ced9aa9d032256474c08cd869d2ca73d5b8d26933f57a120e6d58ad0db14148c40a59b036c9d4898a316473⟩
def b535:Cert (0x4000200100004000000000000000000000,0x410050434444450400000000000000000000):=⟨k 8 15 0x565a688e2689639d821ad8a783950260b4c9866c816b7364817b3e8b363a60bd2dea6041662a99c00462d4b2592166093d91334290126b95320ab9048598e4cbce44b41c91d389a6dc588c15824e409d171485a6c93a2a5a8c9704e5ebd05cf328c3651412285c2671cfabe54c93283d60b4d6c533a173560b62da68934604cbd62305a5c3a1b1412e0510ccc9b4dd55188d91a02abb9733a097ab498e0c9b4aa1cc28d934ab54c6b05a5c9c810b86cc55e84809a50421332351fa99674eadab⟩
def b536:Cert (0x4100200101000400000000000000000000,0x40424444444000000000000000000000):=⟨k 7 17 0x62ab04b15c9dadeae059eac1ce7afe064f5225ab315ab82d3a49d60b44239ad488562ac56a4d0b09af4eab9ca42f0624ea0580d17ae3964c98952e3251580526e594de4a1e25d2a93d2c26a12b1c087533da969913⟩
def b537:Cert (0x4000200101000c00000000000000000000,0x140424444444000000000000000000000):=⟨k 7 13 0x4cbdf81d6b97aac426380191f533c04bc0ac1cc9e686f21b94258d3a1afb5f8c41a6a4c86d1670474b5f9ece60df74d0b74f4db6096aa4cdfe7d42cd162374bf3b9c28d093f2e9856994c9e6f8b5a53a48af81c31b90d67b4c6a52b20b704350b52775bedfe512826f0a16e29549913⟩
def b538:Cert (0x4000200101000400000000000000000000,0x140424444444800000000000000000000):=⟨k 8 16 0x126168e4b4b9113c6d4444982d4122100527b91a5d100169f19936cbd7f9851a216004b59ba4447e0500ba7512ed41ad66f872303260912307acf2490190dbaf484b22c1224d4896d4606ac2e9c9ee6f2e77e0d7eb352c3acaa251a16232c9314af39524fc91ea632fcdcbc1a6ba9325f264ff2153f174f571e4ba0d38c90dd3942158fcd0ba52a0d39294a594fcc72e301ce616a6ac75cae89d7a98567900541a0f1f91b7aacb1367daa3267a97e10ca68842c89ca43ba12e56894e3d2f078bd290ea497324c1f9c25f813469ea7c72ae34c1932a775dad50fdc69e06fd4f86025cad11592c1075230685d2c90de2464c0f4c1cb85121a323d727062a45f24448dae07554ea615b8d3a4ad2e0b⟩
def b539:Cert (0x4000200100011400000000000000000000,0x40424445444000000000000000000000):=⟨k 7 13 0xd349fa5bae94ccb7b4de8b652cf8e6fe6b94bf05b374810ea13f4a6fb9428a136fa5169c86629b0cbd60122148d7e1531512211524b28dc2bf7b0413845f5b9026e408c5fd6939153f6743689d39c20fcdd2e4e9b0fcc0854c54a925c5709f5a67ebf4ff6882e1338da2048692969d565ee6f9679d7ca3451ad88b469ca99d1723⟩
def b540:Cert (0x4000200100010440000000000000000000,0x40424445445000000000000000000000):=⟨k 7 13 0x2da512027892ef2b58d52dd39514d28d9a5ae331525f0fd469f485ec1cba4ab1cad715cd29709852a1a5aa6623568a86be9cd7aa9e1ca2e477990e91ad49b25b2c10a6f52720eb8daa985485cfd9a9426954b91d2e0fac2ea515933⟩
def b541:Cert (0x4000200100010400000000000000000000,0x40424445445040000000000000000000):=⟨k 8 16 0x216d3216fb30af5a6f35e315e324145cd934c54aa69b8931ac164bb5ac4fa72666d9836043649d60b09f6f2028b9933fe71b4b2591ac088465a042bc68e949cd76911f945ac41abad0bea6b54dd146ecb65aa928dcd07304ddfd451908cb66b52d72345c54932cbe512420d2974b439c8f9222e9945b549359ed5217375adcc38c36ef52e42102b54df14967871538082979926715d167b5d36569e1da4864c28d9d66de18c345d97393ae9499c332cfad96592cd6c4e530eb9af11cce952d384c8add29cb64e6894b0526615d53⟩
def b542:Cert (0x4001200100100400000000000000000000,0x40424445454000000000000000000000):=⟨k 6 12 0x430a8baae0d62ae5e2d6c00f0d4c6ae8c986554ce35aa8dfe046859aa5081a71aa8de1346809d64b9d2f9c4643a5c5a9c235ed293⟩
def b543:Cert (0x4000200100100400400000000000000000,0x41424445454000000000000000000000):=⟨k 7 12 0xb9ba297f72c81226f00c813b2cb2040e659522974582d520d7090b42b5394cc262b56ab809e1a914b15a1cfd5894887b77a51bfc0733ad468b6b3e3eaf99c51c2dd37522fc6a7359b7ca2c1c26d6b914a8b82ccb⟩
def b544:Cert (0x4000200100100400000000000000000000,0x41424445454000400000000000000000):=⟨k 8 16 0x9c9d425c50432ca90ea0b44c9da5094b75f584d530b93c217a5745ccdbab951fd5d07395bbfebf965cae205e098ba5f1f484d52858332c5294b42108248554f16a8038660b4b30c6e197ca2421aa1bf0aa77b769ab8010b9c355fd58bf865d96c354e75e2dd700cf56a5946d46d51af05aa4a2d97c6092c320114ac4606a6195add6a9d9687352dac26e00dac588b2c5509c009fca5f004519d735e64385c3261a67a9528df4b25ad1051972b9caa9089d6956b4234c414904701ae8ba553d1171ab8dbd565aacdfca65659d723⟩
def b545:Cert (0x4000200120000400000000000000000000,0x40424445554000000000000000000000):=⟨k 8 18 0xeda25605456908d91b9133d4ce54a48904bd27282c729507895d640f689e993a93b531634a3f9ae098435225fea0b32c7205d411c99cae7fdf059ed8bfe94016f5aa448acf532c7699453952bcc4fc1a54d8a1ae1bfeb2105be7531437a9109f5cab1291592ac4a46245774f94266cc0bccc8c53aed3aa4c8acca9234fc0d67b548ca435096f90608b92362d4685da810e92b55fbe9055d097aaa4f7242540bc409a1361d26937ce8a9243c547a9ccc8dd315c2d522e52da2d73d4da8867b54973236a51a16e99a42f378ae14a849f145c2c568599679dcc8cc98783⟩
def b546:Cert (0x4000200102000600000000000000000000,0x40424465554000000000000000000000):=⟨k 6 10 0x16e9eca39da2e623d47ba0ddaf07c963dc980132a62a215476f832109cf6b29b15d47464b95662009a17ea54fa004405a85e92d733⟩
def b547:Cert (0x4000200102000400000000000000000000,0x40424465554200000000000000000000):=⟨k 8 18 0x21da46684eb45ae538702083035de56fe19add69191d7098c16a01f8a3027d1508d323ae09bad56f74ab4423a1a658ab1064cf6ae1a2caba4be6462256e501ec4a3b5baccb46b9090101698feb1add6bf7da02191d6a34c087cc56700b5ad0be4f5080a32b53cd1ea4ff295882aed66f0e671aaca96a981286996758ed5065f5e240521fcae439a26c5699075aa42b02c32156399aa3e8f2d59918c6b0642832059388df3214191d6b5c160b92572b94101215c808632add2997262306ce156724c156a36ac9284e5e2f9f59951ad664d537caae0b77ff36593fdfcb04b575da42b8aa2c1125a4a567d3f08a7305825ce4faa5dfd9daa70b9044415bed019407fd5d08a2b367cac72e602270a1ff45c82c065933⟩
def b548:Cert (0x4000200108000400000000000000000000,0x40424467554000000000000000000000):=⟨k 7 13 0x65aa534550896d78ba475a2db00435a2d2a1246b05a2437d8d89e2ed154a990d66bb156bcab5361a98a8d6e387680ba121dbc08e155ab526ab543ac085334a346ed6e04e835566b027835f244ce66b80b1ad55af1a12d0bd5323bff2d5953e4f363b4a2b16658d705ea89e3579e381f6a231bc490ba50a82d6b⟩
def b549:Cert (0x4000200100021400000000000000000000,0x4042446f554000000000000000000000):=⟨k 5 9 0x1aa77a65ab262d352944e434a82404e086b46eb4909ba882e2e409baa8dd48bf582d8b⟩
def b550:Cert (0x4000200100020400000000000000000000,0x4042446f555000000000000000000000):=⟨k 8 17 0x4ab108a3f7294c3be08d823664475bc129461b440d108d5ce44eb40eef9426e96a9025b2d42e92a50d1f75be5494664ed3141505ad679b62d14a4350e5c251e60b42527ca84caba55224f851b930850be2a8f4546a4d142427aa840076f8724200a312c99de439fc02551d6931467582e425e0a88449a498d8ba4ba42b82c080b4898e448a8d4e0990549a2c897ce920108730a16c5458672bd5104c226a31ac33535ab0cc51b30cc551614c272a4c7a538ca68de0a25d258b3a420731c9109994d8a4549a10e9546b6242da9ea8de6409b49d56a51b1663dc997423e6ca43165cc1546d26a9a890c5a108c26ae6a8d4c58646b82df2c7a10c8cb58888358802643⟩
def b551:Cert (0x4000200100000c00000000000000000000,0x4042446f574000000000000000000000):=⟨k 7 15 0x598a1bfd446834996b799e46a7f3628fdf56e9e4d3945fcddc94e35d74dab518246bd7d447191bd89a945159bf58ae986509bf33dad40374dd73da84fc99b3f5425d1fbee6e834fc81354874b912ea963509e73fadd729d285ee8fcd862974ad665d48e9f9afc1fd9be62781aeeb⟩
def b552:Cert (0x4100200100000400000000000000000000,0x4042446f574800000000000000000000):=⟨k 7 17 0x314ee8452e0a441ad599064429215210ecbccb5110dbadcb6213835411978aa4446afacd90b2db4dc0cb225165b4419706a5228dd3f4a26b1aef237a11d715986362d583b5829374a89a11b53bcd065b3435de446b47ca9d49956f953d8d32ceb⟩
def b553:Cert (0x4000200100000400000000000000000000,0x14042446f574800000000000000000000):=⟨k 8 17 0x62b0ba1a106af562a2d3b96de6510d22f5a5246864d49691a096c4a3c50037fab12eb50342023a9bf4546a0a1a08d4896c5059268bcb8d004e5aa893843c1c299048e9492b24c32a4122e7ebcc36e296065e2d127314dd20dbaa2d84530c896a87384d0d6740a74a4d462374ba66b55323ac6f5c896d35aa1321ace98b82d5344f9227d510d70fd596aa75e0df9fad1f6936665c963c48b9a8d9cd1664eb5393588ef26dcc86fc4478ac04b7c91d831705f6d8adcd16d4a35a93843c68b28e8cbc1825a84fa4e17b4cdc1afd4398ae5f44c14bf522734c34390c9a3ae16bf525c52d8bbcb511149a8f6b0ca90e9f2c474a451e2ea4c8cea31af1585d3ad21ae548a311be58f10b9559ac286b82df32b72af3b47590f06e3⟩
def b554:Cert (0x4000240100010000000000000000000000,0x40424444444400000000000000000000):=⟨k 9 18 0x8cb83180552be50e6830235a08d156666370fe1c6942367f5937238637da24c4602b9501d2592a332c5a2d0ba531759e6e83ba52d3168aeb865931b96a91ae6483150b00491277543b56be8b6bd94d635dab92e8835433c6a8228aba0488cb1ac5687490a5ee2b65cd4312b64cb2808c56c21184272b4e8b4cab51b4430c7b2dd07772b498c6b9cda43997158604b65a95a4d3034845a623648ac5a14d1e623e5563244735ad608abd2d34558e575c3157a4acf23ddc96b98d4f0d5825ca4096bb82a2e7003dd08e933c56055d081a38a19652a83726b266094a04391b43964ccd86d963159ecd8ae1c6d5e6c5ce578c7856aa348c811c1824b1715854e4c8c01219964c0101319a16ab409c2eb2cc90c08ca0250e1a65d055a69945e6d6e2f22b9aceb⟩
def b555:Cert (0x4000240100100000000000000000000000,0x40424444454400000000000000000000):=⟨k 6 15 0x85848ffdfc4d2176a4a29bd602556be809810c509eb55f180426e99a02d036652b229a828d23968087ac06ad072fa003588d162d0d0012d52026952437084dab⟩
def b556:Cert (0x4000240101000000000000000000000000,0x40424444554400000000000000000000):=⟨k 6 11 0x25c5c1bd006ac572600425a42ae008068817836217c349a054a0435ca91508be460db317bd6b4e94052808ade8eb⟩
def b557:Cert (0x4000240100000010000000000000000000,0x40424445554400000000000000000000):=⟨k 8 15 0x32d5505a8cdc133f2c312719820bc048b5fbcd42bb5018d6843512f49065b4a6ed653646d0df4971b4392368b5c66f2e3adb3c922a2b3662d14d86370ca418ceb4ced383124545a22ef23c122085e1927c416eb0463721ae06810b9e146a0d20e6c4fcb8c8213474878e4341dd7235059304bb182b1f41f9f4e5a5f911e1c84a5444802d0300e68a2902d84d0891ca25c1cbd282d16450604ced58ffae66910d72056a4cc800deb⟩
def b558:Cert (0x4000240100000000000000000000000000,0x40424445554410000000000000000000):=⟨k 8 17 0xa4ad30fe08f49a6152b2e8414d2a9194d21bd70a224693d20e949499ad564860345eac6c115831faa4cce1001a3aa85e0ed30c4cc8deb3ae1240e9032f8127042c6b95a20036084c55d3347ac066dc2224de198276923462650f63e86d121f830075a3c38a6cb8003d1deb4b6699412ae407fd0df05eac4e5499da90deba5b18bd60384f0a2058ba8b0f475b176a44474cd90124115092ca98c14338db45c6d267838afd568a9e0021e2b49275ad313f50082c38e0809da3a51a87ad5173421a1332c9325aa878930ed901933b6473d44848824ac24d62e2ba245c448ab07a16c18b69b21421f8325c19c2a10019d78b2093f8ed74b3520eb51a67a9484e51684c2b⟩
def b559:Cert (0x4004200101000000000000000000000000,0x40464444444400000000000000000000):=⟨k 6 10 0x793616d3a356654be7227a00a5dd69d47311a74a46ad47eaf5ead59e70ef475fe5542b1cdd6a4e8b⟩
def b560:Cert (0x4004200100010000000000000000000000,0x40464445444400000000000000000000):=⟨k 8 14 0xcca37e4d0a60d041d329ac913ad7a911a298359658fa09434b492ca6a9159d421abf1ab4a65e469ab0413311a75a8c46e814a9375a8cfa9cb27ad1d3148d2964a40e95cc321dd18746af32eb66f3a2928c99bad0e1d715e646f3a75a34754cdd6cd133852cf38296b90e6eb4e9c57493a71c3874acdd6bad9ac1303508ab26297cae79d3eacb2a42e1d04745fa930ebd498748c9a61b782508265ab843f48eb1a72a2fd5aa11aa2c98c34eb8accb⟩
def b561:Cert (0x4004200100001000000000000000000000,0x40464445454400000000000000000000):=⟨k 6 11 0x3d6c898b364b17aa520e28a80d715f0e7208d1338bed8b4d5515c88524422b63d5406e9261092b63d675f2b9411d4304cbc32e2862e73c71adab⟩
def b562:Cert (0x4004200100100000000000000000000000,0x40464445455400000000000000000000):=⟨k 7 14 0x17b6c842d490d1b2122068d90cc13254a35f0d49790e411b76ad33fc4075de5191dc5438f475a93d4e868a4c1f559c1c33a4561b4682088598adaba2fd7d619acd5a1a09b14f86592275ed5d2689a88293a4a31f2198ac399d6a3⟩
def b563:Cert (0x4004200100000000000000000000000000,0x40464445555400000000000000000000):=⟨k 8 16 0xaca15853d3874f58e6136389c8664b61ea2fac8d008a7c32da23786745a65912588bc99e2010fa493088058d8234a006b2620e94a9eb527698ada0aab149a73924cc55e8399d69354b9d2e59449d840f4a33daa741b7c50f5a0d12761d68d20d54eb8aeb27792bd29375a74c109d3d71cd724dd48748ae8b0ad5718ae88f6a9e890b0c893614952e839236693526c11b3224cde39d28b2e20d2e0644110b8438c9002d470f508d8ae8941d20d0e45f35050a8cc99ad3a36512852649bcd97576a9434c40d6832c9d21e04a41a51ac5c97494ca662b326c41b46b0c88c9608e834ec6db45549d5864008d86e9507517a8d5ca8c469341244ecbab7adab⟩
def b564:Cert (0x44000200100000000000000000000000000,0x44464444444400000000000000000000):=⟨k 8 16 0x425ef3223a04e642991a0d106cd03b74332475cc5698c420ca470c2689013ab6ae1626bd392148338026ed3d7c38e6799167d10af5a19304c38e084961340855a2891e8819342d684cd44217266f9604460280190132e42c624d108042d33674ce8df285802acb369ac356401b3526e68dacf23901a1e147203b18e40fe10b266a4d93aa1535a1499e54b0262b2d5e4d70e5646154abc913414a5eab94d68d6b1c9ae0f57829317994af330b230dad586de4f0d78f574b589725c217e326a191f2a964cf8b⟩
def b565:Cert (0x4004010200100000000000000000000000000,0x40044464444444400000000000000000000):=⟨k 7 13 0x2db4fa33ce272481bbc1e70ca12b5982c1649dd63b7437168142cdf201e9f285d0161d345158f1e3d40d01cf33592756a5a26a62798abe50b300400acfd5a9a8878011a280608575cd693705a7618acea31da788e249913⟩
def b566:Cert (0x4004000200100000010000000000000000000,0x40054464444444400000000000000000000):=⟨k 7 14 0x3d4b394c5d00cb96b412e532096062ace084a1e25b1193863b742f2b9c248849e98b01d169e1364d1e825395895045bce8d8b8c8900c46c963cef3dab4d59c2489868161d3ab74b1172f5e012acd0fd449cbdcdd10f01a30cb55b5ce49042701cd19b18855c13169913⟩
def b567:Cert (0x4004000200100000000000000000000000000,0x40054464444444410000000000000000000):=⟨k 8 17 0xe579c4d399117abea0de2513a5c3c1316a5b0da24d6507058441520e966a616eca20ed328b22327a385d3d84232e0119c2695eb00992260ccb2643345e8f26c42cca97470c2662a1e4058074cc66890b7ae94838264160dd70ea5d2e8c49344b42485a96c5c57c361a8dc561b8b0880432c3264121a9260153245352f132194aa1e6452c59c3ccb70998a9d35a62a8b04e52bd6032c33e1eb068c98dcd1c0c419c1a30e689d31666dc04c3a689aceba58aacc57ee2d02b0dab45e2735cad1b98b268882af42c8bd3691029698662f22756a586d106c9a0a221d35cf52d088a47446749f1058042b099c73⟩
def b568:Cert (0x400004000200100010000000000000000000000,0x4040044464444444400000000000000000000):=⟨k 6 11 0x126e126855c9610a8f52d56c81ce3242d0e98a6b961b09ea9d26be562422aae29725b257920b3a309828e68b926252f3335ad6c95a0661853646dcd26e89aceb⟩
def b569:Cert (0x400004000200101000000000000000000000000,0x4040044464444454400000000000000000000):=⟨k 7 12 0x31539a0b69968c1e2f58028eb2a969c32674d542ac9922b00758aba7c644f43b406a4e12747502a1cd4885ba28fc06452216135c0100dd6a1e40c844dab7503da9de7492ee7c3489d1473⟩
def b570:Cert (0x400014000200100000000000000000000000000,0x4040044464445454400000000000000000000):=⟨k 5 9 0xa5d2418989568a4f40287c148eb317ead5a78c91a0e99645599233a291d6a0d09a26b⟩
def b571:Cert (0x400004000200100000000000000000000000000,0x4050044464445454400000000000000000000):=⟨k 8 17 0x55284090245c0391937019000b9e64c4832e3b1e6669c09391a65e2fc5c6930fa126af4749a2b5a21ab32f996247003168582d4c9174465b4b2331d6508cb431639b1a1e9f285dd0e689915650b431784c2690125840f400b2e18a3947a16a5be4804d6ab1b8d22418344c485bd113cc9b22f22320042265c9ab12030581c878e1078bd63b79bb5ef9a2d0b9ac6b1500f4844521b2d6a720e5c9631c987ac019349b34e345ab952a6b021e663bd16d485a2b06a3a1941655a28910b409025350b20f5be4884416c579e0a464d08b5a0db064835af42f414d22296650b022ca921f046596716ad68c3d183b5ad7f09a1b238a487e660b62107af3367327521a362c86c1332e32084e4b⟩
def b572:Cert (0x4000210100000000040000000000000000,0x404040044464444444400000000000000000000):=⟨k 7 16 0x56581ede2d73a32dba4a47a61c5a2cb60a9c20647a653210d1eac9eb5c582f11336e67b416f1131b99972a8721c5e1e848c46a2525930e8a826b9eb5e9073f50e5724429336009e2c12134ab7ad4b⟩
def b573:Cert (0x4010200100000000040000000000000000,0x404040044474444444400000000000000000000):=⟨k 6 12 0x293379134e2af43c5c950f38bd11474222f349a2c9a68a8184534351e78b4dac10491ab47148c26b50d201671688adb980d8bd4b⟩
def b574:Cert (0x4000200100000000040000000000000000,0x404040054474444444400000000000000000000):=⟨k 8 16 0x21a67e87bd938335a64c988368250945e6a4581284988cb35223163046c933a509086291a0dc3b258b41a64eb9b56234cf3a6d1795916350696a99a3ace052c996b44484da748afd6ed1793432dabccc7349a6413746bc09aa5c53e19ed3a1e7b9d6702f3d5d1b0d7037b1010cf3a230994a41da62318be51a327a38ac32c96211866e9d64596105e747418a2bd2b5d02c4648ff2c53402196d5d6455e9b98b114e9d31868138e62af9e123b99d0d6c5ed54946193c1a35e4533ad56ae57323855a13c4151d2f33a6295a33fd44979d269865741475ae499fad03a89a743a12e478a04db99ad8bee94c112b2391a652269ca885e61cd73a7e059107523d56e4d099cd7ab3409264f0d6466565bd5b8d9aa51948ae78bc352f8b⟩
def b575:Cert (0x14000200100000000000400000000000000,0x404040044464444444400040000000000000000):=⟨k 7 15 0x2ad5a213400d5a6842633b4d2ab007f982c56a42f06c58ad44c42664523e646c8d49c5be4c80980d3281b80c90652d6f1588cf468d29960f4210c9abc5af36e7abc7800ce948b1f0455e62ba33a68f1191820c062b7065b837b8c26f130c08299928164a84cd6d042d2bad1873⟩
def b576:Cert (0x4000300100000000000400000000000000,0x404050044464444444400040000000000000000):=⟨k 7 15 0x3e4c98149199a716841da84e2c668aac5a26645d49f9415c599152b41af024ba3cf176109a91b9be7c3716864c04b61098738532455800ea17e549716a5ea88e3f8583a65350f86113⟩
def b577:Cert (0x4000200100000000000400000000000000,0x404050044564444444400040000000000000000):=⟨k 8 23 0x35518a4226314806e8c069978ba38f8bc5a93554b427d309b1c42233429389489375900c46455b34325224dc5e822324890cd08b5e6426f0e97429386210269d108936d4d26c3388abcc9d1c2d70cbd70cd69d2f6a97c5926649d0c91849b8f29b8362225d6d092592764066e82a4126e2f1406e8e19fab5149eaa9109b73f50ef820bd78e64d0809923a71709125a1ae3d08a46e74ce06ef2b6c9239bc1198b4c37b1602a02292138c46719621bca96b8b7064829562022910f75ae3f56255a2581149c5bad82c168217326dce54c90b1639127260a501ccea698cb2b4a0c5b248b1ac325587314ad71491d3f56243dc290c844dab⟩
def b578:Cert (0x40000004000200100000000000000000000000000,0x404040044464444444400040400000000000000):=⟨k 8 15 0x2664feb4ac5bd1974cacb141010c8746be982cc53a010eb8af32647424d2a0433e44ab1010c8748adab29a74a674b7437992468964ce936990b4c280875f174b6100b099abc5b553126b5f4c3a16456a4c868a4e839829d193dca1e4ac133156bca8f924d63d1aa449a99a293352057161378809a13d5860b705a1932f18291a6d3a61358b467594d939df1ccd44b2a2f056291864cb05a822f3281b05233ac16c30e972879ae21235a6d5a3a0ef0a3c8b34da4ba0eb8ad727460d5a93c5d077828708191ab4264a4770d7a4d86388e74cdd6a34c92b11c426eb526ad36ac99f73⟩
def b579:Cert (0x4000200100000000000000000000000000,0x40404040044464444444400040400000000000000):=⟨k 7 19 0x76a971e6839052368236b99d2984c32664d82ce19eb6b969bd44839ed2b244c595912161d3cda4c9acc8d5be45874a6013145920168b78afb9e2c8024d311ab4cebcda75c9a0a5344ccc80b27de6ce0b259333a0e684f5428b323099664576e68997b6f24cd4b29a74e168779a3af8b⟩
def b580:Cert (0x1010004200100000000400000000000000000,0x4040424040400000000000000000000000):=⟨k 7 17 0x1f9a1c2cb56f7ab01a812b4802b287e7878cd86ed6cc2630ddada209efc4f2667e689d8d866db76b66f570ca2416db5b6c33927b359834db598c5f0efb759aae34cc0cd9680d3242ad164240dadcb262cc9059aa50d4e598c5f0edb7ca6425cb36363d08166492851129c9eb59a84241ae94c9b64880b15460344c8ec41aa8012064068d39c0cb8b8271378902d3⟩
def b581:Cert (0x1000010004200100000000400000000000000000,0x1004040424040400000000000000000000000):=⟨k 7 15 0x367441e2103311d004c369ab1333e1da89043d20257cc53a3ccb460317431ef40386c942a082a954f4c4014804eb9a2b640b69b7c3e01ee547e8cf28324c1cd5d9b65eb64950c9b91964a6780e09b2fa883e016800193b6a900f820841c2b98536cda8014a730a6d941ad3⟩
def b582:Cert (0x11004200100000000400000000000000000,0x1001004040424040400000000000000000000000):=⟨k 8 14 0x637679d99fd53afbebce1ba3e70c675bde3af3c9d6499a4f9966eb81b3cdb9da441f186e36f6b55a3951d513371bb4d8c7583e498db55b71ad3373eae14a2aebe06c16d6cc45bc790407c6a40d42fcb876dbf5ada6129998cdb3034690bafdb8d05ebd2fd6cfa3890b17e9eb72ed608c682f5b967c1ca17c4c172d2426a6b34c5d71348172d0808060c912998635cbd241c13fcd9d0b1449ba4cb476bc029da80f1a20a19512b6e33c429c4d16e968b9287c5b5366f11e8072b91a943d241d73⟩
def b583:Cert (0x10004200100000000400000000000000000,0x1001005040424040400000000000000000000000):=⟨k 8 16 0xb456d0b6ddaa0da68e9273a5e2e1d678903560b6482442fca0cd78b527eb4a37813c69390c6c32641a467a3b4f1f72e47202c729ccd749c9074a344358b3228f72e44101cb8bb4c034ab18b720276ae4e24004acb171397336ea0704ccb5502750940865a731539c5f02da04248938bc5bae1c0c16a9399bc72ced70c01aa481c3b204db9e31869513255b6598634abe2cd6f1e03e15ced3614d868d16d503414d56d46b42d150b8bc503ec2129ed58ae90a81571c262a4a9bd64983c440dd4f8197124cc71e048a69da62dea0b4488c49926868d7109350f483c592e0440036c8510a968774e499a15d0a86c9102a196c5f29f007e419a002bbab3e1d53⟩
def b584:Cert (0x1000400004200100000000400000000000000000,0x14040424040400000000000000000000000):=⟨k 7 12 0x22c0122122519b664b022b5700d9be5181c6c80366834500926fc5a8d9a53f5ca7aac88e0606ce01a7a0083aa74b24097ac72b4833a6cb0b8c1c2e44b6cfee362d15bc4651936523c254f00ac970394e53852614d96831164a8127c01bd649327011224ccb⟩
def b585:Cert (0x400004200100000000400000000000000000,0x1000014040424040400000000000000000000000):=⟨k 8 17 0x6cc1e1e1c2409c3901149de753b8ab13d7170ed6d2378115353e992f1533526a384ed7248f0a84903b9aa05601b3e1deda62939ac530715b2507867eae252232adae1d532c811480b6029119a24d980de154dab04c6d72d5859eafdb5465b54291199b26b266881712149207a84ad153d626e322253c0a9e96b02573250a3d710abd70e99a3ea54b4238b14ad3d6d5c287a51e8999d305ab3479c7026d6893a011abac89099997194a7271b7d64ab39b60cbe06a689c0f5259a5ef80d5d64999130ca57e21220c04b5a9c96d7f5c3b146488f5f0c12f7a0424a1d332e525325ac36d01aed5a88a1796358325ac5b56d942c3991e899873⟩
def b586:Cert (0x1000004200500000000400000000000000000,0x414040424040400000000000000000000000):=⟨k 6 11 0x18aa594b5b93e29c0e046424ef2e7ca5272b1aa6d4d99968c12e14a686f1c9126a090c4aef3c3b552719543419ed8dbb4e13596609a53⟩
def b587:Cert (0x1000004200100000000400000000000000000,0x414040424440400000000000000000000000):=⟨k 8 15 0x3dbb4b4aaf5615507a04835e653865a12964c5baba56bd0c9dac996464d11220d18304a6504d2de94e0c982529c4d20921d008358e749c2560dabf53235ff4a5f2926a50e080b5ab84d2ac16c97cae9326b5f2991abeaf8b05b449ce832b6fcd756eb35d799375ca93da8554309ac5e439de3de24b0642ac57890496396a7b495ed3d1a4c2a92f259a0b526bbcadf29f2cacc153842c1bae80d74a37b6d6635373d295fe4d452e133cf2026a92235513e4cb0a5aec98b8570cc0202d41c902df2cf2e71aec89983e1ce76a26b969539dacac724cda4bdebd1ab5b65a9810a852d849b6da09a3e2a0e586dde68404474e25ac06d8d000b36485a224dc635a28ba06fda265938c068ed42de813b483b2cacc9c33⟩
def b588:Cert (0x1000000014200100000000400000000000000000,0x1414040424040400000000000000000000000):=⟨k 6 11 0x96de51992d812424fe6d95241f7016e08a35007cd8d01b305a94414592d1ca0ce9a205c558b8729005424149338735c2e14ab9853⟩
def b589:Cert (0x14200100000000400000000000000000,0x1001414040424040400000000000000000000000):=⟨k 8 16 0x94e85506c603472518c951f1695b250b88468e8f553e800835546716e583241055d3f648787c4bc944655c3bdbb4d49272bda558131ca1f4133885295b93221ec3b3264de7b5d935c3b51e2f385c153b3ab51e1314d7705b459325337da6ca3da23021eda271f0ef2bced3aa74e70026d614d14068e22a7cd6f78fa2dcb027e4f8244a58d1c4f94542dadc6554ba389cb0228cb204da0a6dcef2bca26a73c96a56e072e24b8543cab3a779eafae6368754d533e5715cc96c3928b756656da1ba7cb9e3a98ae64331a957b668c741a9aa5a88b5de8b2ad550f4508c68f1b1852003c4014107b58e409c0304962004dd186de0bc4a6ecd4b⟩
def b590:Cert (0x104200100000000400000000000000000,0x1414050424040400000000000000000000000):=⟨k 8 18 0x835b95432b0fe6699a4dd06545dc76c3612a9b5b0d2220dd135d975933f431f8186cd0d6899e447188f592a1ed57305c845074b7145536b876829ed304ce5c62106ed60ef235de4dbd1550e864446e6d5736add64fd3b5251f223555a13bd779ae6d0804b8d568664e95c50bed5c61aea03a9d35c106b866f9a27ca8ea908538680d0342b9a9665c5ca7429667b9ff1922b608a5d1709da6e68a8089b542ea35ad05315b0432e070de78bbcf10d7ebb4dcf50a4d7032ac96d8d1248116e4510b32c56ae954f32e2c6fe488a0836cbabaa5b76795c82794fee7294a06199d288dad8b550c99619226f592d1ffc6a220ad0a7d368f6a32e07399a6e550d2cc1bda8a5c13e4bf38f07c3⟩
def b591:Cert (0x10002004200100000000400000000000000000,0x1414150424040400000000000000000000000):=⟨k 8 18 0x227c11f141a3610685a25004364bb33668a826f6ad140b4207cc0d082cb2552e8b64a014bb14b45d081e9d984d47eaf441d86ac5028b6a32d136101138ca5207bc68e9dcd1beca66d7315a2e3365b5853a53aea0284ce94ebfaad2051dedbe05325520a1d28b74996aa64d59338b05c0df59b04ced35dfcb2a39b75411606c5b5a64f8348b92c7965535d53⟩
def b592:Cert (0x10000804200100000000400000000000000000,0x1416150424040400000000000000000000000):=⟨k 7 11 0x4291c19c5e44c01a4bb414cca0689f2e22621383499e7f5cd4afa909c4d635c6d1e39c9904eb044c51bad9dd4d803d0826b766697a81a3123c0940534529aaa166354f33429be4cbe2d8b⟩
def b593:Cert (0x10000004200100000000400000000000000000,0x1416950424040400000000000000000000000):=⟨k 8 16 0x4cbdfe44b05a1d9931b3f48097c725c27062b4576fa1d66c256035098f2ae9788978b06d4c33e457d6d1e332871369fbc4e53e5a5635dab1584a2383056a1ed5ebd105f93b352e52d5cd3378f04986d42d32243e2140d164f6a21b5a368716305a2b5081168a012992d02ea76b364b692b459e49e34d4b2da4a756b36bf7959d1529b3362cc6f949ed4261cd005fb84b51984cc264a24007b54615c6d30144cdaf064adc454044d412e8b09452d174209add9b8c56b52b381d9ded1ef04b9b358d667562cdc07c5650fd64a1205bcd72603649a98adc1a5709dac3f65a981d9b8f2b⟩
def b594:Cert (0x10000000004200100000000400000000000000000,0x11414150424040400000000000000000000000):=⟨k 8 13 0x3264bd52b2b3db650166d92249999347420766f34019e087b6cb099d06b71c67cf765aa10d6e0f6e17e244a702894ce87c4ad6b3db250981e8df27667b5a9e495a4dadfd6f4c7bb779c106b72d06b5f64d922005add53901aac8e83588c56a9012fa07cf5a0873073743e50b2660dcb7c932c86f767650e8503b9a15cf6a8f06e37532417cbbc3e726eba8c704b59ed815cc2e5b60f35d52f36588f6b15a4cbcbb31a73d133c3e657cb37910e8b5ded9ada11af3⟩
def b595:Cert (0x4200100010000400000000000000000,0x10011414150424040400000000000000000000000):=⟨k 7 12 0x86bb84da1b5d26d73ea266e914986db43ae7ca57b5212663469304cae765a0982497e98a56a8b14d0ae66a4cfabe562725bda8344c9ad4bfcb94d4044f9154950c1254d464dd2b524d4c5e66cbf992aae635c4dea6a39b5cdf3026b11af3⟩
def b596:Cert (0x100000004200100000000400000000000000000,0x10011414150424040410000000000000000000000):=⟨k 7 11 0x72a0d1192d62e1c18aa01c950d7134882b6c64b4299925713687ea4c82e2b6ce090a73588e07e37d56a8b04c961354ea79136bb1b0099a0d04b736afab44a013c17c5fe1b14613ae62a86e79b601326bbda27b2e53b55ca1001934d94161468d036409a4a6a5bb3⟩
def b597:Cert (0x1000000004200100000000400000000000000000,0x10111414150424040410000000000000000000000):=⟨k 7 13 0x634aa133954a6875cc5234cc8267370686a13d119255438549c3b314b9511f274aa385a118e549c15083a50f69a656b294843a88c2674ae7358aa082c239db6b8d09cc208c94d8034396c9139d364d1c969575c9a52fab79b47a244d7659611de512ec8262b0427719505e6a8744da66ae444eaf6b⟩
def b598:Cert (0x4200100000000400000000000000000,0x11111414150424040410000000000000000000000):=⟨k 8 19 0xc6087b98a26d193e5e2e8a1fa9540c5340e95cc52196a7e4b4991e25e391e7965529a192b8c19a1d9d651024a685a10553e9d281f546499b1a049ba3a2db36108999a95610e95cfabe572660d626c2268414dd14c9068225175c2675629251ae0704ef69a6795387955a28fae756091268818e5f8046bb4a2570188354a57018363d0eceb36336a0faa4b406d4e67425b81040c89c6512237074c268d880eaa5d59339ad269176ac72ccf5ae639ace8a1bb33543b4d11e081da6142c78e541e6c166a833543c0e94ab807260fab15762550720a40b9b35933353194e4e1691380c25644f6b⟩
def b599:Cert (0x4200500000140000000000000000000,0x4040424040400000400000000000000000):=⟨k 6 14 0xf1a8c028cb83e29041d010933dac375a7dc4013d77952e2ccd6bd5cd22473848bb1ae781338b1ce92343225ef9b4a3073a1a454386393accb⟩
def b600:Cert (0x5200500000040000000000000000000,0x4040424040400100400000000000000000):=⟨k 7 12 0x1543d84515ab461e04af2f35b896255197cb4099f9251cb11a97933cb124cf2e1ad78ae5671636d1a20cb294dc779dac7686481be5f5613788e3cb86a5a6dc40f5a7ac1724a71cae405ad20c95cac623⟩
def b601:Cert (0x4200500000040001000000000000000,0x4041424040400100400000000000000000):=⟨k 7 16 0x8a230b9a981c8071c6569c08b2639d6a8e133e51a0843d8527358e44196136b9dbc9b0d64267f962b2f84d698a9f32f03b845c9e574ea561f0cac251cbecc97672b25ae3a192db064c5873fcb112da19ab1696a74ac00fab359e25319d41cc73b592f100b1d7884a4d6a5f655947c5d2d8bb2acb0e5d6705873fb2aca1e2b161cf66db6666d750852ceb⟩
def b602:Cert (0x4200500000040000000000000000000,0x4041424040400100401000000000000000):=⟨k 8 16 0x2b324e9ca61d869ac46a41c2d47ce2c06b531226946cd46845a6c06b10eb32c069a933322cc6ce4c904653900d20a59d63311b94a4b552fb2ac726240ba1a2db004a7a91cb28df256fe4b8cf6f1397c9b034cacea19a2d314dd4f2cca42635031d61589830813139ea72f560b2d5066ce6b0190df0b95a22da90ef92ccd0d14be2e16c70941e7b044f4c432ea6f5312e8344a00d06385666403d2d1b1c5c744a3703a4e68a5756086ae1289016779138d2c6a5d0d000c8a0f7cb28aa5ad0a3665b16cb14aae2ea4709b92a5701b6128e580dd2f28f8d5a64999540c91c4e7894a765289595392933daa44e1d67b71bcd23c463babba00d4160698cd0044c44e25352cb274c4eae59523a8a7fc4e7e406a9ee5946c727569b32feb⟩
def b603:Cert (0x4200100011040000000000000000000,0x4040424440400000400000000000000000):=⟨k 7 14 0x1964f2a35289a832016f326096a49392560911e66940073a0235cb5e0d7093391b749a51166a1a03abaa0cc5385b742ceb90e46bb2d8e7abc1b14c32e555fb33afd69b8e74899b528dc6e75ad391b44d4c786db2c64c33097bec397143ad4688e46883a020d773569a33⟩
def b604:Cert (0x4a00100010040000000000000000000,0x4040424440401000400000000000000000):=⟨k 6 11 0xa56874a41488e1254d4a1a1ef901a324b4f78872e172a0a43a5a056eb5f694d466a475853⟩
def b605:Cert (0x2004200100010040000000000000000000,0x4040c24440401000400000000000000000):=⟨k 7 12 0x1c80b14ae4c48a43a5a2cab8da8a170e9579a4d5a635a4dda12f0d785c5a752d6a36cba91b361c1852f8683aed68d4df47a0ca29a5cc36ad0e8b8e5ee5296ac39006c4d5ae784316887d28d2c6500d46f1e95698570ae5dd4c2d15188c399ac442c29933⟩
def b606:Cert (0x4200100010060000000000000000000,0x6040c24440401000400000000000000000):=⟨k 7 15 0x54e6a5e00881699354b13063962da9d2b11560b5498f92e32535c6045275ba149cb1ae946ac008e29e398b334dd1b2619faa1e634698ba1ac4b034e580d246763568e77e056eb4a6a330a675a334e705427e73415227251d2a6a99de419facd72a115f18814e48b33505933⟩
def b607:Cert (0x400000004200100010040000000000000000000,0x6040c24440401020400000000000000000):=⟨k 6 12 0x1500390235375721ca5725f2990ab14b30c18de1965490ffa0064d296b5a52d8f273d68a4e0a94984d75c1a91ab1c964337b3473659948d5a073541ce80e6396e68cd930cceb⟩
def b608:Cert (0x4200100010040000000000000000000,0x400006040c24440401020400000000000000000):=⟨k 8 15 0x4d2ca9316334c46d9a71b90d6595e0cd9ad49c26168324899b52d3fcb931433725982b54a333acd5883bc11d4c6b16091af06570ef3c232b41ce19ccdc3f1cb98e40310cdf67636769738677ddfa2330a1d713780e4c154d6a4cb24c523adda2333a050e6c96b4e999ad9a5545166ad0d7d3f592da6cd018640a2671b546b1e140ccd7c351bc26949d33dc85032481235254cd69e130484d3034b535af0b8f91a026135a916997c073400d6147b609fd3f551a64e29d570e12d4322d1646b51abce0d5d96ee6957941009292efc33da35ea95957d774d5735af149faf1e46a933a7e5c96899fae06ad69ecdb4cc7d0018ddd0e5ced26688668c2c856149da1c5a675ab3⟩
def b609:Cert (0x5200100000050000000000000000000,0x4040424440410000400000000000000000):=⟨k 6 13 0x3b209119a482578980256502e25651f31404dc478351a54e2b39588326a3569b432110f0d8b⟩
def b610:Cert (0x4200100000050001000000000000000,0x4041424440410000400000000000000000):=⟨k 7 13 0x28d5628d4a7eb75880492b5109c0106b3260bc88fab7499202e1f294c9a2a13506bece0ed34aaccc98b1075a8df3d2946ad77931de7a8c1f34540850ab26b1aed69f1298387693799316b4d56dd65ae0b5b992d5a1730da20f935a93⟩
def b611:Cert (0x40000004200100000050000000000000000000,0x4041424440410000401000000000000000):=⟨k 7 14 0x12d56171d569599464d2b012d1ad16f9f9cf04b707691ad92add28c5a8dca40f5f0ed3b4c3381e90001ada239483862325e5326ea94e43598d73b960fd50f008047d592a112fd3d70ab18bb54ae23064c5a769b3b0008a8086c484c992b9e6be0b9e51288d0b26293⟩
def b612:Cert (0x4200100000050000000000000000000,0x40004041424440410000401000000000000000):=⟨k 8 19 0x8543cc8f4042aa069a51adc71b73865e83d1f32b0db1b5584179a04a3971b72f72c1a299c0e5a561b70fa5d6707252865deaea19973a585b1a10670c9a656aef852a5de026699e5c42c86fd7ecdeba572c1825c41834bfc80167e7ab565d4333ae36ede9b4eb5cc3179f02cc30b988c130dc1bbf6698b4cacca3a65883adb6c375608dac9688c51075973149d0772e12d32bede288c6df0d8b8cc336f6e4274e5a4558d97254dcfabe0bc28e92d85608ba4a4332e6a4ed31b780710bfcfd08d2e21641eb4528b90eeb92e6858b34b06b9f22efc90e62c28eb862196c5f4d2e0b149ad3⟩
def b613:Cert (0x14200100000440000000000000000000,0x4040424440410010400000000000000000):=⟨k 7 13 0x59d3675166932c8754b60031256d63902291d756b370b9d169e674899c3f660b768ebc6d1357da3a2e70cf16a3106852228bb10692806d74a04606f4a00fb669d46262cf162517358adec9ae2084c42a78a172803e7e3469b536cd2810d31174358294a48a56d6b41671b4eb51bc0e899853⟩
def b614:Cert (0x14200100000040000400000000000000,0x4040424440410410400000000000000000):=⟨k 6 10 0x3c95066ea19b5d28df4ad4fd90ca664b6341d759b08345164a0108569d0f6d86a9e75b5ecd869dfb50cd685342b166598242e06e78416133⟩
def b615:Cert (0x14200100000040000000000000000000,0x4040424440410410400400000000000000):=⟨k 8 17 0x29b35fb569d5759a986d2aeb20166d96d688f57b5a3808bc35721a8c0679f1245953b4bdfa106733afd40ef474466b226501b46e5763a4d757795a74ced5e807840c5c9616ad007e10b857a0662cc9458135ebac9158e8b04e80e3443c7a893c46f7ad737442c69461b0c9a2664b6c516b9ebf6a1b8223a969358b33db4415acd1aeced60b469687594d16614e39fa900aec116a0fd42bb08e6734830fca0ce6924f9a3419cc15723414e39e0c958680cd8c8b45d0c016c697f92a69c0985862ea6a31f83b7b99240848233e05315e06398863d2a64c1a42f13da3414c588b6c6c2ebf18656994946ac569861734a3ac7262c210d6191217128ab3ce958166f5fd3⟩
def b616:Cert (0x10004200100000440000000000000000000,0x4050424440410010400000000000000000):=⟨k 6 11 0x28db208d2e68c54027331aa5f02608d2e06d52c99c3d9ced4cb10cb15009cf8132d36234b9a74e13219a8dd3f05226053⟩
def b617:Cert (0x4200100000440000000000000000000,0x14050424440410010400000000000000000):=⟨k 8 18 0xeba4b40428ec50052bd75f74c68a582d32d33d7811c655e428b59931cbdf3783047a32073da4aef3e7c9350c6d29fa5790e38f2b065c39a014f32dbc72e49af66cd29e44eaecb170468a513b82dd1a8d4a7af9728b98305a9356b3262b45823866b364a9814226d277ac8b0e9a0d32d69aa73294b1a029e1a9a243cca1f6340516b64ed70b6345162b615a9c650f0a694978391a44a25bf9489444392b4826c113dadebe19672969491b1d2a92538536290538da239220b8445a7c3064ccc6810c6d0027560b54b6b1cfd29e4b4e9b4e6b49a51fa50175b4e68399cdbafa02070eb992d329a23c4d5e7ebbca1e03a08b56aebb4880a7c315bc1684cc6b⟩
def b618:Cert (0x4200100000040010000000000000000,0x4050424440410410400000000000000000):=⟨k 8 17 0x2122f740b447842c288b40894cc6f86ae8b4090ac10e898b928543da84c92c1da4405742b0b36142c0769f19e6298d60b48f2434f5a290c42b68b3270c991118742c9110f3e0111debbcde4289cef28cce835c90b2952865c99ad33c82d1a2e55119fa89cf88deb27c0ad4b151ae08c854b0a79916675d2e1cb2a54a35ba5ebc135ced3a43374bdf991af01d2332c8276a8858f5d2a9e230644fab⟩
def b619:Cert (0x4200100000040000000000000000000,0x4050424440410410410000000000000000):=⟨k 8 14 0x849e5180735be342ff21483cca3029b280b18654f2db64c599ad25a664aa7d93ab51a8788d4681e8211f30aba7af9359c0e5a11674bba0a68ec6edf64849d3a61924d166ea04ac10346426609f1a742b08b8a87dd78c6b25d160c9924972888b7d338da14445be8b3592cf235bd613495eac210d6d401d2f832133e1e2a1f740b8be2c6854a8cf12648c11a648cf1e8d8b91a59fd4dd0de8cf949980cf6a302ac2085d19933c8002606b50b16625c8469710bd24668f0675c53⟩
def b620:Cert (0x400004200100050000000000000000000000,0x4040424040400040400000000000000000):=⟨k 7 13 0x3b294aa75a158d3b2a5e01d269ea4f80cfb2cad44a7dc148d375b0269a334e42813921365095855ad08cc8d6c24aa07b405a659d21264c03423874ce06953ad2a5668952173d1bf4ac022bc485c32ceb⟩
def b621:Cert (0x400004200100040000000000000000000000,0x4040424040410040400000000000000000):=⟨k 8 16 0xb49d5a5296ccca1baa624db667464ca0464c5f8c96a77222db408ad9992cd1a191508f24b506805b174b5052d4e6647580e17e801d759a458e588e1080b4e5a810cb16989cd8baacb2943ccaecf81190d23a022fa32aaf05b528035ae97c2df94358a4eb327d93272f0f19d700d90129122b3bac64848e12801f322c72e00227cc768d302ed4c8adf17007321f34e68a0c26a535265922120de2c922da95e127cd49bad4e01ceb5ca70924047f9e3db1394ccf955e0e172c495739da109dd2844821c190c869148d4e649121f106cbe79572094d6b2db80b680f12e049951d64bd9c1c9703⟩
def b622:Cert (0x400004200100010000000000000000000000,0x4040424040440040400000000000000000):=⟨k 7 12 0xd9c4fd61500d4796476ef99a73b7ebbcdae531a929bada6ed534e6b149d291aa6bc50b9a331c882a856b548d640f300ebf1b4c8a233058aff4e00c6aea982d0e5d6aa610b8a35d9558cfa6cd385aec466f364aaa46bb24819d0d923be69c0ccb14ad053e5c82a69d51d3⟩
def b623:Cert (0x400004200104000000000000000000000000,0x4040424040450040400000000000000000):=⟨k 8 14 0x6c9375a1a03d8f1b0721bb1e690166f351409022909a735da904100b9a3f474fb2b4e10582521f405d5311a2371b62aecaed8ad5385b3590166d5b4db6472078d6add82ac4d36cb6a3a29059856eb6002b9000afa3a6236ca199b4e96535850b3aac26e0b64e5387416132ab2c932aa68ecc26bb23986703b1ab25f6fe49a582a1547095ab7640cd99474a3ac42e552b82cb66ec51b54b26adf3735d9a3369b6c2e05743516a5310860b66854ff6971ab7640ccb⟩
def b624:Cert (0x400004200500000000000000000000000000,0x4040424044450040400000000000000000):=⟨k 8 13 0xb6d5e25de9f36319b01a9870ac2120d5a0d17a61790ada919b2ad132032c53030e4808b3653584419b319a0425deac44dc2706a418733cb4d06775d46f34149ce17724369a6cc19890aea80acb69ad5c4d1164c59fed0e612e687319c2ac0e457b58a4978c27898269c2267b4eac965f972c261c467390e457c2412eb7713815dcdea09d0412066dd85882a069613b20e70ccb⟩
def b625:Cert (0x400004200110000000000000000000000000,0x4040424444450040400000000000000000):=⟨k 8 16 0x24a00161afeca1056cb258741ca4dcb6ad603b1eb673c3021b7539d51ab0a9a6497cdd31da4424f291321a0e4691c926cc12744c2a550f883b1a4dd16e021b5273ec8908b01d8d360560cdb255c093b2414342cd6c26efb1ab05a665ccf6b5124498322367234bbe0ea709261b74e604aca71d6cb2382d2ac16ed639709c26644eab6c91f74eca5090a8c44192b57255404926cbda3a6a9215b257c6a02755be648e90f34ccb⟩
def b626:Cert (0x400004200100001000000000000000000000,0x4040424454450040400000000000000000):=⟨k 6 10 0x26d9285a04435b12275d66c19385325b30c9464663036bde44dab3dad451a128424166334da44eab⟩
def b627:Cert (0x400004200100000000000000000000000000,0x4040424454451040400000000000000000):=⟨k 8 15 0x3ed521f0ea9589b383aa6d34db8662b857a969b1c3669342b9a62cc1613e11746100a7ac06a7a845d58f9220f9d475d97ad11ad065b628140b4898b3b57bcf3348a0b30cd8dd4f807d24192f0ea9b57db7f915d484bfcea5b305420163449d4e39b4db6470d992d6584536cdb36cc734667b5f6f0d4815928512a33aa3567b5a84108491c92628468448760c4d591375b14b4e921312723982d8a271ab3daa46a0ac3244c598332ca92d815590ab0d5930b380081ce96de699b52702aa99e78071ef3cd8c4954ea7ea0410f92660e48481344315d58cd99ed23e1ec3e5384c7ac4844d12259e1bab510b5bd674ef3871165ec9a898a4248101ce9de4e804df3644c2262ceab⟩
def b628:Cert (0x40000004200500010000000000000000000000,0x404040424040400040400000000000000000):=⟨k 7 12 0x1c925b0771e512e961b528e592d0ad12e4142354a0728001181dcfaf6ca0002319a9c4a63452c36e1159b92a10224a61434108a4372c08b6a4ae891a1a6209b70e1159d40970e50cc2be9a33⟩
def b629:Cert (0x40000004200500000000000000000000000000,0x404040424040410040400000000000000000):=⟨k 8 16 0x35a441a79c08951b80d96388dd87e37f851db6237067e351bff239f648fc034028e517a3d4f9cb3f5ff80c618142a0224e42e0d97eb02b5fe7a32cc0f6031384a049cd3c0fe60336623513d4df6d3089a26d9a06859a9945ba539dad2202c000d9d5788d089948e23b11358f220166b688d88319a03b535ba4fc218edbe10c49b709f3f980d398b325822552110467b7f84487a859a7344a2489ff1012c0367c36af7247dd1388c608c0e17aed6c6eb4088ae8d49c16615d0d226231e38046dcb3a9b699db2386dd806ceabc40e9ccd69ad202cdaba5b02891815a53⟩
def b630:Cert (0x40000004200100010000000000000000000000,0x404040424440400040400000000000000000):=⟨k 8 16 0xdcb1ee97c91bf59d726e93749992fd3a6753bda37d33524cea9d8d6acf6f4d0a81d4d56a96120433a948d96a0d4052525330daa46ad19bae0a03494e4a41074e69aa4ebe29cfa553b1b4ceab1ca931e79326391ac52a4cb2c7b24c98e46b45a245274cd86e886ea942d2aa19a15f0e76f05e573f1b55e4555c526accb3072cb16b79a4aa0ee3648f3829613605002609531e94e5a93abc587862420a5bd15c88108f2c48424c6b8512e0b0dc8c4e414845588e8ba5bc78074462714813499a25484cfafdcc7237991128b1789be1935674cfd649a84ce51a2ac048d75a049a654c698207f842221a2000490221f24b88b4090a8b2aef6f05ac4614df6937e684c3daa5c0f303a2e1696448b7b50aa8b26756fb416f08145931d3c2013269d73aa85ad5a53⟩
def b631:Cert (0x40000014200100000000000000000000000000,0x404040424440410040400000000000000000):=⟨k 8 15 0xa93cb57842d95ab07861d2be486c186f8c2859c0656a6e7041a24f6a0d48d889fe603bdbf4da65166d5a3248310015809af445800b47134082cd145881ab09b01aa3815d1709c10029aa1600535216f901b2b5f633c8016734c26ea4189c3600d36d113213e7f322cdbb5c819ad365178d12048e62b2502bbd10b09934c55042c040b364b065cc540984d2ae4f8ce9c2f7040d2ea4899c3fa614e134cd0c9dac568d091a80525a3f9b25ab451bc849351b3457a1268a2e13e0ed8e000264348273020a7b90a0044f9009454058a400131678f82a60f56005af80a7f474eab⟩
def b632:Cert (0x40000004200100000010000000000000000000,0x404050424440410040400000000000000000):=⟨k 8 18 0xe94ee44c4910b9812c3b0e04a1613089d5106d16dc44d5139f5f470ce9694467c4524df6689fac0fa0574af4c34200662ac4c765b1f8dd1fa8841da5eba2e66fa82e0ed3ac5fd3aa7c3f5165d1f28ac6d1201ae7cbae18272b8f1b4b9812077db878f55cb24bc711dd517b4e161877a62802c4481746f593a62c066a92e70da0318f8154c550084580148386c9c05962cd6c0c09d175ce36c0e01c99ac3eaa996df5e187009458a8899bf54404c898ab10d4940b06ce17bce9c275c082ceab64b244708b0889cd9265c6a0013ac888489a2619a7546cea9c3ac8d0b2b22caace9f56292a792ce839440d312373a0b0061b6cf360ede1816158345bfac036755a53⟩
def b633:Cert (0x40000004200110000000000000000000000000,0x404050424440410050400000000000000000):=⟨k 8 17 0x1136e5b5f8544241609243c584e7d325a65737db6cecd822f00d3539cb6012b996538041a60fa7a3a2d955234f16ca651709fa418088d9f0da647315a4c3dbfcd39853654e6a7e849e24b068de8d468923423418a8d0d76220f085f29f0a8349c249178098030670e04160f680c16f6507804053a1a072627339a0019cd385ae5d7409ca3e17388722ba0337496499cd30adc68013811c9c251cd44470b1694b5dad027280118d0b294c4009cc865b440136bd491f062b25a24439309cc09806baad1401331656258d0272d94596d0252f0f068c924443e83da458138030671b7851f4b40530d9c38089a9012abeac129cb0141a1a60d2237c546205138432da03bda15925f8c4a6f6c23a70d83555a53⟩
def b634:Cert (0x40000004200100000000000000000000000000,0x404050424450410050400000000000000000):=⟨k 8 15 0x188d13289ef0189157aa2f47ea0ca20ad1b5821064f00535495289386c0a4a7591acc9105993136e8a2e6894eac96a0db3c16e8c580b7095ccb6e802f05d5839982f69e6d4e25362f3365844db45a74e59433da25332394afabc1b240bd9610e8949ca91d3ab9cb654b4a0a9d3226d32dba126e82a20d21e0f182427ae1988d934c41a74d184d28834e6d168e1992da60528b69e6741d3ab32739049d349aa596d1cd96040e236128a5aa4e9f568ae4bcc273183089c4412f5c9580a7d1d349a94f698d6b36ceb3429c2e8d66a5325ac0284b5a9c960ed5a9811127250a174a34b18ed3a2531af11a9241b4ce668d05516f5f0eab⟩
def b635:Cert (0x400000010004200100000000004000000000000000,0x40404040424040400040400000000000000000):=⟨k 7 11 0x3ca035bc78520ba2e689e3eabb215dd297d910ac667244411562b65f0463829e480f84738ba6614da6f4d4600e2c16b722943413e153e2e86f1e0381a28324df26680f8f450614c28cb05a800190b3⟩
def b636:Cert (0x400000000004200100000000004000000000000000,0x40414040424040400040400000000000000000):=⟨k 8 15 0xed3a19052e6991f2092b25a647c4bd6b79a64a07c1a2ac948bf10a8ac72d9c494c29be507141196e325a15d49dd74eb9cdb2ce6e13d9b64808988dd6fadcd4ad6b35cad2685058ec14ab1af76113b4bb08984dd6d96235e709b784cb164244fab151a3a1a8dfc3abcf3871aea8e70982c082067360293c48843900162a858ecc960fec20147461a8cfb3070aa2c946b9f029a251800281993da904c819673499f16a59661957c7036b738153566a54d50344a9374a3219c581325a04864e5a84c92c1e2853d67354ac8c98babcf69edc1853d473b4b0827a41b7400474af48a5362d17a4a30c18535659ea05432143f4a181474f321545b54ed52c223399a640ae8c32f171786a50c62c09c5829b0186b589080716e96a0ac933921b50992414d49973⟩
def b637:Cert (0x40000000000004200100000000004000000000000000,0x400040404040424040400040400000000000000000):=⟨k 8 16 0x6a44767ac33c5eace9eb0dd36f57c4ec11c23419eae18ec3a2d66b07e2cace69d149af74482e04507678c10cebca0a4c5489897671c5252d013a082c103eda431a2cc899c5f56a5a0d6bfd6198538a01cd39a2cd49950138dbc4f94ae82082b8896a96ecc39a66a8745a9286e73428d9735a9951cd36496734d84cda9499734da6414c50a716f9aae2f5e3ee89c44e90d20ccb1622498a44e195562f1614ca984d8045606bd5eb02564598cd1a0a6f91af533e0614e346829f165580dfe128500d81996ea8702553253219a9cf178b0a64a9c020b301ce42b9cd1671cc068516d166ecceb⟩
def b638:Cert (0x4200100000000004000000000000000,0x40400040404040424040400040400000000000000000):=⟨k 8 16 0x4215c28f6c53f5110c0a4215d57c72c93136946e1957c73ab49b991014c28987b6cb6934990cdd21cc243099d5f1619827209d28f8e38e6a04cb3412a4b61abc47890296041ad0689dc899c0cf3c544a780d061468623028b99b006851d319a142cd49bed0be730c0e172ab14806e2370a8640e2c940e542a5cdb6c70f974dcf812e03e59614d1249ce310041c29c5d52242a299968b70a8c8599d64b4f21cc469b319a9c0a167890ae387089bb3⟩
def b639:Cert (0x4200500000000000040000000000000,0x40404040424040400040404000000000000000):=⟨k 6 11 0x12d75bb5870e956b26a8eb0e63315114179b41c227c913a9280340441033429789aad09c3ae064b578750cdd4a8437309734898ed22e275e7b483416a8800d16206a5d73⟩
def b640:Cert (0x4200100000010000040000000000000,0x40404040424440400040404000000000000000):=⟨k 7 15 0x3b51851df651e0c46596dcd4b0d169d27ad060aa62b408bc166741db1463d1865a4d252e615ce4d9747c2c9d196bc0240d46f01164bc226a3438bcc6064bb811790cc68d64a1b9770240e3685403ad495db⟩
def b641:Cert (0x40000000000004200100000000000040000000000000,0x40404040424440400050404000000000000000):=⟨k 8 17 0x42943ca9f61ac84c3562b2ee31136b49a650a514b8278c0cd90b987032642e43335c5220509823a5b1a21625ae4a1bd9218651f24bcc985cd46e063c6896d0f11a11a966a350c1004e074b41b9264acbf459906703748502bbdb09b2dc1ccb648578e78b078a79b6c90cb2151ad1850988e80a0ab32b8a5d940c32f5a000d450cbaaceb51a740bc586cd0a35cb0f02d538030a6a9221231352480a09092a26173649770a1d69342f0a6d755a93⟩
def b642:Cert (0x400000000004200100000000000040000000000000,0x40000040404040424440400050404000000000000000):=⟨k 8 16 0x62746650fba45a14d92208992d0aed285a72643341aa59916739522182d526a64c92c19e489829712261423c552aa256f5ce4c809ca14220529799dad8b91a643df8815eea871cb204f32541540ebed635d56c97a3213058350dd19caf7892c2505844fd6a815964c84b46b0a71ccf69ed8675783136a07a0ac56991caa0a6736af7a32cebf573a52d20d2acb27932a3b15965963d296bc58ff2e3dcd4ae815759abc280c0a2666a952597371a547c9205c411f2492ba035814b8ca92f341bc2af04aa80d7032d4683302699bbd587cabc19d90ad1648a8c00200a8a19675c0d1442b06f03424d1625325a64c1890192dd2ba011cc96c0c29a93⟩
def b643:Cert (0x4200100000000000040000000000000,0x40400040404040424440400050404000000000000000):=⟨k 8 14 0x64af30cc4accd96d619c6013b1a2c3a070990cd1fa1bc2ba4d521bc2bf526453852ad2f4202bb48de23005386557c355aa50d97c986cbe19652bb8ef95118816d0d2b974b158ba044e19564b7029e041acd46b152b92ce6855520d4ae1933819e41bc202cf0e0b2d24c0ad36c33aadf6997ece0c0194e4caab0a7891584b9c365d57690afd6d5008a197033ad4685e4726510b0d879800cf43640682eea56474e03b45874866934f69730ac968120755a93⟩
def b644:Cert (0x400000000004200100040000000000400000000000,0x40404040424040400040404040000000000000):=⟨k 7 14 0x31ed32e929d943f6707a94a703cc930dbdb28bd6018efd6eb1a1f2d49383ea533aae36ea61903c2133520de990f5239d170cf689c9234cf8a5e6442f3e2f93740420f880e9d9c1f66ea39c0d4f16036390129a938672accf8148950a91980dea037be4cde3d1980d8e74cceb⟩
def b645:Cert (0x400000000004200100000000000000400000000000,0x40404040424040440040404040000000000000):=⟨k 8 19 0x99ac9b4891137ced9d32ab01a744ba2ebdd5f0840c19a26dba274533abc19d4d930c8e62a8203564b0706ff9baaa4313364a57503aacd9b4d525b0d851a195474f14159520d5d551d336056b98655e142cf53c786603568cdd6810e82ddd6e07ad18a40b8ad53864b60b99d1ab51a04e0748624d28dd57991a51aa4c5f274be2c5506a4198101730258d56f993e7c5c0f3207be507c42c45bbce985745825a88dcbba268bc6000405dc3382020aa6d58278e542475a2a24b2d19d42e6159e4e9d50b129f2d03e3d70c0d97ab023d0043a0b05648496059a1ea0516934982cabd29913⟩
def b646:Cert (0x4200100040000000000400000000000,0x400040404040424040400040404040000000000000):=⟨k 7 11 0x1c91bd292499eca0e12358391b1c4a70305b2340bed3860a9d0d9d4b65338755c2bdfd4996594b14a90137502087db44a5f0f8b651a8064e200ea001127392ae73a3e0236497006a052eca79fa992000bad13647cceb⟩
def b647:Cert (0x4200100000000000000400000000000,0x400040404040424040440040404040000000000000):=⟨k 8 19 0x58d28dd5c5874abd369d2afd1bb1a6d534dea6ec3a71629bbdefb0244279a2cd293b4eb69c098a4523a21717a963d09d691ef575e8e8b74f1251d91cd26f1d92a4dd84b1c00ecd0c98e3b059946c19da54bc31d86cd72497ac1a3a3d48c92a31216951fc5faf1e94d73a3683839e2dd99b119a4d86664e84ce2c9692df271c120b14992d19b4792a9623e18abd715526d06675ce549393af6b84e499c0399b1d98566aa4a3c526dd18bcfb2e34a8f4a70f12d913955d05675e26b22ba3e51a41f678ba2c06d1e94d4b01a037a89cc2a394c01a9ca647028868119092a36601136e0ce7200985494cb9c6d8da5cfd5294b5e4e502b3868904a754e06ebd911bb77da95f87a192ec4a1283381913⟩
def b648:Cert (0x4200100000000000000000000000000,0x40404040424040400040404040400000000000):=⟨k 8 17 0x9b7121be0896341ea5524c2c5ad37f9167087075268d7234220b31da4189e20e65c6d46633cd587c1051d46197d953e1583104865c0f8ba2dd6f0648b0c801d65b7a91428c75c5c27c20a5c080860388ca06e9926a0b08983355bc0d699f65e1312b9e145873fc801669b6199299e5906644d06c0dd9c3b4126801f9e1a6da2262937648df5628e516742c76146e96a70985b7a9a8d5cf052597a92bfc963429745b6401b344b224a2e48cb7640cb327b509874ec16433aaf171468c4f546e0ccd82a7c22195728b15014ccf6ed1d2e6cb69ce06934b8d9d0a5c8d36013865a46fc02911f0e46a72d9d43aeab91ab94e60c5ca332c890cf56083e517c5853⟩
def b649:Cert (0x400020240100000000000000000000000000,0x4044424040400000000000000000000000):=⟨k 8 16 0x1d9cbf9448c525b5064ab39aecc98240ba34a998c5b90e689645be4a915d993014f8e422d944b926cb8a8dc84ace6a44b4841261aa654cb50a993c81318761ebac8938ca804b16aaf5892110b9505123d62ccc6196025e491049050c58958c52020e248582dd5ad622221a821a41dbb5130cb7acb9a2a93204b9150904ac6d582c1c15eb266aa8484057ac86ca079481c4b16694fb2c212542095ca56b12629484c126049cbe3767d960247acf2d4b42cc485089d989683054ae5f043458e545aca89224cf28073e2c609f049bb304b04242649456add86a096ab1dd18c1249b1dd11703415ada98625b2de5864dc93f4432a7af8b⟩
def b650:Cert (0x400880240100000000000000000000000000,0x4064424040400000000000000000000000):=⟨k 6 10 0x36d0a7ad8f154010b05316206d9601499b5485d8dabaed40211a6c6c5a2a1177b488d8894e98f3⟩
def b651:Cert (0x400080240100000000000000000000000000,0x4864424040400000000000000000000000):=⟨k 8 18 0x11b5ca022579da9e50b34ab1cba5b1039e74226cf2b361cb62ba6da83cb5ce1f8432ead58b42c5648c50cf3a1ed6736d6c8db76b42e1bd642885c4d36a1e8be5b162b46aebac930f6a162c34d9ed8848c36ca19049e6d74331c0d9e150aa510464f6cf301c330a72606957e485dd1a6080b3cd7869926d6692618e867ccf68b3c869eb146f7ac02caa8660b016703a7a8b1d9c4c2992bb76db0c3ae33b595793cd264f3cb89c0c53b56b605982d8f26add8c582b170449b150d99a2a10b2d4697c1621f60c60352814167a8b009064a044dc685885a6d6ab1856334d8a109c876a881855826e0360e14147676a34b0d59cd166c3a4a8b5e2c2aa86816cbc9ab161d39ca28b36a763164ac02ac79228b31a76310737ca16de35758f3⟩
def b652:Cert (0x400800240110000000000000000000000000,0x40e4424040400000000000000000000000):=⟨k 7 14 0x366af063cdaa0627394b82609108b6bf10828180351aab1c8b65f054fa19551e5460c45de7c59e40e55c920724916c36224e501d0bb094f924b58bc64065cf2d17609289bae501f79a23cde6cfe9be4a8995bc2e0f12b41da50ad254ec22bb31218d14a2ae3c43b29ae31e0a849b1893bc8f1ce4950432da54e2ef21cd8623⟩
def b653:Cert (0x400800240100000000000000000000000000,0x40e4424050400000000000000000000000):=⟨k 8 12 0x8a0454604960079adb2ac9a2a0a60a62eb459aa21d0e6b0c79de643e788892992f83a6237884bde6783c2a7691e0979fda225fc623a543d89201aa3318d6e347bb9430bbb66c6530224a68b24842431da4782304448d09c2d9f5429bc41de71649cb2e6790a4df89267948dc8c60a800683115805735ca429c811bb34da846350f1e6556a54038285379b37872533fbb188d36bcd34a8ec6aa8598f14a8a001a479c90cd42cb988d6bc880f42249128b1b03cd9eabb4e41935031f21cc0694d8b⟩
def b654:Cert (0x400200240100000000000000000000000000,0x48e4424040400000000000000000000000):=⟨k 8 19 0x5c9410ab2847cd88c6983e18d307c6afcb34b5e45674265a52a741ab061942b0f582a07a0ca176207b582a001a800b7a62721250bb0c36cb89bcf29ac3b138ceb0529c4f480d2e462c619dbc732319a6342c6bc5020a50ab559d6f28351af05083604b6066a1635a2a131cd09ae4a548ec3d7a355839f2e83d0aa57620725d258f42aa2cd86b0ed531654c331cde859c38fd7535f8e08b0489c7166a34dd4898895e415d862c34a540f97927c1a05392c193cd50f2710106f48b6c673606ab8b1b16ecc5559c4340234d8c72aca103d40a46858ab13958024271baf93b0d2d59a4a9903e603⟩
def b655:Cert (0x400002240100000000000000000000000000,0x4ae4424040400000000000000000000000):=⟨k 7 13 0x1cd165863c483de7f4a44bcffdc62b6b6b8f0619ba31a4d66f3f856b315996d5087f1377b0c633acc6f03512782125942e126b5415e0c79ca67f68b218b94b312b52c10ae945cf1602d48184afc57582f5a6d150a725d65aa2957c755c474034c74931c475f5d8d54ab0fc0f294f88e892e3608bc9fca3e13b6af1e66342dcb⟩
def b656:Cert (0x400000240100000000000000000000000000,0x4ae6424040400000000000000000000000):=⟨k 8 16 0x2d4cb892b80d03913b7e51e10c29c0d1a943c83ca48053618e684d4e6478b1e89343cdeb0446cd73b608628673479c88da5c9a9075ed150938da14212268f24dea690c79a0c578b130315626da3ce8593cb3e2294b3e466aa97ae0211999a913d1a99e076a6705cba0c59aa160c32e7ca687d9119ac71ef550ac1dcd51033190f6b44a25eac6d6cc2aeb365d4586351266704431f8200936b35666758e681ab92540d5448ca14ec6d4862e526772a123078932aa3e28d81e2ed5948deb92cd4f284791eed9666624a87299272c944923c18a4480052858cd43cc09287d94230dc1248deb2662984d0dca06df8f97105755e2033cb8a06633580ccf9515c82372c4e17b218e46ecd4b⟩
def b657:Cert (0x40000100240100000000000000000000000000,0x404044424040400000000000000000000000):=⟨k 8 14 0x2a2192c7b244755b2448012980d22364a1005ac022ab8a866c92da039cc56e9d3c83a594739c89deb6abced90d323b2c1f573b5ab479f654b6ab461e2361b55a042d655c5daa0609b406c350b4509caab0a7112852d224563d7c423e4d912d462b16724c5f0cb320e6a538a9405571565a288934553019b63f2dab01b5445d9c0444364d16336c3565596d616015ab65f1a392c52d7a255659a7aa46a9f07c028261a3c2fd34565236b426736388561b55a9b9d280df30df2ab1267350b860a01b385d5165395414d0b068890727c2a7e96125a66a80b663660ac684f596da4da76c919853c24524c29b2dab4274b6aa9282e9b9f0e2ceb⟩
def b658:Cert (0x40000020240100000000000000000000000000,0x404144424040400000000000000000000000):=⟨k 6 9 0x25bd78a679c363f9689c1099650eecc66f1156af57062c192709e57394ab4261cc06d500d404bc46287c1d986d4a48e0c5973⟩
def b659:Cert (0x40000200240100000000000000000000000000,0x404164424040400000000000000000000000):=⟨k 7 13 0x3b2edfb367e8426097640e19645e13032e7e1bcd51b03d1b58aa50c173d679b503682375a51af95c8ec2662ac53cf8723f5adddd6cbe9c76603cb88564e84927bc65a5cc438de24f24e6971f0ceb⟩
def b660:Cert (0x40000800240100000000000000000000000000,0x404364424040400000000000000000000000):=⟨k 8 16 0x1a948dbb401b5cea91818cd81d58d64a25cab4006c802a8188d13d489aa6ad1b70a8780a94c03160351744011d24420dd992d83bb36b452bc262ab24b0438f70094139512d4ae064b58bb9a8730e94023766749192804a22c30da94861317895c1e952923a8530362ec3b0c2591b1084a7665cc06c039ac009071170075b64944f283cb6d54039b896003e2c462b60e5cc49d6f77924626e7ab3ce292e4ac20b444b926c604490241b0118cd2e6ecceb⟩
def b661:Cert (0x40000002240100000000000000000000000000,0x404b64424040400000000000000000000000):=⟨k 7 14 0xa5121e5074be3afa5e1c8f6a96c1882166cf0586d81833a06d4a74b856001d388581cd12943a6d6e5ead6c81201e669b1ca5cbca79ca76b34871c6234c62381a2ae5442a11249cc912b1ca1723848930212f3450080436de38812780b3810b6ccfedc703441cd3a7b5a4dc0ccceb⟩
def b662:Cert (0x40000000240100000000000000000000000000,0x404b66424040400000000000000000000000):=⟨k 8 17 0xace1565d9d892e1e44c14c9131d8e3e50a41baed7cb0c5e71e797671b6ab9db0c5e40c06a28575567c0426cb5c979648085a365b610a03170cb986517439217f2f80ad4ae468941e473706397ae95efa5c2c1933acc00583e07a3e6845e6d983a128210280daa42d8b14b6de19cd4024f06e3e4a06efcbe424ca8e833429c391f6d2e483a6d675ce652e4f2d13b4ea2af8164eb94d71c90c3a766d7e9763667f1d7b4e3b5005b40ae85c7ccd08b03893609494c5e492049ba69c0201a51eb5cb2d91b2d1e05683474739409353880eb0a6cb74361512807d0147c87246d383bd8682067cf54c623⟩
def b663:Cert (0x4000000100240100000000000000000000000000,0x40404044424040400000000000000000000000):=⟨k 7 12 0x17b7070e2359084c4164382245978d10e90f1f828b2add3809284f6b150dbe527705484d9224b155ba950734ea56519467c5e17ab646557d738167070b74e65d960a3352ac2d09c96499a01c29aac586447578b3⟩
def b664:Cert (0x4000001000240100000000000000000000000000,0x40404144424040400000000000000000000000):=⟨k 8 18 0x3d4006584920c2fd334d1fa8adfa62c299477187b4299ed0af4b9480ac974be580483c4a451238d9835c3830be50a133eac722baaf5a57aba4c5f65c08f69d56ebb35c92b621489c33e5a5729336dae71aeb99edb2df2e044a985080670be5267d5f161b52b57cfe53e1564334a152b8e95998d609533068952b25f2d54cbab92ed20032579a4c614f97aff2918cde20af0bf49e479b8deae261b647b5a130689b408223052b218aa04a25c0e3da71a4494ccc6b55a27522e8a275316350a60b98b0c1c2a0d2b92e069358ad442560a562e8b1cb159064a83365853c5fa4019b2e06431cda5998d7cb0744e0d885429c9619bac094320a211b698b09481ed7c3⟩
def b665:Cert (0x4000040000240100000000000000000000000000,0x40405144424040400000000000000000000000):=⟨k 7 16 0x5cdb2057648614968110ce413276c8d1244ceae96d974e59191b3d2646c466bc455e0570c864639900346ecde6d72cbca9d3d164bc2671629a3a5365e90387676343cd922aa5614314af18bd2d56f26796d8d8bcd0ecd93b5896220739f2a23276b763abb0f8231292064a4f95a13⟩
def b666:Cert (0x4000000000240100000000000000000000000000,0x40445144424040400000000000000000000000):=⟨k 8 16 0x336f1287086393b7ea1cb720608d41eea96076686c57455bcd4cc0d29c47c72de6b9f402aea06d224c64a0bc401d9ed1541cf988c66bb096c0c29c806f063c2a05d08dc7094bcaa0e9b58b0da57e109684d2c398678e6a84e96c59491540c521ce2181becaafadac5c315f2152165ed130a8c224dca8f9c0c12167ed61764c15684c54c6ad3244d960a2483d167cdd988eb38216488e0f58054f032c1f5619148f2a757eb22ae0da74b2462d6c7c31aeab3e06d1bf8133c92a0f107c81c3090a02d36e0cf8ecdcb9c8a44939122570314ed3d294eae07062fd257d92136cb918914c68a02499120767a58ac3056e1d8b868a8a23301922c12cc96e307caea63068b0d06ecc96c1ad973c1ab592d09e5723⟩
def b667:Cert (0x400000000100240100000000000000000000000000,0x4040404044424040400000000000000000000000):=⟨k 8 17 0x146f9fd5c369330942e1224e86c9b3e93d5b0d3a5945fd798e73434db17d5fc5496ac398cd926ac22e719a0d7ed6692ef4186a136b8678d264bc58bc59ed70d8b51a2370b11ad7ed74b74676652ed633439ad76919a8595633508a859896c3549f3245cc39b4235c70c49c6ed494f28e3c2ac53178051bb4c5e16034af8bf0a19e0d16da891c8b50c01b26c8581de922df87035f21cf6b62e728b15f08e1502e109bd715d623ada67da6cb335532e2e18cd4456b16f5c5158cd51a172a24006348311eb4231bc38bbad36a042e2aaa5e24115807250edbb4b558ad6e70cceb⟩
def b668:Cert (0x410000010000240100000000000000000000000000,0x4040404144424040400000000000000000000000):=⟨k 6 11 0x2b524666d0ad8ac46a140d266232a970848016becad41755f6792b5c0d667b56dbec99f69b9cae0adc60aa94ca0592bfb6d899c93c50a76606c505af3⟩
def b669:Cert (0x400002010000240100000000000000000000000000,0x14040404144424040400000000000000000000000):=⟨k 6 11 0xcc888ca53904416d68b60f5e7a34160ef505ce4467ccf6b938e7c254260e4122120bada2371b6d4236dafde97bd09c163420c619cbea7333⟩
def b670:Cert (0x400000010000240110000000000000000000000000,0x14042404144424040400000000000000000000000):=⟨k 7 15 0x393c94a2a3e6c3649c4afc9544b4bd5812e5540d75b6ca892452cc6e34cf6dd9272a0248acd6b6cab76cc936db744cb1c36cdd582ac5406e36ce05aca1295b6db3307009413a99f0492944b8709610b6382ebf7c9129592781b2c2c1504a0b01a63e1c4d3260ab56ab3878cd79838381736b⟩
def b671:Cert (0x400000010000240100000000000000000000000000,0x14042404144424050400000000000000000000000):=⟨k 8 16 0xaf199b408970d0bd52ad0198d30bc04478355bc5faa64b884c07118dda318331bb461eb39b55c5c9e39d38a2b15046fe2cf6d56a3c66859cdc242f39aadb93b6cb80d703679677a12c456d9e4914bc5c582f2acb94c756ac01b442c326a45b3c8af86e306d32b3699b55964d4ed45ccda23a909c34da84143a7b5c0deaa59231ed2d7393292e60e9c196f1f2b5aa531c0e825b332c9d22f6cc5fc58ad8be29c414f93c7e4f178cc2979b16d9e23392402d6842c95253d60942a5318d62b4c3d08ce6d84212eeb⟩
def b672:Cert (0x400000040000240100000000000000000000000000,0x4040414144424040400000000000000000000000):=⟨k 8 17 0x46d9a01999e04cc6e8a16886755a51f2ec46291338b64d97052426f92671e0354f42615f26092fa1e5c108cb72b14bb04bd9aa5c0d121cfc806be39a9010336659dcf3068e207558cd6a13c468d1289d06219a2439f0427d34188994a12d67cd20ab6dd86b263113b5a9603785540266a365acb4873b60e2361884d6b65bb5a2782124b44d5224cbd014eccb3072664db1501c40c328e4001a2b606a5a3a4d7c711401940cd9cadde010b1b936a59226d0ce12b409b264c81d5609f03964a5c236f0054bb0da278296d684fe9cac6568480799120ac6689f75bcd12d2e36d93b38a76d560354b62f0b⟩
def b673:Cert (0x400000001000240100000000000000000000000000,0x4040454144424040400000000000000000000000):=⟨k 8 14 0xcb504a707e7ca70ebdc6bfc9a58b0ca00212f0073848f71581c0d5a1e2f18b4489495d695fa8925791a7183cd2de780ab6ca130e51241ca649a2d42921e1edb24a64bb2ce3c1d0e546838ab52ba074fd2f54932b2c262f01af17ca2542062344fa1e47368613359e6ece9789c50f20e21331da588ced9d067a19a432e4a1b8dd7ab0e08e139a658341098e62a3df1801135a14d8610334316db5c4918d1437666a2462406a63c50a006183819e70e04830ba133a6d68b612ec31e91f314a8564b1a76586d16e918beeff33e5e6db6e91f0c3cd06586e2b0cd02bc6836bb3925e6095eec1a92c66fb436dd1f0c5881a11d88a1463c54f8e4a195988ad1429a3f9ed7c3⟩
def b674:Cert (0x400000000000240100000000000000000000000000,0x4040455144424040400000000000000000000000):=⟨k 8 16 0x112ec45a95e5f19719e417c053a1c986774230cd0ba44a530cf0ce96933a56d9fa01a8382520093163066c2606c5c4635e257a5c2466d250e94818968b7524020e35a3c4944268bb399bd514c94231c2742f38bc93b23a22b00094d8b5ad151582518b4205a1da5896b4da9463d09a5b8c66d3f558e49cf01bece40c73971be6c874b205b2d182a535ad8b49ba187a74101a3193369c5d6eb4311873⟩
def b675:Cert (0x40000240100004000000000000000000000,0x404040404044424040400000000000000000000000):=⟨k 7 12 0x4e44f6235b2f2a8df135c6b2c38bc8556d97974246ecdf6a3759962ed374b5936ce2e382a21ab4663976f0c13960cd304c5c8fabc6af0e0cdd0bce2c46aadaedbb386619721cd93a01cb2dab4af30cd96aac678a1cda5e433a5b1ce26a52aa0aceb⟩
def b676:Cert (0x4000000240100004000000000000000000000,0x404040444044424040400000000000000000000000):=⟨k 7 14 0xcce1096c9e39b52a98c207276d909f0923766c34f2614b0e25734d04a7507309a13844b2a19eaa3038fb7e859a41cd0a52cc9a94675a381a8d2c7b5e03045433959480a1f5433ca892499b19ac33abc8c684e9690da200467aad5991d604d56c01d73d4d59d3⟩
def b677:Cert (0x100240100004000000000000000000000,0x404044444044424040400000000000000000000000):=⟨k 7 13 0x109a4c70e071b6d9252d69d681852426ea219698fafb2c1aed0ce9367b1f39c1a288f3cbb2426fb70ed539427d78ac33aedc8c66a138ae8172d4a93c555d7b8d121a4109d1219236e6c34ab39a01b202cb86714cd7286710a6cba2265c71493c49082e270636c980a431cbcb6e7aaf7aac718bc024ba706920e007c5d59d70931876e073⟩
def b678:Cert (0x1000000240100004000000000000000000000,0x404044444144424040400000000000000000000000):=⟨k 7 11 0x1927be1263062b0cc72e06f1024d58a8812158675582549c690805c085aeaf8b9cb1cc490cd6e70b244bb2dce58f252a63ead09824449e1e272c04215bb31cdd1316998cb6ef3180d73dd68774dcdd6ef72eaceb⟩
def b679:Cert (0x1000240100004000000000000000000000,0x404045444144424040400000000000000000000000):=⟨k 7 12 0x2b579a98e276629a06931a1335e3cf35db65bb4c66cb529d979b508335086128746e6cb6bb7235e10d53a3054f945d8894e9c564bd47592e81d446a3c247349b558acaa0eb20129a13868f3a113ab17c5f5679b25e5a628cfc7a819a74db998d06cbb4af3c670ddeab58b72eaceb⟩
def b680:Cert (0x240100004000000000000000000000,0x404045445144424040400000000000000000000000):=⟨k 8 16 0x8c8dec580443159a6c9458c138ac33aac53e06f9cb16f9d15400aac98847cac5079d0c2255e5a0467c72e1405512d62d6b25b4430c7e97d5a2e90d010a478f7d882c15299a4c68306536d1e18a1e4544b6cb11a132522fced37143c81d272eaf36c97a1e5655b4a9cacbab11bb33da644a222ffa2333db1cd172b1750c118bd5db3b49e518eccd693239da89325018e6fd6a12db00aab2f3b6bbf8d979baf96ad920b46c1336e69993d92d24cfab65b2b830165f539db650c35ad44ceac36af3bcde20c627d3c6966f13f432c1710423681b639aadfa68ccb3a8cfa47099c6d05c37347ab6ad468ac7cab960ea9d6c00ce9826bb18e9bd5e9969adb55232c9bac91d686934986b6c998db9ba98aefda5b9d559679461ad8aee979da589cbabe2ceb⟩
def b681:Cert (0x40000000000100240100000000400000000000000000,0x404040404044424040404000000000000000000000):=⟨k 6 15 0x15b8a0059a2a583ac88c1225d66c210941420059d9382a15b824be18ada26a9242609928669b49241458d091508068a67a86a426f9163d675865d255e2d2f733af8b⟩
def b682:Cert (0x40000000100000240100000000400000000000000000,0x404040404144424040404000000000000000000000):=⟨k 8 16 0x19955bc78da09a64b3a75754e5ca61995a90d60f5f54b582743495092c724db6dc338ced345a75cc6570c46794592f01f34948d70656d95ac5448238192d1251f65b42cfca5711b4c96ed0881b522b908cad2e1b166a69b3f68462b78684d5594298a7ca49c0c58ce6d802dc8aad5c0c010936c88da6b50b365bc93035a0f15044040b967c119481eb45a2413a0019d0eb⟩
def b683:Cert (0x40000000000000240100000000400000000000000000,0x404040504144424040404000000000000000000000):=⟨k 8 17 0xe44b293274e2f3c987b649955049a4c86564ebb5406e764631cc0db6c7486765b442333f57a56567cb62a099723150926e356849124c1acc60340283a6bced299ca72a07cdc8394cf13c9b9b8da16912c697998c72c54a0589e34ccf86595e1657835ad1672b105931c4ee9b23788a1b8ce6a8daf0a13872aec00f559760051996cb6ce0101935759266591103453b993570167b59d6592bc68b3618a9c629b25e6699e22f938e3af0ab31baa298dd9b64082ae9c941c8e8cddb2c4e4a0745e6d97192d87a319d60ad68924b90090b418b8b03c185185a8ca03e081a5a7211ec01210280253dae1da30744cd4b⟩
def b684:Cert (0x40000000000100240100000000004000000000000000,0x404040404044424040404000400000000000000000):=⟨k 5 9 0x21e08425b02a0315098533adb285c496b150a496997055ea800a690b3⟩
def b685:Cert (0x40000000001000240100000000004000000000000000,0x404040404144424040404000400000000000000000):=⟨k 6 12 0xcd06684a0cdd00c1eda2a00077a1319fb0950bc8c669de15ae5726314f970c440c9833419a203b3⟩
def b686:Cert (0x40000000100000240100000000004000000000000000,0x404040405144424040404000400000000000000000):=⟨k 7 14 0x6de0276219a8a0189cb1039eae18359a4987c4583d8814693c1e182662381965c1332bd265ca304a00182383a6d4a75ed5018b5acd3eb24d285c4180e6bd1a6c68047ebc3ca42673509040d1074f57220deaa764b7484c5c99fc61c8f995838cd8818e728f8f5b73a5163d42e4b19564a2c0a33376e50d21761c391158be1865c8274183800ceb⟩
def b687:Cert (0x40000000000000240100000000004000000000000000,0x404040505144424040404000400000000000000000):=⟨k 8 18 0x26ddda414216c1ea0f1081158f7aa5060962096e912148590503598d336911ab2958f80ec31ad64ac1ea0f5aacdd2246b31c9179facae0d550f725d4933ca0d998254ac927ad866ccc5eace6af326609f284a9f2c999af0e9d64684bc84390d512e580423e74a24c4e41a6664ce1a38068b69d0c9116724aad485c68656362fd50b79a84100111ae8774e32caf1f220ab925a7ca13c5e1645e2ad86675be743b326629d09815973⟩
def b688:Cert (0x40000000000100240100000000000000000000000000,0x404040404044424040404000404000000000000000):=⟨k 5 7 0x52b4fb628758640357ab25092acb6991d6435ab426cb4eb8b⟩
def b689:Cert (0x40000004000000240100000000000000000000000000,0x404040404144424040404000404000000000000000):=⟨k 7 11 0x39ad50892f14a2986433958d7ab5096b40ad11c47093381a2754c912c4a5fd34485179be4ca02f112a5c533ac13c24e75a1a896a9e2207d5aa403122806228de24c81c8d26e14f149815bb3⟩
def b690:Cert (0x40000000000000240100000000000000000000000000,0x404044404144424040404000404000000000000000):=⟨k 8 15 0x1e6062a14031a5a219bcde1bcde164c1224ec5e6595e13349bd559121a33b4d3e6e169b9a26c867f5666b5236384cd26adf0359998866e2ab8dbb4c36adecc45e1b84267378f760576559d4099232c69033cc2449031acd60f839f78e3d609bad1284d799d6035d979bafbced867670cd599c3a8eb01aec4a2f365a0dc00a468eb8bf5e3d0bc66ab628193bc6b8bf67d95e185af55e372c360831d9aad30b475c0d56857d342899a978c932dd2dc29653a8ae57f5c6b34d87060a8808d13e3442135ad92a4378883c20e306baae32606fabf8709aa020a40d374684e8bf5f54270a175ae99865080b81ac522365a21896bca6af368ab5407a6e6735000b01484d96eedf2f1037a5e73b6b264009b68b6db91bd4c67559d63b44f073a6a52451beab26723⟩
def b691:Cert (0x4000000000040000240100000000000000000000000000,0x40404040404044424040404000000000000000000000):=⟨k 7 13 0x1ad7d309985f6b55d9d8614c842faaecd799ed839ac876764c169f198a565f5285597639774bcceb55aa56492ccaf0eb5cb56ec34bcd5e764526ca04292661d70304c8dc125953510d208c76723eaf54f6c73956ac328567ce439e33081b5798656f2ab2c62f32a46f90ad09be6cac939a21533319930297875b27d93b6a9ab448e76b51b34233450add9cd3⟩
def b692:Cert (0x4000000004000000240100000000000000000000000000,0x40404040444044424040404000000000000000000000):=⟨k 7 12 0x9b9ac42371b579884b15a225b1002b15c68846c5a962aede1867959ac974da9dc46f34ca0b3ad112863e4ca4909e29d604e1020902dca8acb68124192a58f52d16a9ebc8e72ad5f568a2c2c3165b642919471eb69b83250161ab3ae572929bcb8ec3309825c2ad3afaa49b273283262b328470395de610d448d4eb9268a8be4d172b40ac11ae60b766a3⟩
def b693:Cert (0x4000000000000100240100000000000000000000000000,0x40404044444044424040404000000000000000000000):=⟨k 7 13 0x9ca94e509f10cd4245710a45315d9675eab6618eaa10b722a0cc13842c1c4acc32857524d96e0a248ceb6e7ab81e846ae88e6d425aa84f54eb71ac4242158b79aa176a7a92e06b31c2b388eb519a881216ed49b64ec7ad66b25a6d1240f5880d16af88eb8afaba4bd49354ae0faff5bc5873⟩
def b694:Cert (0x4000000000010000240100000000000000000000000000,0x40404044444144424040404000000000000000000000):=⟨k 8 12 0xd299a1c93b364c73079d098e45e6893e5d50448aa17420b15421adc74b74c4e4b582529c8ab5c83583456154f55956f2451c17493a7233da89722f35ae4f91548e0f31b215579e0fb2b5399188d16a31b559d3ecad33012a4bcf46d117bb322be2f19be654cb83ce88911a004b8628104238b0c95e24ec7cc88183d541ea8b711cd344a1497a582c45a5c8f982579c0d66669b3b04cc90440d0ae9c6eb0795528d4149345402391a8fab⟩
def b695:Cert (0x4000000000000000240100000000000000000000000000,0x40404044454144424040404000000000000000000000):=⟨k 8 19 0x3284b78d0250883022a79b83723db43cac8a846ab07424167484a1382639692d411d1b9b2d62d21ae54231416cb589cb14a872c18cd16356836230841391551312247b1457ea54a311c2a0e9f572aa74a24d8ad2688c155aad5fb4e5432b5824f82381824471609f29e3092b242619c0244c5a1ae2f51281826c909b730c893016065c690949304894520e558929e0f5a22ab0f5744062c46335a8e98278beac39b0d61b3926596f8b84b7781baaf116b0a3892520cd24cc60960c08d602f38b10ecc96c7096e01103a52bd6b8ba668dfcc00124c4713b344e1d128364bb780234a4d325bc4891ac0ec22e7387e210c59d22bead4b⟩
def b696:Cert (0x4000000240100000000400000000000000000,0x4040404040404044424040404000000000000000000000):=⟨k 8 15 0x1aa047582e1a678405c9330e2f305b946cd7287ae5c6b90e64c52f55121cce908dc52b2da2e6e3225b9d96d2c3753d56a32804c6e1b354ca01d3adc7ed3756a5a8d86ae769d91305499d7a9799c54f32ec32134e6cb4f240f30344f56a5a538586ed1c6569b4c915c9b4ec3a84ceb8cc3233b4ec8999cd6c81253015900c4c42ae1921d8dc80d872196a5f0e326332c58812ccdc6b0dd5cac334da64c48a033ac9481d3519492130277db⟩
def b697:Cert (0x400000000000000000240100000000400000000000000000,0x4040404044404044424040404000000000000000000000):=⟨k 8 16 0x23a7a5e1930e580d40745ac94e8b79304669721105d5d1c2719dae6c4ca1351a25299d0727b72be1c8de699cf6c8c52ec26073ecce688558d70d4b14c93571e7323164278fc41cc0988d49bc565ed27284e73c39ca96cb6cf860133ad36e9ee03284762d71b46a09d60a87ead42ce1c8fd78ee2459e23668ecd4b954235eea24c5c716604c06a08db631bed44bac9f371b414b33b8d33c916b35ba71c0d75e1982582e475933b8f22cf1604ceb6e639d210197658611a44ce271b0d5acb27c73f496b145880467445001253919edd25a90e91e6e366b17b34e9a978b819b9b354b3ae73aae059a6d1024b5b54e704967404fab⟩
def b698:Cert (0x240100000000400000000000000000,0x404040404044404044424040404000000000000000000000):=⟨k 7 13 0x3369e4d9a2509af1f2ec6e659367aaf3358014420b821304bcd862d5336a6e723057815ec9383201e1b33b2f7e2c0d3284c0712f3c6675aadc6e7788de1424631d99314b5c8324e077b73026f3718bc74d31a9d92352d5478979a4d325e296333ad7204fab⟩
def b699:Cert (0x40000240100000000000000000000000000,0x4040404040404044424040404000400000000000000000):=⟨k 6 15 0x2274437c646dc66124619c1024b8db8c91aae207e5d2f9714370200dc6655c6db0da96afe54a4b8db442af87599af8493eac3376689e04cd12a5d7c30eb79aa5a36b⟩
def b700:Cert (0x4000000240100000000000000000000000000,0x4040404040444044424040404000400000000000000000):=⟨k 7 14 0x5640132b2c4a79ae53df80290c5e68e0da0654b5e4533ad86c9c29c78630dda43241d6bc0a2c9338e7d9324a5a558652128dcd156651b3844bab46d58e5c652d61039196e66cd0a599eae10ee6c95cad1c6449b9c3212971db4dd5a977db81d876181cc248e1abb4e06ca8f1cbc8478b0379e10c7052eb3d4ca561b35e3b3⟩
def b701:Cert (0x100240100000000000000000000000000,0x4040404044444044424040404000400000000000000000):=⟨k 6 9 0x34385965b7db3ae5446b16216f923aead96f96aab3c90bad65424fb5170d5b2d8a755c475b73⟩
def b702:Cert (0x400000000240100000000000000000000000000,0x4040404044444144424040404000400000000000000000):=⟨k 7 12 0x9575aa1add9f944ad78cc1221d882c36bcfc95fe42a74a531a51c0d6fb6a914270096b16b5fe5d9a2415a2a6ae16bb311c8c46b82bd128128b5f17908de270ece4688d9dae37678db52c12e0c33218035cf04f13862f304b314913c4bcdf27dc078cdd56915e90194162247d97120cb54871038e109ba929948db998d70a5df6ceb⟩
def b703:Cert (0x240100000000000000000000000000,0x4040404444444144424040404000400000000000000000):=⟨k 8 16 0x3da347b44b3da2344a26ab79b55b4cd89444a135ac1284d2fb24c13f49c067b2ecd28845adb98246898096ac138930467b72b8188d920e769bb304877427ebc93a2d6544c8dbc10bc3c369bb3c6dbcd9e4938422665e7c149334b3db05b2d5adb9c8d969f12822784c6dab4544c91f2c8a00cf039b8f2d542533b0cf378899b7384953b1e6b73e1a97c94a2aa06126e5333a218d310cc166133870b53284e46234b21cda6235099654bbedbcd56fe524357a8db8c1ac48f6a97a932425d5f6cc7c9a1e561ad341cb8f0564eb340c67ce06a274566b5a258aea85a6fb6e30ca10d39183e529d0c2d60a81eafb417236e6759ed93a91abd566470ce2d57bc1e04c81a2c1e84cf27dd6b8bc6675af3⟩
def b704:Cert (0x40010000200501000000000000000000000000,0x4044464040400000000000000000000000):=⟨k 6 10 0x1f97119b2d2347788304cf7eab543b916923926abaa83028268b76f9c82b933e6e0956b11dae379e5b65bf4a7281c704b573dc88247c3⟩
def b705:Cert (0x40010000200500010000000000000000000000,0x4044464041400000000000000000000000):=⟨k 7 15 0x4825c9e7b131304992898674f70b45424dd30201a2dcbe7f70c46aaa2d71e57838ca2d4ad2dd60b1a6e3529cac316746335a130f6e2606145a58672d1ae5c34cf0c66b5f2ef288e581998ac17071f568b5ce595af2959b658ab6b8c1f09cc17e095b2418a30fc32bcdbc16b91ead6df271a225c098200a2d623⟩
def b706:Cert (0x50010000200500000000000000000000000000,0x4044464041410000000000000000000000):=⟨k 6 12 0xccc1f5498b47b40b7af5608e1b6a9433c5adc28c1814c3fcb853d8c12e34a2bf2a783341825c412468e15be72e3550a91fe609853⟩
def b707:Cert (0x40050000200500000000000000000000000000,0x10004044464041410000000000000000000000):=⟨k 7 13 0x35b634989d6a900f5202070a9f64b4422f196ed7040a74b508bc5a14db2e00502beda7b4c6c0fb9db112b4ec979f9ea45a02798852f0bfcb321307525ad13b5ce609d57f94c9916b09accd79b5e9827a3⟩
def b708:Cert (0x4040010000200500000000000000000000000000,0x10044044464041410000000000000000000000):=⟨k 7 14 0xc69f14b929331c9ed41c8e03ad823e08424053a2c0198a98d71a4839ca082c4616aa84821015a3385ef8163560456920e8bb5c10c1233d1a2d438ae975fd70958100d10905fa60591f745ae311853⟩
def b709:Cert (0x40010000200500000000000000000000000000,0x4010044044464041410000000000000000000000):=⟨k 8 16 0xc6e523e1a8e7e96db56b2575b85d50cd52cc6a1196e96a4bcda7014dd439a3f5bf9ca51d56adf271d469b2d853d123c192b9179b40a81c9827f3339e1258f456a694835706e4caf57aa78a4e1360e6e1c49b9116a0f4b3dbca870291cf16b92609da9c816a944a8e72a049e160970e404b85e40ec9862b5b6ab16b706a940cc2d2e020f336c4653068e28958ab74969c20dc80970342243b9139b2adebc71030a6ab5c2d6d1cd809cf47059cdd16b3cb0e4412345a7c5e6db68980f9b5a2c0d081c60a048341e6ab40535add513b5ad27305da839f75e5aa09e48c9602d68940e304d8d4623⟩
def b710:Cert (0x410000200500000000000000000000000000,0x40004044464040400000000000000000000000):=⟨k 8 15 0xe6c033c9032e482fbcd592795b65b2f5d80da67920530db3cf2727220f4bac993c988281b429bcd6b44c365f69034440c29caaa98ce6a0e0712aa27684b92689119975db89abc1cad69f4099c4d26232f36634c2f25609b720713626c0ef343371aac86fc46206b2ccf8944d2fb2215943b265cc94f38771af246aaf04a4998106b4189c0aaa8104f1518ab669f1eab539eaa104091f00a098531c9f735a2395d6e26960b758c65cecb1cc4d819f766384497740216b0e76a076209b45ec9cb33a2d84b96c5b582c4b5b3094d2ccc198d2e7a94218e49a5e2a134acbeadb2e84666b42a84c67d4231649810823ab6b0a60961b61b18636643b5c0d4b75121c99c28216b52752a030cf41899e493308b9069e970c1206ab1b8a3918b3⟩
def b711:Cert (0x4001010000200500000000000000000000000000,0x40404044464040400000000000000000000000):=⟨k 6 11 0xc516684dbc40c508cc940a2b0a6c89d045e15490a7105d0cc6b178b2b05a3866c905c232708344162503⟩
def b712:Cert (0x4000010000200501000000000000000000000000,0x41404044464040400000000000000000000000):=⟨k 6 14 0x46801e888858155262b95fcd061092330c6e56e4a451a395cba5a0c0833a4aac432dc901ab1391f0098965c16734fb8102e7dd6c96bb623⟩
def b713:Cert (0x5000010000200500000000000000000000000000,0x41404044464041400000000000000000000000):=⟨k 7 12 0x1e593f5d199e7189cc1879062330b860a2b8154c91ae048b00cb107c878900148d150688ae8b6499615542840af16ab440cb9827c01a8302548c4fd53e6562b27759e67c25427a5853⟩
def b714:Cert (0x4000010000200500000000000000000000000000,0x1041404044464041400000000000000000000000):=⟨k 8 16 0x2468d22984149940200b6829084cfb6946ee45156a8e689ce1c24e59365a232b87036841e2386d2f207d91a2120fcad1c26845e14cb70086253029b152daa81c1f59b057b912f13f34495f64d1281c924f4bd5ae415c1da81896659e78e4cb27a503948c724ae5235260b840388fb827c712523251a715034c89231d46869721a69625953cdd60f02ca128ad324595c4258008f99ad4268b70e4ae5958948c298af2b91c9064ae49264ba7c06290e425fa41506e4caccb6e639d2554e615d86a102bf12330aa5b759088dd86fa579a12a829d2d422f2eb05665f6466997d4202bc215d93ecd90669970cfd35414a4cd6804c880a7a3fcd3068aabcd1d582e42504658881973⟩
def b715:Cert (0x50000200500000000000000000000000000,0x4040404044464040400000000000000000000000):=⟨k 8 15 0xbeeb25788455a546585355a67c0e191b509a72ca7149a10814d1428840acd6f1f546357815db6e698ad30a415a62860094010d2d8833b4eb7698afb63dbfcf5e1cb20e76b4673b76978cc15b256389cb0ac36f02ca927179d936829aadea1a69f095af92ccc6b22bdcf68559326df267861b9645e6d70355bb50cd4663768133b4c6ccda81a64f895b7986650c13b4cc62c46ade6198c9dadcb31a620e634c316634c397d58365aac1f1429852f307af64b33b2c51a49685e7a58274b69790cf0b⟩
def b716:Cert (0x4010000200500000000000000000000000000,0x4040444044464040400000000000000000000000):=⟨k 8 14 0x2d3a15dc689faa0226db6a5c26380b355b541404c971c9f16b8660955905b7387aa78e7e8d62e0688310352d478a809533a38ae9267d0d882b17174290990e513387158e60f8bd398534cb1f0a0a1c5e2ccf6b321214ca40cca1c25058008b25158516429b968aa7b16a3553209a4000314ea5c0ebb6ab5d6c0d039a10141975db0702ac16dcc72002901113c1d46a5e16190a815dfcc9905233440866170d5004ac1d50c6286490351873⟩
def b717:Cert (0x400010000200500000000000000000000000000,0x4044444044464040400000000000000000000000):=⟨k 8 14 0xd25c4d540d4b01a8cc0687315b2d04a030273e059b2e2c2996d1676a22d3a8c82c2bc36ddb282ccbe571078852c9640b3448737499480e1305814e1c56ab6d3fc149641cc8d326206ab5c030cf5240aedeaa2599c17922d36eb6bb7db62a0e9c466330a6190a48c4b962ce068af9fa5c0dd3dca0333e52a5e3320ee352c13e38801cd462a8de728cea64a058208419689eaea587386ba87119f17db60ea4d56ee8cd128c32cd69ad0a70c0d4b0e28f0b⟩
def b718:Cert (0x10000200500004000000000000000000000,0x4444444044464040400000000000000000000000):=⟨k 6 12 0x3a900af8704fe7e84b726083027da4dcf34c32cb302748ce0912d29268ce06c0d4673414676b15c052c39c9ea0572cef2519dad5640d47059ad8120121cd4b8b⟩
def b719:Cert (0x10000200500000000000000000000000000,0x4444444044464040404000000000000000000000):=⟨k 8 18 0x334c8998dd39c50c2db145e63099c38829e64ca0659c0cb818601eac2074e8c18eabcb2e145c580d401cd48b6a01664bc4a46b459db6e44d30ca30290c0cd03e05206e96b460f2bcf79824d579a293029c7d2c32141431e3305c2d40de06b4cb35a84c133cf4b41fe5788b6db4917897985387c99e5831b966ac77a83cfbe9265c6eb24db69f158646381fe569c9d4998dbe392b94031bad43c09272351e65684912a304af1c20c12a402ce699f4969c16d0af0179824f804bc51c16094cc05e761956c051c930cf9696174c74fab74f1c3aaf3e18249459a20bfcad49304a6d82d1281c7c3b6daa99f848e2b⟩
def b720:Cert (0x40000018200500000000000000000000000000,0x14044464040400000000000000000000000):=⟨k 7 13 0xa364f04f205fd3d63931f525d9110361f2a24b9a90930602252bf4c02e70b827bc933765a635e396210759f045f7f24f822063b68a2bd192ab376d10c94278cde76cf286d66a632e7099efb7af0c29609f1cb15da562011853⟩
def b721:Cert (0x40002010200500000000000000000000000000,0x1404c464040400000000000000000000000):=⟨k 7 13 0x4536e832017d999a400b0088b3d183649000c4470679239900b7aeb6ef129cb0792a9101605e0f321a478118d8673587cda185800212639a9ac4c389180d31a045c28000b31a0c1459a10007262b7cf30e439a00ce05da99d86e563⟩
def b722:Cert (0x40040010200500000000000000000000000000,0x1604c464040400000000000000000000000):=⟨k 7 15 0xecab289e2822d3e1174b42be0fb380c00ff320c5d6f94c36d12ee4c0ace81cd01a0f9f133cc044d8519aa5780014e96f70d40111b3c2c998a9f19700f38da736c00c1a309a12e35918c5742080e472919ada7d96c33dafcbe49a5c9b6d0afa0f9b27326c0a66372327e9b62a8501006501859b3ac80aacf35484f4413⟩
def b723:Cert (0x40000010200500000000000000000000000000,0x5604c464040400000000000000000000000):=⟨k 8 16 0x65f3e835196b0cd5c9b2d5660d14289b448f562b284d15eb86ab5087c926a355602cd0091fc82980c19a681ac139dba2088431af3528456333e4ed68346281e140868c1339a4cc0b4acf6a5fe5a57b769d5e55463e0a7550a1be80d43489360e441e254e8700aac3c2e4a570f20a7a307136a80b91951cd4505162a5ebb06351d67c69ec9b1aa599e8da1f463a1be24b31a6186e34025794f28753934198d46818f810dc2fa0a8a0104c0ba4dab0627091e390c10f86e6490e4cd16f968810b7d104f06e5c0dc1b54932791a6799a50998c26f0d4b⟩
def b724:Cert (0x4000000010200500000000000000000000000000,0x40014044464040400000000000000000000000):=⟨k 8 15 0x3b2249239c4033f959f25ce2026d072f868b2404088fabb506328161682b6c9158bdd1669a8e47c973c8dacd221780b61290246c73b9cd17955238488ca45ee4d178a791913c27f965d3eeb644b5b4fdb6d134ecb900600555c8c14c39f6ae7c8dc756ab540b0f273fabc266b2089b5c6506ed7a55db166ab76b94490e2a94e06bcdae5c091ca6849f6859daa093828120719136e60a0ae311c36a13148201b34540046c458aeaa8bb6eb700aa8d9cb47226d62cecb4506c2bd3901e69cedbec8c90dcd08a380ea274232d2251630200159a8046e4441a41b220a8e32917920a464d3b6616890ab593d168af52701014755aa74807a40233225a80c20af5214795180819b3d5811444d166cd1973⟩
def b725:Cert (0x40010200500004000000000000000000000,0x4040014044464040400000000000000000000000):=⟨k 8 17 0x69265c6b8ec0b61b3433331b79b30c922586d4b94cfbb47bab341bc433d1341bc49267b5c50f56917814199d93ec9a6b863d241a6b44f2cab6da0d815cd99e1344a3284519c3e5800390535581f56637aa4aa8d861cfd225a6c0ada6c70882aaa064a04a56a6cc29d97236480b404df23e6691e78e97c374551b1c70cfb26b4abcf0c580ae3b6a82b1e7398184d0024628895e444db6a53ca870cdaf1bb6daeb367ca13e7db6f09c3026a30d6db3d15ccd6f5723⟩
def b726:Cert (0x40010200500000000000000000000000000,0x4040014044464040404000000000000000000000):=⟨k 8 14 0x2db55db518159b2733c9cd933ee9972c0e315667a52029e88da441ca00a701136680a157273980a68a47d2ce69339a75db45af44e8c946ba378e05375853e7244043ae0c26b37f105857474734c16c3d000aeb9a28e9146d1fad28661348236740e3f22263900f4ea63490639b1a331cd9c01a6dbe8302aa918e5ce7cd265a7c1a0a91794ccf9234b2432b9d484319677e91caa918534530e472456675936615fe6402a571a0533330d9f0e381f64e68f309ae3c8899e6877b5b96481c3246d6a3⟩
def b727:Cert (0x4000010200500000000000000000000000000,0x4040054044464040400000000000000000000000):=⟨k 7 14 0x1d728c26d11b240582ce0cae88614b44851e2f16e2925b2561838c89854299c0c1c79414f3303aed9e618448083529d738c953ed46597698d894057395257226894aea5e17ca2c8cc6479c668702bb64b6c2060e7ca2268c662b1e465a82580c113153014e54c40d4be570a594dcd46abc05903489aaa5792706e723⟩
def b728:Cert (0x10200500000000000000000000000000,0x4044054044464040400000000000000000000000):=⟨k 8 16 0x9c82b9d28a889c244c26736c888e755b0483779a5654223264f86736019c53a59cd226919386a5fe681cd16594a6870226836818c46836bbf6da12c00829da8574a6162c05c4e17aec6351b97e99266ea5ead53ecacba666ba8c2165edb2cc663709cac82b8080c3348578125b8fab2c91058c90a2967357ba94278795159642bba91375167eb78414052ebb67360b8fd47360b8e95952957325b0c1ce947972cc6b1dcf0544d9371f567973a559387953b728e6c0666bcabeb9f4b52d46dcdf6a326919daebc51e1764cd05992d41e4e0459632702260ae7c90c4053d730bab45a82e6a53e15dcb282db60a240526e4019894a784f5241c391280958ea3cd79d5837519a4cc19c30506e4c926a36e723⟩
def b729:Cert (0x401020200500000000000000000000000000,0x14054464040400000000000000000000000):=⟨k 7 14 0x15941e11405ce0d4cd203c393acf81266b242a4da147adef65dc6d6efcbaccde036898f3c180d0a79f4078ccc047c904b2cd11cb19be0a8f7d87281af5604b45a99cd1625001278b1a60f5528342cd1000331278bd58120f33180d1eee40896595ae5449c968a40cfc0b8691660d8b⟩
def b730:Cert (0x20401000200500000000000000000000000000,0x14074464040400000000000000000000000):=⟨k 7 13 0x197286a89242b4431ea4c604a4d64bf494b57220b5c1c9613e5324936dbe54431c8dc6a56f2485ce09b5b6d12c6638499f545b459e0c89c244b018e00ed3351a31c556a4bca3045c592c25c98331e599346b9128c10c29f2a1e48c34b9f2d10c7ca62883ce18294e44a703⟩
def b731:Cert (0x401800200500000000000000000000000000,0x20014074464040400000000000000000000000):=⟨k 7 12 0x166b287e0c73124e5c2458c592f0e22e28d9e6db479ead6391581e25301a5c6292eae0609738715c76c85dfabb50601f13034a735c6669c6a530980d4a04d265139dbe598e464b299a2e6638053⟩
def b732:Cert (0xc01000200500000000000000000000000000,0x20014874464040400000000000000000000000):=⟨k 8 20 0xf4a8321a6021e008d5cbc4b9702019a8903751f586645033f0aa983280c0849aa8cd2a54d02c06e4f5ea8a913726221259a4c8434cbc2aa5521d8f176b193434918c8018b345a64208b419e240bc68f9b64789aa9afeb453239694c566f1521e2866b956088800d15cbe2c06e15528558e734360ed4ae823985c54ccd3a97210ec22a57163cc96c2a0f895528430677378624d894d46d78995840452bc5a54970309a9c026cc901716aa0444ca8cd97cbd49148327ccd95196b25c5b2f97832da349021540b21853⟩
def b733:Cert (0x401000200500000000000000000000000000,0x20814874464040400000000000000000000000):=⟨k 7 14 0x2d0b5a144c8934a3649259a88129e6db5b6d139a9272db2d358b9ef3b44fbcd960c48c43cd96cf727cb4472abed118879d6efc8333ca144f2c2619f272f3c1e4938cf972e0c262ac524e4b91acd4562c3324a025f95af06272f043c3c8b2e592dc13ffcadc9c3240a50c043c8564957be1442cb163ccd384c39a649f092f6b⟩
def b734:Cert (0x50001000200500000000000000000000000000,0x414054464040400000000000000000000000):=⟨k 7 14 0xdc6f45e49d7a21ded4c9f125325b0100779e66be41b528e5e975fdb1d65d788e23934836992aa058cd353a9f590f38894db2c209c88279d3f7af1e371cb71c203529a11b6a2446844a126e14239663⟩
def b735:Cert (0x40003000200500000000000000000000000000,0x10414054464040400000000000000000000000):=⟨k 7 14 0x1c8e6c669729e76a6943c0b2126c581c879d26533cf251a26288b0b727ab679cae4e4c723cd798e7c817000f3dc9c98e6c69961e4e58079ed75fdafeb1000f39ca04ad8fcad4ebfb24dda95a2e5d283cf068b5dd0680b273cf2c944bb52cf41609fdb8d1429c4c903850d9d6406893b0c0298582816d71052d4068339a8a037275fd00950394cf2c39663⟩
def b736:Cert (0x40801000200500000000000000000000000000,0x10416054464040400000000000000000000000):=⟨k 7 12 0xb3ea2db275fd00648094ecfb64918ad9e70b85b484c55328816248aef6cf34406e0d2992dc272666338909d0c96011d12034699bcedc6c620d38a204568b70b07a5070066c051f148d1c2aaa1c50129a2d56112d80a7c484d2b⟩
def b737:Cert (0x40041000200500000000000000000000000000,0x10c16054464040400000000000000000000000):=⟨k 6 11 0x4a779245a63d3264c3284a275fd72211293c73dc77af4a2d6889762c0e40db7196b91f96696a4f74cb1797568d112998d4274394ce599a2b93013069af0c6af16929a112b⟩
def b738:Cert (0x40001000200500000000000000000000000000,0x10c56054464040400000000000000000000000):=⟨k 8 15 0xe51e33169c18d92f8208068f03998d72cc6d0cd33f956cb64ac20badbe58249b8fab3535154ad998f132e301b870147d2c6986df2de39ee3d6b6f9573a25edde743759273cc726b24f4e7b33acc939fa5f2a1c4907c91c684d1d3c98645e331cf09ad9c124f2dc613602f71c82c0d99a2c916b7095a2e705c0cdd78e34a0b1566e2ba5ef39250d29b6d92e69a14482d9383f5a9c42639de49302120bcfa226649434a7b5faad39367cbb560f4030b8aaa02563939aa093c5a53cb3daa7aa1cf16944ac06a8aa4bdd5c9e5d96f07eb8289ab5c90098a740e378b4a0cdc1a57ca247221dc6a1f89c5a2dc1a2d8094fcb92723⟩
def b739:Cert (0x400000001000200500000000400000000000000000,0x40414054464040400000000000000000000000):=⟨k 8 15 0x49b381364298b80e485188f5241439f4b0705f92a0e7ad719ed32380e493fced071c416d96a3904645dad0829e1ac10f35ad2a268b44f5982dd70745a2d73e92d08dda1e50a268345a824eb35c82741b5b8c1959acf109736c366a2742066cf576afdd978c09ac42502bbe6a23449ad9ed135dbc26bcc940ac106a1ede20f3c92bb52612850c9dc6f28941b90321327f72334a1f0a4f0039a25124dbc628cd426d9ea3e13351e08d09b598cd23dd691702045aeda2d3f76beadc69409a2c39eb74b34ede4b81c795fed0e4fec256ddacc7c3⟩
def b740:Cert (0x400010001000200500000000000000000000000000,0x40414054464040400000400000000000000000):=⟨k 6 11 0x2bfb698798c0a11192aa036dbd414db6acdeae076dd9e11371a2540524979c646ba10564feaf4bfcdcd81d6d0a663edb070a7f36b⟩
def b741:Cert (0x400000001020200500000000000000000000000000,0x50414054464040400000400000000000000000):=⟨k 5 9 0xd9e267ab4238152acd282473b68fe52725426636db2484de675e248c98ab64faba2173⟩
def b742:Cert (0x400000801000200500000000000000000000000000,0x50414074464040400000400000000000000000):=⟨k 7 13 0x32d9e32d45c3f8919a2a8ca30b18b28ea107b9ada180db2a18f13a1319fa613630ff081c9f5a6d9af546b55858cda00c025180e46c9206539b3fcfe3251f0980d5e04dcadac475b679aaf121365f3c9840c9c469e220a391853954562f944a8924821e7419242bf72b4279c2d84a8e4703⟩
def b743:Cert (0x400000001000200500000000000000000000000000,0x50c14074464040400000400000000000000000):=⟨k 8 17 0xe5b5724950cd67987033e9226143583e06bcc521c6db24fcbd365af0d33c1e2f195850c0739ea920a8f762f2e06cf07855e2f5285e614d557bf909e485c2264a6b3c2e70b05c0dc68b746119fd53c4232d92729f3dc78c81b64f3e06b8ead2b2a5e06db562c39ad61b679248435b879475460351a2c4528c8c51b16fb70689cca29bed224260fe66b5a6d3328ccb95251cd4614f16ab062852ab09f55cdc2c89a8d4103dadc6f2c9795e940056b61e900968b53751268aa31b3e16c5a384ab7c946e4c476b5b4abca4b01b345e13079fad22ca72719b2ce3c19a890f73da64a260943b9207566a3c12b2e72e47a45b82af6db4c96544d15c8c5b6d92fcb2e723⟩
def b744:Cert (0x41000200500000000000000000000000000,0x400040414054464040400000000000000000000000):=⟨k 8 19 0x5404519688461171c4e328045b145a5e3172b4386972ab5e4c523e2e1c0194271c36694fc84d2123d1fe68510e6e93339e5b76072b2394e948fcc090cce533c665b6f09d8776b44910019278254471a2394c9256bccd58b4889c381b61eaa7010f16f351e697a369f71376d3ea1c461b8eb38052b445aadabfd9661b3304b3792e7863689e13ab31b22c9a8e1927a05024a762a896d550e5340064a02c696c5d3598e469a5194665a3a4c5c586dd1aad01ba386096618925184d45a4301b5c0ebb7aa036084b39a02bb3ac0c8823d5b5f8400620a11056c8fcb9db64bc4af76a56d612ca868a28cc321992c1e3c426513a5a0391887594736eb1ccd36cc29bab1f0358f62725444a0103eaf0b⟩
def b745:Cert (0x4001000200500004000000000000000000000,0x400040454054464040400000000000000000000000):=⟨k 6 12 0x56130e30e0ac11811a238a71930274cd0fcbab098ab118a4e1972467f5837eb2829912326007014749461ad019a70923722203441281a53⟩
def b746:Cert (0x4001000200500000000000000000000000000,0x400040454054464040404000000000000000000000):=⟨k 8 18 0x34d10784a9cc4e73509ce5b9232dbd5a2048080b0d894e5305c11b1fcdb90f0c014e00ac1270490153a3165862cd22712c195db6fa6e11385b719f01c947d299a52ba22cc1a6daa323d58e19138ca6d7a41a12959208314a66431e264a26d9726574345a26536df3c4a8960c7c089c24b686e5a2e862e2b25b03aed82479e7d01259a24238245c053068a0c12482f3d33804b39b00468e383a1b0e54448468764f56d0def8249042289a2891a8e169c9832b846824b5002ce05862c86c90e6e0e0a4b9489e88e34040a1df760fe598ed3bf7b104d71e444d32e4c515b4d8a3603206a9cac6c14f86a3⟩
def b747:Cert (0x400001000200500000000000000000000000000,0x400044454054464040400000000000000000000000):=⟨k 8 16 0x10b270689064162cea26d83ce6b8f86c9009cd14a6ca8119abe722065f205178d149773ea716ca037c912558703325e4e5ad629727261db6b90d2080e411ea6c72c9781c80524e4629a1c34bfc80dc18ac1593d522052030c89b6d131521e50525b3339a692a83800a1a5cb61d0d360131609f2de2036332c9a264b71a8e126cfad2750180d62e182e28196d6292226092ce97f92240926670971a8ebb64b40b068e09940994063b94c82a0e38c1ba80f811688168b02be4bcdcf6ab5ba8572003458d2d57048d8bd52cc160667a44ca2715a66533cb0b5a499c0cce89ea852c9eabab9e8cfe886c0c28c304b85592eaa2391b17cb0798d71a524c559be9613e292f0b⟩
def b748:Cert (0x10001000200500000000000000000000000000,0x400444454054464040400000000000000000000000):=⟨k 6 12 0x1f9c6f0156b316b492bda619b34226ab59903d9a89625e715a12bb66371be932d320a6eb03223aad31eeb95c576db⟩
def b749:Cert (0x1000200500000000000000000000000000,0x400454454054464040400000000000000000000000):=⟨k 8 16 0x2ea61cb351a4a0182e18b35d2ff285e79472a4a7014e072b37a03c354a31f2c9391fe6405202f344e17321cc04a7e5fe4798c8dc6ad04c9fe4c10c26d0c130598da01cdc5f6c19562d7982945e79715cab93372a5e4ac00e67358a73241e4f1167944c4b31b2d623387379b8c4a24ce4331abc31c587209c256db59953ac8ab4c717c41572721330e02c5f946614800c5705b8a183b4b8c4cc2eaa67829257ef88171644a73ca4a13f2f0b81be7b9cd2e75a1e42599a56692ac06a50ca06c1626cd68508902cb619ca8ae9284e87eb7087b4c94792723b6d826377980d63d981c2aa26899da3c0e15384a6e40c0afdcf3cbf5b645e693815a218d13851465cedb3fc8cee2bf72419a24edb2fed0c73ce866b6db14d04275db⟩
def b750:Cert (0x40002001200500000000000000000000000000,0x15054464040400000000000000000000000):=⟨k 7 14 0x11f5de3aad35a16664f5c49b3038939cbaa85a7d970b4fcd865b78592d0a6c8c69596ac16b7ac869131c800d4b11c1700350cda0012981093e512012b178b4f5e16cad42a01c12f59094a512d2231b85a61c0e52d9618d002cc6d960e3556004b5a0dd44bb1150f2004b928166304a8b5baa51e709418d698763⟩
def b751:Cert (0x402001200500000000000000000000000000,0x40015054464040400000000000000000000000):=⟨k 7 12 0x36d6c9ad94900bb5b1c8eafac524b2e5b263933a20f394b1eaf5132a5294c78182e551029b6dcbeaf5107824cf9e215d11667358626b700c88794049cab01a36da04079a0c26d1c688880178e2a00bb198e721c6389129a87c2cf2b1c5965c10c7136af2ad8218e7f6e3⟩
def b752:Cert (0x2001200500000000000000000000000000,0x40415054464040400000000000000000000000):=⟨k 8 18 0x8bd5802c6566c0506b657042c3d000a1cd02f0b948120dd4090e24e82adb2d13404b99c5448f43cec5af68190880b9cf92b1c6d9807cf864b6415840c9a1b096d9b6558c503ecf0c39faa0f2a0bc85abc25b55d97e936590281e0ab5bd6336698424fd6cac60941873d9ad96a601ad66f939cf96582507c3ae7fb426db6c995c821cd452bc6b81a8345151e660f88c17c4c5605b9765232502b0a7ae1ed8104c39f5713653445e105601411ef0a09379d839bd9027aec3962b44049166b4d864d4c341dcd72a249159e41c7da6c82761dde0931359179e17e9823881973⟩
def b753:Cert (0x801200500000000000000000000000000,0x17054464040400000000000000000000000):=⟨k 8 14 0x2ae8d9218e264a9431e5b871aea95ed2aa53ab34f521eb9c8c3686d31b6dea419a58abba5752530e709b08b24c0c68903bd3ad8d8253e502c96cf3cfda0e38913b64257d4839ac36a8564d0ed466ab66ba899f25892ba839b86543bd06d9125a9eb2824ab9a2818a4b548b3185eacd7e597315b9b4984b4b9b0d71b59edeaebb64bfc2551c536dda84a060dcdc7b4b6dfadca626164920eed900c1c6aac099828524bcbc5c5c26d7528d820eb9b65282c7a9275b1b2a51860a4dc18db5281cdc016690e3841cd7c3⟩
def b754:Cert (0x81200500000000000000000000000000,0x17854464040400000000000000000000000):=⟨k 8 15 0xc4a9ebb0a95724315cc2f499cc9f95a77aa0592242960ab3104c5698dae60b834124ea0da63e48a9f32aea8261cd36b00a228145f343487268bcdaea51a0d5669555dd29dae1789c4b130b54b12ce24600494f142be0d144bfd1cd503455b1c90f30241c1325a0b85b6617e848048314d90158e09f518e478962b5926ca0425e499587135458cc629be7d55013de6347861860a042cf1429e0d53a7eac17de18dc2725ca599418663609e540d6cbe2490c78a676618d91e56835a7aa7c3124059e7e9408cfb369fbcd79d4664b8564c72830a463b568bc3103827a99e02850f9a267863050f23327c905923e68931c4deaae48c3982c9e2480947a0507e5973⟩
def b755:Cert (0x201200500000000000000000000000000,0x178d4464040400000000000000000000000):=⟨k 8 14 0x7edecf676b84d6e6d99256760c64a25cf8e38260a7c73d732cb9e69716481d78695828928fe49463bdbe53982783dac96e1f5bd922b19bb855e39f3ece0eb9c0d4a6d6e35eb019055050c698a0987334f04aee346f0922569b4b295d866a4424e4b96c663754a354a7268f0a094c341a2c1012d0e695839afd70490c882d7b05e533fab992cd75464e198054af1367f091073982f833143acd6fd0709218c095c8c15ea48f9c93e117d99269b4d42844c3b124eb07aa03e2f9fbc22e8093319a6819d298ecb40cf903472669126836512ef524431938ad9232d07abb460070933e419d878b2029b6583d5561cc1ad3⟩
def b756:Cert (0x21200500000000000000000000000000,0x17ad4464040400000000000000000000000):=⟨k 7 16 0x1951319311166430a49e8d449d8acd8c24a6696cd1cc683ecbd602580d956133d56ae4ae4c8743e490e270cb9e8d5a1298a192d8541c9796e384bd20ace0c550493d70fc9cb45eac0912bc2fd5872090b9a298f1459e414c182697135a0d2b⟩
def b757:Cert (0x1200500000000000000000000000000,0x17af4464040400000000000000000000000):=⟨k 8 15 0x2dbb5b428818576c3324cdcb2632c8adb6e47d58ad6f77982430c28d325aab06292e192daefa8867eda1f504de198f6bd50af242c3cbd7590134e3d8d1649e9399a81de91b1a533530cc1e3d4960db6b8a067c4f1fca830d53224b41eed1aecef3e39651c0c553a47b4eacb21ca181704e124b6a828292269fed86f44e1d5cbc3a97996579d56db90a384f9fd47b6050e09973b540636f90f92651d2bca4173c2f55cb8f1c491f3b2e0b99cd161ab0c164bc554dd37c994851d8cc78a67b3b03592e12f58160a078f0c1a8524b7ac1a2f8a0db6438e5344eb6cf7b5a1b831c29071224b41ad3⟩
def b758:Cert (0x40000210500000000000000000000000000,0x15055464040400000000000000000000000):=⟨k 8 16 0xdb49894e4e368255e74050f9b90f39cd1e6828e5a0c6735c999de5a83c727192db00ae36c6ccd8b3591bad9fa384df295650c964779a1a18ef47dc09cb621194d2ca9d29c4c18b3ce2c33625ae6cf00384bd39639e2f2e398d1eee44cc29e81cc8d6b64b266f66fb5e1c20c09e8c02c9aa5135fd66a47d10b335aad8650bcf0f430cc053ac852085951b65ea698560352814da7004618b82e142965a104e5050d142b8178550241c8dc84b⟩
def b759:Cert (0x40000200500000000000000000000000000,0x15055474040400000000000000000000000):=⟨k 8 18 0xca15e06edb29ace6c039b35f0eb21480959a7839659c0ca1424f9264834a407aa1e2f812ef524ab35e741b65000e048565e42b0fe096890c77912f25797acf9b8d566b4ef35982cf8035060f862bc772d121e9aa327aeb26525925cb53e3b1a57a58335d9bdb2772618518d7a90bca266036d869afcb25515c9385767aac935f0c733b606890ac26d7389d5c17959b2735ad339bd7991f3f294d2b5ac156f721f1c9b3070a412c3bc2ca6b3e22c9397e5fa544d0977239ae544e13501c9d0d112f61ebf234d1726389129992579594d027bec05f4240a8120b0e586d5e7045b600acb470b401b6cb09048e816578e58532529ac35bdd48207a82e0623⟩
def b760:Cert (0x100000210500000000000000000000000000,0x55055464040400000000000000000000000):=⟨k 8 16 0x4ba7e50d166b9ca8d2d757f9ca1ce92d2538da9543a8c609d29278921c415c3851a415ccd6900645603480530b01ae48ba59656b0a2d321b148a8e0512629a7c4664c053e600a7ea805414185312eb32a83250a7a5c136e7034f945c1c0812b5a1cd0ae2d155c3cbcc6b92525153c7e16854a5053c1bd72a0f4bf4ad069cb882ba328ad506239ae268875cbdc84b0e7b5c608a08e1721241d25c8480b35b05d6935c585301a94aef3545d968a81809f8128ca014f85d025c2eaf69b281860f4a531540632b70b4b346f418423ae7cb9792e1391f04735c2d4a45033d500ab14f0f995b82511a8e09873⟩
def b761:Cert (0x100000200500000000000000000000000000,0x55055474040400000000000000000000000):=⟨k 8 19 0x21cad21573e02039a35e2a0119cd41a5e6da0a7caf09c2d050197ad08da6bcaaa4e15b6aa5e19614b4d5cc72214e79928245233b992d61fceaad90da60a7b5f538d538526834e96094fd363b2a78f4346306878ba4e1c86b066b24f36d4e9fd19a1eed1ae09f57e56812e5a414e33a504f86dcd86d5417b589a83bdbb42301bd585386872d0caf4a0bd176592dc144a1b42a6100d12e568940238264b554c794e16894475cfa839a2e9eb4089e0c9696b465c3a565ad3b5c01c4a29a69ea3186d927c0a6f5704196429ad65953a00a6968b5c8c704acae6b⟩
def b762:Cert (0x400000200500000000000000000000000000,0x155055464040400000000000000000000000):=⟨k 7 13 0x5e5c82939a3b94d050c6735998e43934e3cbff6d9389abcb9380e6237c9b186cd233b21c953df6388d6a0ccb89b8741c567d9086e1c8b8614f4b25be7b8e246165b9964298716b05280368425cb80893189689b3cd43988c72150a503983c1b9ad70342a121509b16451f06e7e94a1b74620b2f4b0da7c078253562de4ad9e2cb324b1e9735933⟩
def b763:Cert (0x200500000000000000000000000000,0x555055464040400000000000000000000000):=⟨k 8 17 0xa649a5561584a000a4ca51c40e334335cbd6b864ac0c9287c73d3294c7b0820f40464b5065704c96892d4120704a65d9cac06223343ae609ead96a1d2961cf4709efb03b52992dea41ad7097ab1e9a0344220dc6a5504a795cd6736802c02bc0a0234593ce6c1725823e0851f061c340c6e582c3205072719b7628cf448061bb4e0e596619d051ce4ce95c0432b0c29e576b04876014b0e7f6558e5e7c3289412b2b9af6b⟩
def b764:Cert (0x40001200100004000000000000000000000,0x4044464440400000000000000000000000):=⟨k 8 16 0x21706970c5993b3a04e250a27883260910c5d73c44ec90ee25c264cd274526a62c26e9e19d56095e72689e4e5a919014c69f79ae296e54394d6404f321b25d8348716bc48734b5e5a7cf92a162786319b61e8025312d92bc5212d2724af126033c838b7a3e4e311c0eb2c5593219674ac93389bcac51cdef0154a5b64c02a43400a3859a1ca530d89b698df325dd310b35801014a52c4117035a64b5b36b4880a4b558e58fc6fb4d882c02c57f3e8cc982f86dbe514ba7c922c425206db648aad58886647ad94a6c736581830d3414f755a734d114c068ac40089ce4ba0c9831ab051dac0c983126a50871b76f71ba8974a79755a93⟩
def b765:Cert (0x40010200100104000000000000000000000,0x4045464440400000000000000000000000):=⟨k 6 13 0x1b241802b872c14851f8ff3c48987851c0dd41487a5a25d3c5f82245b24044555b57d6a9367994390c49b301bed24b0824a023e081a116fb7c70ba932714dd594199001853⟩
def b766:Cert (0x40010200100004400000000000000000000,0x4045464440500000000000000000000000):=⟨k 6 13 0x48d6a364726a43f749a47367b384fd76b5c51e6c63c86f138fac4982c93d7f76c9aee27a9291459d2b2446cc2b6c82ba893fe60a57890929b851666cdb3a2e064b7ef3a1b0868932003⟩
def b767:Cert (0x40010200100004001000000000000000000,0x4045464440500400000000000000000000):=⟨k 7 12 0xd94c896d9ebd3225b13320ab963a5b16e739b6589853d7f9c39918b72c702320538e62a04e44c95095b3f6ea0e6c7322f727b5c696ca05741a317f4d59cda02464222522021a0f77d974e39b29373235603⟩
def b768:Cert (0x41010200100004000000000000000000000,0x4045464440500401000000000000000000):=⟨k 7 17 0x36a82a0d1c61c81178c448f5d0757263069d4c5b67ea6b352a20aa54ccc52aa34d15ea4a79a50c6d92a71b6d1094dae06037c1142bd4f311793e6940ae16521e0f98d12814ed4e68d34a1f01e3c18434b352094dad13d541c603⟩
def b769:Cert (0x440010200100004000000000000000000000,0x5045464440500401000000000000000000):=⟨k 7 13 0x1b385d19adf6fb3c58056292a4704848c207292a1283be4825325a1921d8c32f592d619ac70d4062483466190c9d68de76e126b05c156177da95fd9dcb26750325bd94a2330ad468952335a2159d3159223f919111a7394a68914a639997f23e7d971853⟩
def b770:Cert (0x40010200100004000000000000000000000,0x405045464440500401000000000000000000):=⟨k 8 15 0x8940947db1481fcc533474cd68309692d02eae3985339a24fa6a9c83b4ce3e8b3a3e7eb550ad164983d057851f4aa946ad19ba91f24aa15c2a33249062f04b4c9c730a67b42896ff3c63b85325b74466039a68bd48dfe24d92466b903a30e934f8b053a6f0e8c93912cd69d3ab6ad73c7b50575940c24a8a4f0c49a15a2b6d3e69097591e70b27d87a2ac94068ce29aaee5abe215f20a9562a25a04664a249a280afe9ca890170bd93a94703ee67981dc4a2242a29830931cf9b0b74c00110ed6c1feb4582534449068cd9704158659ac3e87992db04b4c9bd7e70655c2bd6080259ad83b14738502fa127458a6d63989004a4a800926bb5404403abb5fa22060d3099e529853bda7340e55d5c1268e9db3⟩
def b771:Cert (0x40000300100004000000000000000000000,0x4055464440400000000000000000000000):=⟨k 7 15 0x6d523d5aad171e95a7a900d94a57a7f578372bc855e4294b72bc8502c2158057a59e6696b7ad699e689a7b91256aefd200f59d759a386daa0dbc5c8ee9c8461b568e4742328c985072615940e8558256ab6abaf4a25e436eb917556438acd28b4db275ad7697a1232dde758295c17ca759582adee15609c9c9cac3c03cf284703⟩
def b772:Cert (0x441000200100004000000000000000000000,0x4055564440400000000000000000000000):=⟨k 7 10 0x62451c349001d50cd0cc739a0a7acd2b9a1346b35e5db307cf8a679aaf066a758dff28ce53a5402b9ae2dc6e01ef29026e366b181b6c879ad6b37ca89794ad72558366767dbcfe06b2c2410c703⟩
def b773:Cert (0x51000200100004000000000000000000000,0x404055564440400000000000000000000000):=⟨k 7 16 0x109125542b11c894c5cb5fa6bcbe5a105c2a8c8b94abcbab110315a61982b66bcbea3e08c1f64c02789900ccd50f2c068e91f2f9f98e7d98e05609dabe05556f5ecd5be76d72ef9e18ed2cccf8ab64944ae0a7abd2e806dae609af8b⟩
def b774:Cert (0x41000200100004000000000000000000000,0x414055564440400000000000000000000000):=⟨k 8 15 0x54a66eb0027a2e1116eb1a316941911bed0adc6c2468c5753c7aa1a536d6a791a5c67c11f17392aa38ada15dffa5579739da61b65e5896ab52b9a55bb4e047bb728ab56ea89a2db3fca6d26372797c46cd4e71cf2cfb3de0ba1eadf20194a301ad10c41625d7f708695ad2bae70334d02a1224d25baa268a8dd89864e8440312db2a18fa2c18652b4cb904927a0c57423b4e900c1f97be7363123171cd537401c6d9c48024f6998b34b100c1a508aaf768918fc1359a58fc014db2e7f3d147bad6e370157296a091d58b94b9371b3de0ba198d822f12b94b811c0fab⟩
def b775:Cert (0x40000201100004000000000000000000000,0x5055564440400000000000000000000000):=⟨k 7 15 0x119c0092a62cf36be3eb46793625312c4064538395f182d0182daad6992d862959ac1a2956d37460b4c695801b26c55675c28896a90064d736762dabbc9de54c5a7da5896b3cfd7267834a61f3a8e9688cef8557425f6569c08f8b⟩
def b776:Cert (0x440000200100004000000000000000000000,0x5055565440400000000000000000000000):=⟨k 6 12 0x116a606246e2b35c6d0e1b0328cdab0a0a478081da99a468a72a0f18b04824799530c06f94103825ca4a88ec02983b4a80a753b824e06135182a6992c0259562449c0d960e14ccb⟩
def b777:Cert (0x50000200100004000000000000000000000,0x405055565440400000000000000000000000):=⟨k 7 13 0x17b769b9c36298670000a59346ed915be4ac34c33ab6e7db4188cfe5b361bb50cea9aee723405e559f50d2ab81f0d83a376adf6e02a8a006aaa0a596e94788560714466d35a94614d184d8aed4ddd86890aad9cd029a0cb⟩
def b778:Cert (0x40000200100004000000000000000000000,0x415055565440400000000000000000000000):=⟨k 8 15 0x65e8d6e0f45e619b9faba01a0c9a28e95731cfd3032fe50cc4b6ca86e49e6996839fc8c90cd8b6ae12548dd7d28326fb4035091f2a362f57d6cedc0d61bcbab466d564cba312f8b47ebabd123ecfa437366a9d27dbec62c05b36c8063c48dbf5356e9123200d1d56fb5430daa86624051a588db045666248db6080c31b58704b61ad9e20f2bf5b7647a2b9b2619b266b6db04fcb6ccd1894871877b6193504f2e54782431b58ab104f92e5234d2922ae870a678255d0b592786a8c131cc48c5ca4c023c9e72543eae06c9956ef2ba381853⟩
def b779:Cert (0x440000200104000000000000000000000000,0x4044464440404000000000000000000000):=⟨k 8 15 0x25426e066ea4d9581d0098214a5ce86b34a5aab09a3a01331ae29581d009a908ace9655a24280caa0a52e3b429c2133a596431dbc7c4d3206ca6c06710559789e2aef0c0e41c099a7883c0ab0d3489b2d4b3a2d689c4d97c40aa78381301b014b19a74da9e3016f2a36280ccd4ab532a1512621e157d7a1079af2c09a2544740a14986672192ad498a44b3a6d5a36ce235aac9489c31f66bde60e885dd4d2d74b42e846034150988c0e58cd6065c40d1183d7a5d2aab0d56872c96b8182a71a91b9ad0581a8d49933⟩
def b780:Cert (0x40040000200104000000000000000000000000,0x404044464440404000000000000000000000):=⟨k 7 16 0x5589af7cc33aaab0a0cde2d12aa1037cc3383e7ab5e1d319a6bcbc16b5e08819139cf14e7855761b694b3c8a479e414026e402cf14c140d33231161d4a44f9795df77a94be084f979606894270c069a60909d737da84e281d5933⟩
def b781:Cert (0x4000040000200104000000000000000000000000,0x40404044464440404000000000000000000000):=⟨k 7 12 0x3db57ca88fcc1082672a0a57d4a5c0c369338b19a0112155402cb2572608164aa4301cac450ccb281aa43aaf6b44a9ea899a93e5ea05a208d54c6ed513ac98e0b15ad412d5549caa902b442815232b75ac5a13⟩
def b782:Cert (0x40000200104000040000000000000000000,0x4040404044464440404000000000000000000000):=⟨k 8 14 0x63b7d15720eb35c530b690e45568b1ec34d90cfa9afc59db3b619f535669a1d4d79091d560af47358bc403551797d429a1c0c099e4031394659b98715900b5c0ec3b4ca24e63b5181ade55c31db01c8a9a91921bed024145c8e328702b00013670200c5b5684cb347df74b35dbdafa81255e5211347f5684ec3b64daaad4bec81c8aa81908c0081ab7cd533746a809c02adf3dc44a96f9aaf6b526f909a22ab34c12668699f3d2b4cad38aab208e06882adf050304b8f3dcb3084c5401102f720689aad49933⟩
def b783:Cert (0x40000200104000000000000000000000000,0x4040404044464440404040000000000000000000):=⟨k 8 20 0x156d9381320f0cd5862242b4267b549a0d3a166c903866aa13c76f526cb5484ceab61be3639c20037a2b674b6005664c3548c36d8644cf8bd4a24a9a268b8e52946627eef44007f0088c46060cdd2b37f88cf8b8cad0920958185684f183a27a9ead92d903e8d4f1bd5ed84302664eb6dfa94c0a8e11359a642074f54e8644404c115089032675592a17b61e50f6c46754336d84c32ce8d5a4d26470f6d8aa201484c142a0b2848d781332240cd9d733db881793a72ca7274d48987b6c94b875596436b10130c9571ce9b567b409099e02573e2e558abb62d7d51d322433a5a0368bc7e80117aa14cacf685731a21462d09b299303370222555c653a5559643a2749d1ab0539b659cd666e5544cd49cd3⟩
def b784:Cert (0x440000200100040000000000000000000000,0x4044464444404000000000000000000000):=⟨k 8 15 0x2d1244e00660b44b8b05be586702110b8cc65486349a44719f178cb60013a5949f31571ca4fba962033a5810ab65a893e296db4787dcc293460316976590dd6f03a3aa365d4b9f31084ae60f5029f301be10aa869a97e00f042761b05a84ca83d9381d29982a5e560874ecb6a61b6e912659f1c6f90f3a8069170cc806baf107845d96ab034278ac78940026137c551244e254ce2ce9ad60b32d2b59f01660a579c10e98a5893833701d369bc55465da4c8680cf28240c0998d3063469ab2f34199e47ccd2ccbad49826c89629042a32c1303c4c10c809a133afb294e14bf26e8caa98b349d7529f64a92a55111032f8033336cdc293077b7025391f76506015d64352869a97e2f17e868440c36271440e4b⟩
def b785:Cert (0x40000300100040040000000000000000000,0x404044464444404000000000000000000000):=⟨k 8 17 0x5905f0ace027e2da6c3c5d51d7cb40c9c7802209a4414b7c1673050522cc96199b2c534500446cfb30483ecb1da9142c9b3402355b443a6015c46269cb55b043bfb2c32231999afc684ed32397488834c14c2de3454b02195a1324a71c31c69942381b280f11485722cd149a60ae7a00a65467e22884d97c0069b271034819b38c98da2cfa70b3b56436755a93⟩
def b786:Cert (0x40000200100040040000000000000000000,0x404044564444404000000000000000000000):=⟨k 8 15 0x1d69165311f0080b50855bade085da9a254ba11124425d10189499e729890990e16e8d5366a5e554884da9d7385ba2a888a40485023121301a3b50995319a4402211a9d86e36af20e79e2e1a27a9ca47a354f8a5f6489810d6e842f61b5ad938ad297c52a04d66ad49c12a5f0d084e99964f920b3014b02326a86690d120b6ab2a6a4f6b15accf29a3ee3410c50366e65999f113a0c6c95e79982684c12610b8d2aa0e9c69b55a3027f9ec98ef2ccc069a5b9e8aa026c9aadad499d60358a01ab10941c09ea60e44e4b⟩
def b787:Cert (0x40040000200100040000000000000000000000,0x404044464444404040000000000000000000):=⟨k 8 21 0x49bd50c1562e18a783143d583aa3ae12cad492ad3ad4be2c56471e7404ed27c9127f9429930711570bc04851a39c56c0083429491b2b9b2e010293e659f1e640664366e7c19000d7ba1155d968d55a74b64d501364b333af336c3668005b6d91c91a00557b5a93849d2d6d18d90745b76b526b90270347c1f7451e013708817649f371e5a275783811ca4c332c949b8df234d3364d1761809b53d1b004291978a00132ac920218e36a71548f56c2e464e08e2cb35f22aea5c0d1b5a205c16d97395e68e018d52f81d684d1ca52e3db3e785124d7e2c0293b5044ba97e0545422f3394e405c5f80084e969b1788481933⟩
def b788:Cert (0x4000040000200100040000000000000000000000,0x40404044464444404040000000000000000000):=⟨k 8 16 0x3295b442494f49a27b101331aa7e2d4d004c331cfab260ad3a4e40980b4f57872393336840118b34c30fb98df253ccbea118314e8011c32675c6566d33af12c980b31b964e53490c9924755cc54ea49884bab52d7204f8b9515a75884a5cb335cf561919ba287643aea02799ae750822683441338198d0218d53c336582813ca21b8d13f572bb0ed90136a6e342a4e0b6cb24b314b31b582db3e06cd52cebe534f882c523c002305cac99a13⟩
def b789:Cert (0x40000200100040000004000000000000000,0x4040404044464444404040000000000000000000):=⟨k 8 17 0xa6cbcae8abdc596bc05752af8613481543369a2bc28f5a91a4324c26462218656bae7c5e36555a960971d57b56a8b870c2272bc7d762a02603405a4ab916ab478e188c6f19964042ac9689cc0a22ca6265620264365623194046a684e14d82accc080b703108bebfe4c04d22666fcae6439db84150045c55cec33531da04e2c057b51669b08f35c74c0d9e2eb9d174b44ca03052e062315cc87d910d4ecb5260373383020cd02ec5911946bb2dd7393e6ca34e3eb9b29f7c1a9392d12ae003632c38664c06c52b86c220532629e054f189215c806a4dc6950c651168d23fc093cce520c0213266ab7800d0261b748c00d026a4c9884049f34948c952eccdd6933254275cceb⟩
def b790:Cert (0x40000200100040000000000000000000000,0x4040404044464444404040004000000000000000):=⟨k 8 16 0xd222e7401301bc3e9618e8f29c8e68c00100136b5262b556c3247c3440a61d064e8cb653a0ac16c0067c484c6689e0e49728157a9321b0a908b41c484c999ede3e390110db833be382a75899362e034e2e1429d3c583056c735278a34910352c0693148eb4884c81db349aa5c4934b36144cf6225f9456cc92c421e4ea533aac26c08e130924c9202b58064221a6a4cd99ad26f1b606a93e0758ce3327949337062cb3dae35896b3a14c71498ae56ccc54889305b2802666cf105c60e0679ca8c90ce90684e54e8a557c70269d64c3dbf95a204c923ae0a5f162a14c378b8e009ca976cd0a4c1d2713c348948f12acba52644c4933819ed71acaa4d896b28e9998a98e2265960952c229508b2640e32b982d0684ff9d73⟩
def b791:Cert (0x40000300110000040000000000000000000,0x4044464444444000000000000000000000):=⟨k 8 16 0x52c9d59079a72f5a327b963f8aa0175f91a6ac3af56ea0fcaa1da468ac4ac92800212234d85cdb27ed6e7dcc17b8acba02801a66ccb6d56a4c14a1af74ac1c91324dde34b2f04527534281974ac5ad69924698857842f1ce7822e5f0fcca8342cc9079e4e36182412e45e609366e06803a5eeebce2c93198c90fc21753407c4347155ca6aa0996558b78f1c4116988f52637254310590d4a1045e16b24b33c187008932b41830afdf9814616b01a13⟩
def b792:Cert (0x40000300100000040000000000000000000,0x4044464454444000000000000000000000):=⟨k 8 15 0xe4ad2092472a17477e514d0ae472f1e22963820f3a4e4238b05e2aaf87d35181534acfc9866012b1cb2560e4233ac9649f285b03cf17544469b55c4a5ae5808d69e0e15acae382c269698254b28d6690760eb655bd4a6b2b8b3264b6239091603597ea0bca9acd222471943c395c5d0dd4c20cbc4585a01a66eb34d0110d0f2caf8a49cb4265340fd3644d0e628159e66969f166930cc822260681543466b0488078a0acd2d94dbf7281ab7391a0c7265c8bf323c70ab972c076321b141dad5de7d814b4e2f7243068b41a3b96746a3430b4c06b99a3123c685b4d43c0465974ac7ecc1f08d8e4755a93⟩
def b793:Cert (0x50000210100000040000000000000000000,0x4044564444444000000000000000000000):=⟨k 7 17 0x565000b053515688009d5b71398204c63575912004160cb523531b75e8d936278cce186d6da5471aac018cd6b2c872b98c66789aeeb4c618e06895bd98602b6484d81a009b326b04f94f198610496829ba2eb64adf24620734bccc69883c13⟩
def b794:Cert (0x40000210100000040000000000000000000,0x14044564444444000000000000000000000):=⟨k 8 16 0x8b2178cc458aeb05a746630cb8cf879ca66e04b02ae37cd9d8b3e10c10389765a9b4430e580657015a0c105a0b60863618081c2fde0c0f46634c3863c06f82291c64c00c2ac6d4c14c98ae82884a428c0d01841c40ed2ea6207a34c810c3d68901eadd002015632acf3c28f555981c8acd1e45d1ad33d38d5218b806b59f2dcb027aaca1582e206a5a2f15d3112811786206e41425c978a711864a5c2ce634c0776a20f582c6d8a604c55a68bc3baf12f40b7c58c06e924b566249cb3481721670da05fc7160019272e466902f2784b030e5e8f94411dd29cdd2fcf724440a9b1dd2d55c74b02a66347b922061801c0f32b5d98ca6ce2944e43991a6482d2b8c701030ad6b⟩
def b795:Cert (0x4040010200100000040000000000000000000,0x4044574444444000000000000000000000):=⟨k 7 14 0x566c00814af5618804a44f3c81a974a8092f5da6440f56c6dce96c22403d5821c292b081953367898ae9581e88bc68f12a5df20882445a235558cddc8042a6410bc5ebd58a704ad1b2417ad2a07434800eab31a04abc143ec0036683508c68db9d936e8cdab⟩
def b796:Cert (0x50010200100000040000000000000000000,0x4004044574444444000000000000000000000):=⟨k 7 14 0x5a46804d940040279b2bd68aa0163bc9544d1a4f2ea49d04ad2db6d716814ade8790a49744f3a7d35de6099f31cdd3140ecb125596b8dc42ad135d286569c044e8eb9f0d520cad3aa81a2c9da4098ac554d0540d104d99b8d5afc93e57329b55a19303ead93550cc66c09e75227467c82663⟩
def b797:Cert (0x40010200100000040000000000000000000,0x4014044574444444000000000000000000000):=⟨k 9 19 0xf20b0c0027c03e0f085b2855120fb3e10b470b636db0a24e2d13c410b6391a2b1f94e30ce533319bd574d08b55a24663259bcc1f36ac1426a0c48899042176186a92d38bd08ac762f1a2804963068f019e2d148b0ab0dc4d3161bb889367a2eb7548be088578a02d352ee1377d955fd365016048d3618198e45006858ae65b8c5b022e2f406440363419321f4e2aae9980dee22a973401b14d180daae8bc588840993d5b3a061f4d18e922107ce2dab6a7f96271a63ecb8ee5b652aa6e5c6df383c10d0f5601d23e38065c6c28d9a29042a5c014e369a14f463de60b600885128192eb17aeb242a86885e2030272932f74049581e90989942b667299e52992c9d1189c052d3052a0290ebbe2c2abe9e274f5545c0cab⟩
def b798:Cert (0x40001200100000040000000000000000000,0x4054574444444000000000000000000000):=⟨k 8 17 0x56426b1587aacd171ccd254eac700f427565d2d66459a0c4f525a2944ba00250d3ba56124cbdac36a5210d753fb99932c562895a3a2ed6ab255290869dd7e5684f4af1a34001d25432eb9c0c72c972d231034bf0029843f869b3e9a31882582690262b4c39664f56c56742d6e1d60623e1b3462dab7c89f8ad4c58e4472ac422c6e9459a2d693564922a26221bd7ca21668978347f926c041a3831f5ed23432daeb3d5ca319516ea6348a8d5c0eab25b0f465250975ae7031c81048c310870d5ad3⟩
def b799:Cert (0x440100200100000040000000000000000000,0x4055574444444000000000000000000000):=⟨k 6 9 0x7db549deb324a5e678ba1a7795248cbd5a1cf211be425da4c98be26ac5375b16b986d24ab3ba4469991d724334a8c3b97435a65dd35703⟩
def b800:Cert (0x40100200100000040000000000000000000,0x404055574444444000000000000000000000):=⟨k 8 13 0x3ed017b4aa36ed74ab5d2b56d40155826c83374433e2c36c32c9a9ea52d380932c46c9c36a3332d4991a56bab52f8b19a9c6aeb5b51cef2b7f96d0ed9a372aae974334cbae6d5b16c9e2359ad0d5b0d3662d57a219b278f8a54d42d0d5f5664c120bb5820a55b8d562d60ad4c15649625d664a7b80e1b237c9972a640034d59e5a32b5de4b0522922ac66e8866d78bdc6ae860b1028264da9f9009284d0dabab8180dfa45186d934539c6deab2373b8d59274b335f149afdc32f536907cbab6daacc978800d36e779b275628d019c4dcfb9c0f93740003400d383cab13d58009cda8dbbf4ce51351520ef901ecccbaac368d2d234ae61b68bde68432b9f16e36b955b2993c23229da4f9d5c4d59968ceb⟩
def b801:Cert (0x40000200100000040000000000000000000,0x4155574444444000000000000000000000):=⟨k 8 15 0x2b2c52ac4401661572b8ac5ad7c5827845389b8c660656baacd3048a4726b89699ad8513deaaf42c66fd6c52598d71bc7d508c663378b0089ae33c7a14161dc6bd7a584d7a1143fc80e06d05a30c59d68b11deb9823155619aa9af6b69b8a23000628a1d6d3638b4fb2b55dd69d93af8b0ac55169a706204b8b1da236805c689b8cd9955c8d56acd9e49413b5a2244aa50d7106b4491b532cf525497137a92b81578b216ba2ee6c13aa13a58954938c69824cb9534d1287d523ae74ab79801ca19d2cc0d331ab462b98926d24bce1304ccbe564c934d066bc5afab10759a894ab0cc8e44200eac762c6b8a648a8241e39168cb6dadca20f249476dbe7c104b9186746a16e1c988f311ed703⟩
def b802:Cert (0x440000200100000000000000000000000000,0x4044464444444040000000000000000000):=⟨k 8 16 0x6c95350164b71d97bec210021e2e1abecd83bc06a15880b580d42b0d4ed3f4c24b15ba43c0584488c089ea6c3a675942e2b00370082226d040640c86a5f2709d4a641d394a008ea5f64681c6ac09c27c91b02682ac9a9499375af0266ce13c3585f0a9ab3ae1ac1f255df20651d822e7199377e9c2c8ea06a59970933e2ac325ac43df0dd39000ab1ae78b3a6397aa502ee4d5b8b5621087da9d1a9c58da982d80f561c15644e143d15c491d08bae839765862b0c1e970e0360563b5498288e552c09ef226eb56840a782d083664481933⟩
def b803:Cert (0x40040001200100000000000000000000000000,0x404044464444444040000000000000000000):=⟨k 6 9 0x26e0d5702309af7f0c36f2f05ac56a97b3418e04703a531e205152b53b8ef2d93910cdad13e5a93⟩
def b804:Cert (0x40040000200100000000000000000000000000,0x404045464444444040000000000000000000):=⟨k 8 18 0x220424927a80b9da72412e40bd1ae78b2ce801f93125658a401d68e8dafa98ad3e5647980d2ae39d9d202e2127f9da91a39cf0e8b7ca724705243e347c5aaa4e0c385127600228932b89b8cca81a1345bccf5c56c01b2365ba3b232dd142060a247ac407c5a149b2d83d91d65b548752561e852b95a01c0dd6e8fa9a2c7266ed29049b2d65ea5b0687ceac199149a3a2c09d64082b606eb529e8406dc18f3a5b0f561b7581c32ca90e842560d1dae07e012000d72b4f4ccf0048024d4b454ba1202280a252fa4042ad96f000230407a0ce9012c6430c8882ca5270123d5881a4d5b2d800b5eb65ac5e092c16ad66cf1f23a10b4f96a064876392854875c5c264d19d3⟩
def b805:Cert (0x4000040000200100000000000000000000000000,0x40404044464444444040000000000000000000):=⟨k 8 17 0x332565649532f1712a9291d9219ba747ab27b5347560bd5e9bc24cb71a57d17b5d503b4ee94e64a478c0a4a6db24f24ce938a9dd7666084a81eab6607d5a978a6c44e83e33014898809ff39a22743530cf65864344c844c852f15386c9a01392c33232b24c927239340ad09da50f7ad162d3038502097faecf54861b2d3e21090d9c974ba0043203a42b6a6036c3d5ad42e97c9c73950845a39c914d006435261358928f327b504be552e13d5a2a4ce9a33de94f9a3a2eb10843205a035eac680074cca1982d4e5309b78da2e46dd21047f3c4ff09b19703cc8842056759e44e134448eaf960a808ca42675aa1479366a4e13a42290064dd87f98a4d98081933⟩
def b806:Cert (0x40000200100000000004000000000000000,0x4040404044464444444040000000000000000000):=⟨k 8 15 0xb69d3e7f980dd145be4cb86054e7a945235cfb3f90c0a90c9e2ea480aa2d49df75738cec999fc01b6345166415b3456cb6648d4becb1cc9c84f5249e2966185a10f58642ac7a27225824674c1457542a8b42d26d1487acc80133a562f3adfa4e198e46499271abab157ae1c2b93039433f1b4c6cb06ae894993089a2c2483d66484b16c96ac5a8cb92a2eaf8826f131433450084d48c90075813⟩
def b807:Cert (0x400000040000200100000000000000400000000000,0x4040404044464444444040004000000000000000):=⟨k 7 14 0xf347a2146cfa88b95820a063b4f865f13a4cbf26cdb200798c01af565c8c76856db479c253235cf0c1b5c0d4b7cdb1a875011788874b6075301b45a2b92d6d13110b45721518bd4b92c1500665dad6bd1b16cc26c33421b3026892aec78ca1e14034a01b3322670a1e896a2afa4f5ca81188458c1601330a2260926efdc280a49068558f13c59d3⟩
def b808:Cert (0x400000040000200100000000000000000000000000,0x4040404044464444444040004000400000000000):=⟨k 8 19 0x3b38ddb698d2700cc640cd6783c01a7cc1e58891ed3aa2c8cc59faa14ccf41e6c496549d93941c31b31c32b12dee2db703e2426e9c3c6da9c84f7689624c747b913e4bb65280b1f13d3678ae88bc484c068d3452a390cb62e558b4b4cd86bdb224b5cad02ae564b6a40d12758133ce0b485693d76026e8e13c59d3871887ecd725d62a15c323ace97ca74b559d2f2a064cc322344ad8c4813483d7f97103b542b10099913⟩
def b809:Cert (0x40000200100000000000000000000000000,0x404040404044464444444040004000000000000000):=⟨k 7 14 0x21225920e4c04e37d20a81590a226034e984d05c1bd133e1acd1da247ad1b59e4d8f44cf564b84ced2670352659527105e59919649903427b34c331c8e54348031211968573b606759a415a9d8601ba0e9d874899d587509c33⟩
def b810:Cert (0x400000300104000000000000000000000000,0x44044464440400000000000000000000000):=⟨k 8 16 0x123912e44abd48d2e9227a9348598291297058e55351109634ca85d6b55065509eb5a4a41671b643938957ad2ed4ceb5b032db982990e6a98e642c5ac12e30090886b05c0243216696a4b2c66a3d9026a557c544f14d9edc669b019234618c55eb8908c369a679b1184582c00e44cbf522ab51b644876d76cced94502121b34611609128e2b52fb227e9409511008bcc88a270ad02507f4a70488123670785c909b0c39aa5c90ad62b108a852c94cbe80ec317e80ec2ab12df6d06be2a9355a90e40fb0816b121ac52c04290cd8aa4c8d6b7ace9d2e0a501e9b62315993e2a4f13d60a6014d9b2a1d09828e06b5f282f160c76bd7a5a20a02d9e1d54c9b2aa80f09959940c45684e92f5828938b52e6b⟩
def b811:Cert (0x400000210104000000000000000000000000,0x44044564440400000000000000000000000):=⟨k 8 18 0xd34194c8e0506449d4df6e130e76f05237344c31b855a33d74b124922d6b659fd7cc2c8024861056ca0c5bf0987f95a2aecbc4bed0a0670c1606b7e385a5a93130702784f1c5190019e29cfb6908af10ad9480285112d654ca358533cf77050a0a785a9739808c8e7e6440e11585272c3a1564a5eaa961735fe4d32380d5a2709ebe9201424600a0cd6b6ce57e921a5d96d92a2a5248784a5d2b10906fc231ae0ab9acd9824a84139f971c3b25ab90de414982d10b5074e292bb723d56b56b9b730502b0d5d102b0b5950d2966b48150d226b9cd68c51129f354cfb682c7361b235232b114bc2d14163cf2019029a71b56a355c2d3c32c16bbcde74b662d61ea5873⟩
def b812:Cert (0x1000400010200104000000000000000000000000,0x44044574440400000000000000000000000):=⟨k 6 11 0x149238d6162709f22400540acf24594e7e5daff698e2b1668b1c288f498e0b3046bb5c049981102966ed584730ac2c29e354a9402c6054402b3ce17294a3e153722b0a1d3⟩
def b813:Cert (0x400010200104000000000000000000000000,0x1000044044574440400000000000000000000000):=⟨k 8 16 0x465035fd35f6c8e06160c84a72703582957235186a43dbe948157aae0886b75da2af26adb9827ce49574a05d98e0c0d74a8ca5c035964a8010f6ba5b14140b1cdb2c5f4c309e1614c26d512b576b60288129c390d68b72f7095b5f2b90930c2c73d45615674e32942524954a566e455c1d41985543d91b03df8ad122c0d4fb699d48ad47b90203009c053c267943eaf1c81349c00dd40e14c82a906a22b1f240b600a836e78b0423203e595ea70090d75819a85a0600425950cd43c86974ac7b923260498640b60aa14d4058371d76c599cd339f0c69574af7d2407002982d4ce547cc043dadb294e43592fd403c9d2bb6a232020053c2d958914fa280bc18889ee494e44706248ac282cd4b⟩
def b814:Cert (0x401000200114000000000000000000000000,0x44054574440400000000000000000000000):=⟨k 7 13 0x734172be99cd33cd41299b8d9a1e050b3441e30fa659a20f3aa68294cd6b053235f2533fa35339a45440a2ad19129d2f9680f76a60a14e38cd060500f9479ad65565ca8ed8ae182e0c159a3cec154a56ba2633429400f6b156a0af93153246050a98268b957190a09719220a01d6488028f0b⟩
def b815:Cert (0x401000200104000000000000000000000000,0x44054574450400000000000000000000000):=⟨k 9 20 0xf2042415b842cbaec527285ba176bf48454b409b195e7e921070599adca0e616036cd8216ab5978e66b24e706815a160934ad3938ca16031af06b9410d5cb6bb26a44d721afd6c919828d3e8e6fd153f2cd7cf2acd680e326b408d845856e7cb950f9d901955b3ecd56430e02ccca4628abe70f243dafcaf394359e476997d10aaecb2a42f06db59805f434d43e38d01c16b54f9655648adfc5c29f2f918baf1fa0bce8b7da4c6e58e5a8cc59a63a1a35b44bdbd1167652359a8f00a53319bc000b3b29acc98a646ad63589366d765226828940805375bca868956f1a2afa679f54666cdac76d97159adc11455e3518aa6729b2d6b151ae299e6a876c5785bd629954a72820d7d9d290476a328d7abaaf58f0696bb2c1b6654cd12e158a7eb1222c2f8b⟩
def b816:Cert (0x400000200104040000000000000000000000,0x45054574440400000000000000000000000):=⟨k 6 20 0x529d78bf8191258f123934856897f4c0f8b454936c92384d796e018644006cb23845f3583c7e8e1669f300900c2c54061f849af2f16bbf84dacd2e382d65503e2⟩
def b817:Cert (0x40400000200104000000000000000000000000,0x45054574440440000000000000000000000):=⟨k 6 14 0x11506caa0c80c2ec833433f4d46024aac2e468d5072c92059a6d8aaac1a3e5d8f7a1da2cc1a6d1a2aa1b56335a9404d167c3f4d9790c38b7c82e16b35ab094703⟩
def b818:Cert (0x400000200104000000000000000000000000,0x40045054574440440000000000000000000000):=⟨k 8 17 0x44b2b012fd40624c22ad532b20ad2a00292190d0185c0e944f1a21b41d7c9b16d5a8c32d7be60789f542d1243553271460e38a97898191c15665d76f16bcc916beaa468e123344835e8cfdaa24715be718af862cc66c0865774645066c0f2533c1ad5ed2270b19b15834a8430a072ac47041ab51e2c57b66ab56f94668a86ac40286a91f08ac59b7309b8ae4c869f00f321938badf3f5756354a0d5354d44304f9107ad8525e8835217eb95f540cbb821c9726c0f8854a64dacd478dcf2c074a559d349a6ac7bd606af0854d58b6bd19865af46ab08e9f08af881254a1802a9f0b81873⟩
def b819:Cert (0x40000001200104000000000000000000000000,0x444044464440400000000000000000000000):=⟨k 8 12 0x928a2069eb05a7b40b3da03c186d1dbc702cb36362e9611a7ae920b7ab62c16e0e39e11a5c1034c9dc1518c542704685f64084e840943c6b7ae1ea15b8474c936adb34e31609f04e590e013d24e2cdda52f0755f28d310670ba5708a8310615006c12b4560c5ad6235c15613aa0a181304f938308bd256b35c50f968616a58cd7ac5c2d30d002d8f1500305c2c4703⟩
def b820:Cert (0x40000000300104000000000000000000000000,0x444045464440400000000000000000000000):=⟨k 7 13 0x7285e025f97c172ad7cba584d7acbeb264e26e2d7a5c39cc0e26e2de2ba5f5759c3cd8cc40e5a79a991e8b3412a07958ed40cc728da97c0d6b0e699e583e57b59a708045f594be85f6e9225db8caa30165bf48094c57d59aa5596eae2d4b⟩
def b821:Cert (0x40001000200104000000000000000000000000,0x444045564440400000000000000000000000):=⟨k 8 15 0x139c3bd2cd11e1365b22c5085e06a0d6494272b259a8555a6da9d65549b6c80664c66d93d68d90ed16f856555e0fabf56a61de812b370635395a1a7aeabe1d2b90df4b57f6d8ac93a15b533c9e40456891eabb2d95abd2bd110d7459a6845e455455cd224dd4d4a98d00f6b462f3c80aad1eaf0b4274b48a2fb0c02876ed556a90a7494ce0b679c622330b3559b5585200a4374f585d85af27cad5c69681345c3436bc251e2646cd2ab36e856a0d6db3afc2c06eb678d1e6296b19ad4f87034479898a9a273866b46f5a12767f2a25a9ad0d53394f92539112e44a10d4d6ab2048560a84435d166a212857abba0024c2f8b⟩
def b822:Cert (0x40000000210104000000000000000000000000,0x445045564440400000000000000000000000):=⟨k 8 20 0x15e90802263558608dc153a46f1cb532a39a01440eab0ad378c0360528ac9be4aa38fb4aa2b6cb6581566cf46c32fb750536c9575517659cd8aaaa491cd9a8e182b35ce55d5ca4a9c796290c8d629f2dcb34950d39f44d28d307b931216020c295854ecd2a3002b7c849b51d224b26a1562314d1e21c253970dc6886ae2470b36c92b59bc3caf16a795112b869723fce5073⟩
def b823:Cert (0x40000000200104000000000000000000000000,0x445045574440400000000000000000000000):=⟨k 8 19 0x13b4e9653963d1aab211a255436ac7341c601a46808d1b6e6c09af40307abd606e6d58a9b78e6aa2caae475946808fd5a91cf54d8a2abb27eaf557c2d5c70e9b668855e8024daae8a39d97d5aa6e90b07ab52a7641525589289442db61d1400c338289b9b5e497a5001a8e96c6e4568991e8850105429121b37cd914755c33b6eb7038f9b25948a2f56cbabaad50a7c5d670fb049104340c3d7684053c70828c0428d54280334b00a082af7680b61550df2a7aae06896efdc9a71f1ca3da806e08147c56f98a51bede2a65145526cb0a6199af142ced8135401e82c22b08e61415457ae2b3663b6ca968d19059d57c3⟩
def b824:Cert (0x4000000010200104000000000000000000000000,0x40444044464440400000000000000000000000):=⟨k 8 14 0x1aaeb22ab6b261edc293e1305dae02b72b350174234693440c9a7ea632f565572319b844acb357b97eb8c4127726e62cdb207b08117a9043d5c380166eacaf523c2d86ed644d56b9e8d5235585b8d2866e530d4af6b3a6fb5a6d5edcee0562de8b17a227cb17866e9b945fa4e9c0226d70983e38122248e8bd61644d1c23a6bcecb41a899e0683426c5700055596835c892440024b2e7985bab9190735582e4034a1674b8048e741a94ccc6bacd5097aa1739018f7050da24037a2272b75b8d302503dad4b⟩
def b825:Cert (0x4000000001200104000000000000000000000000,0x40444054464440400000000000000000000000):=⟨k 7 13 0x8871162ba4c8f08322af53962f861c11a3eb6a022bc1e2f5f1d1c18bd7d5b976a005917e1f17af2b11b877ad2fd5c688161deab3d5a968bd51c698833c038bc66151812f4bd5c7d9703c56310643988f110b344b1af51185a9703⟩
def b826:Cert (0x4000001000200104000000000000000000000000,0x40444055464440400000000000000000000000):=⟨k 8 15 0x3c80ba1bd2b946f91e972b377272d96e913f0b75a5a3e4635caba8d765be2eb2355922eb247a8d55eb0516135e8e9ea91596b27a58674fcc851d57cb47906a1330b8beac522b43803a238dada6401f960eeda27b7a3e5a3442ada825ca5c810165aa89353ecb90ab4add599b4636898d7cbcb44c56b0fab8403a801afd44bb2dc0cf6b51133c0e7e920d491b31c18da2e2346b3389fa44fa2ee247b5ca778cc2adb2672ab2c56b31c150d6735b367c8e0152562b4c38afceba5ced6062ca47e59a42be1ea3ab42769abc6fb50a1cb9007f90aaaf0679abcc9e2178510894869684d96ede556434f5f2fd582a39fa4e445a439573da9da5c86be2d16fd3a7ebc5596ea3c1cb304acb6625344da9a2dabfa2d31d10aba48ed51ed6ea94e41ae07c3⟩
def b827:Cert (0x4000000000200104000000000000000000000000,0x40445055464440400000000000000000000000):=⟨k 7 13 0xcde206060a0461cb1159c1020baca17d30abf178bcac148b065256973913b90cdcae06d7cb2b03327009b0293c372e920a0207c04659cac39cac138f4e97eb8595955254231b9a672b4acb61b64e36b05dac22a6a712a88d8b49c7e403128c2cac39a13⟩
def b828:Cert (0x4000000210104000000000000000000000000,0x4040444044464440400000000000000000000000):=⟨k 7 13 0x1e64e4c3db01b95ce55b804526165981db6464c8ad180b640573da198ac2bd76dd385d9784fdb848beb9846cd10bd1208959b4322f11a01516e90acd5ca0091b098638afb2e4b48af505982a3ca2c1625b8449812f2cf203c2d4bfdbab8c00820573a4a9400185873⟩
def b829:Cert (0x4001000200104000000000000000000000000,0x4040444044474440400000000000000000000000):=⟨k 8 12 0x837d4e680c1a361eb8ae54ab03d38d01f575923e88f26c43c03a50f7af86a3a50a61d168d00e2fa5c3bd0051a93a5c6e440a09a17c8da6a499bf443a90f012520b3f53671584db21142c33a4264a50035ed3a58afa2270d48a3aac92491240158edaac936324853248298627db62b21a0cc1588737b99b3c68bb2b1300348cc94d68eee6166618af30cba2d4703aca235ed7abc54018caa20d38dc00046e3403103825c0e560ef46bd4e5c08482403950bd56060306a4f0b⟩
def b830:Cert (0x4000000300104000000000000000000000000,0x4040445044474440400000000000000000000000):=⟨k 6 14 0x958c9135255ffddf20d568911a0dabe13e35187d2b12a0795c1226a949a8ee6ead961c0489b819a647a4581e5715be4d90d76f220ccc2a1cd366dc81a26ab86afaefff38c988adcb⟩
def b831:Cert (0x4000010200104000000000000000000000000,0x4040445044574440400000000000000000000000):=⟨k 8 13 0x26da2214c4e4254e08091124556e90a8e3d576149d3c489fed8074227d36aae61941611255c6885b029e244c16a00390b1880b662cd17e0105bd5715a6da280744da74aec44ee6ea45ce8bcdd728092312a40dabd6031ee74a0265456dce928b409f50ce4407da44eab518a405b7759195dcb65a6e145c794952285ab021558b3852a801d53559d3149977da15f06f4d4135884386a3301c07db1502abb2cd72928801ca84a43d7715361839c855644f0b⟩
def b832:Cert (0x4000000200104000000000000000000000000,0x4040445054574440400000000000000000000000):=⟨k 8 16 0xedc3e39fcd536577d5eac36c73518ed160730f49a65eb2351d56f9360776e52daae196515d2429b0d61b15851d22caa8becbe18cd6eec34cbf4c506d51873558a6e05381d6701095aaf10e1656f1249a04fe9d5f5cf54c8e89cabd4759c094e5e7f1313544139b0d91d90711915a2c5f5434e374d508d20e0d2b7a502e5e5385e789b3c729c277aad472a877521638ae0633797c8822941cf9400d38e0785913⟩
def b833:Cert (0x1000200104000000000000000000000000,0x4044444044464440400000000000000000000000):=⟨k 8 15 0xf6801a3260365129108334040f8996c0c498458d17c5db6cf685715720b314b506881b02888b3fda4ce898a4e6d81a40ce68a49805e0ed6c3d6292a0911393c9c5d169b49807b57aea8e9c578bea84c0cb556e0cab4aac897459aa512dd097d92afb2b4940312513e56241d134b7c829a1375526c375a2401aa4fad1974002964dd69d3c2fd29b6b3828b8ae76d379da447416755fa6890982d0d32c86bd1100c2e06a3⟩
def b834:Cert (0x1200104000000000000000000000000,0x4044445044464440400000000000000000000000):=⟨k 7 13 0x4e4592726012b2c404b6d86688399cd8eff95a1023409d575ce576bf127274e004c66810308510b2466b5388081d28839d6701338aef6d3288586b4e89c8ac46c8aad46097211b14a046ab5c0270334fedb6c5588ae5ed91a93⟩
def b835:Cert (0x300104000000000000000000000000,0x4044445045464440400000000000000000000000):=⟨k 6 9 0x14932aef8b0e9ea228874b2dd74a01d1b9d26bb0cd166eb84c15cf65eab73527fb4cec288221c3e066b7a82ca28add748e9873⟩
def b836:Cert (0x10200104000000000000000000000000,0x4044445045564440400000000000000000000000):=⟨k 8 12 0x1d55987c3206b72f4fa62a8b1cc07db858d38aed956eaeabc2ad538795e0d9008e435853c2633483530739cd91fac0748532adb9bab912b9c4390d6db7c9ce204986175c46a986115674ff6dd635926acaae49811a35404c7964c6c1c7e960e7661560a8289d3858cd51b97fb66b8e50306e755231660a2dc725420e9db7dd42b9d0595db4dad404115cc32e70c956c04815d96d1674c2ecb⟩
def b837:Cert (0x200104000000000000000000000000,0x4044445055564440400000000000000000000000):=⟨k 8 17 0x2af4026b9adfda6cce985a6d9ae9b4d985d569363988daed85c5ce438dce1ccd20b370ad9967639559d719a490390aa3a7891a10223a2336a61ae56cc59fed0e09470d9a2d90d0e486d5838a8ba5b542dcd9c38ad86e1186e16e98a04450018587381c2d3a7046cf3a48e115dcd6e708a81f105309a34f5ea8dce8f9e06ce2bf4806a7a8e6f9321cc70e9873848aaf56bb0e686130e40d47e9ae5760cc1ebbb73e164abc55dfae3e518a76e7fb70acb91aaca80c2c39a13⟩
def b838:Cert (0x400000210100050000000000000000000000,0x44044464444400000000000000000000000):=⟨k 6 10 0x39ca710810870b8a502635c2042ac15b9c790b5fa95296d3418c76ae49ca6014b582b4359e66843b2e33f96ae54b4c3b6533⟩
def b839:Cert (0x400000210100040040000000000000000000,0x44044464444410000000000000000000000):=⟨k 7 15 0x313ec9a30d9ac2753c6399b3f2b4541a85a4302411b9ea0ce99c3e48f1c9686bc82bd4ea6b91a0dc8728d4130a6e723bcb7012dde468ce16830a811adc42d21864098329b30ac2d4998d3e150d1a4c8b59a419858a8a9f32bb54190d4b⟩
def b840:Cert (0x400000210100040000000000000000000000,0x44044464444410040000000000000000000):=⟨k 8 18 0xd92a107da6c0ac241c2c51df0f02fd5c765c08f33a583248900373d2414b520170b8d241e1375ab4e4c43cd2ba156184d7124f24049c1d76dd68d791d4d609d2520930998d3035a4a4c22d3732aea60cfe66151de3782cc4af21a2a52c32dc52cac923ce52af0f991e2520f4b826ebeae5824788cc6b8cac152d974b850115899a42d6afe0c9b822d6be1acd5a6ce284e306eb400b62d86a918dd485a8d785358af93506848b5958ab7785a0c8a81d90c8eb5c95629c3d879932364d1728cfb6992301982681a9f32a148f36618d9a7a443f52a3a826b95a2a7191604ed42816cf7db3424db53655ad29a0515673d4910ded42ac1f4d86c70a8eb3cf88ac0092a22cd2a79d654df6828f3f2323809a55e16fb699c53⟩
def b841:Cert (0x400001200110040000000000000000000000,0x44044474444400000000000000000000000):=⟨k 6 15 0xb102d6182d22c33608981538ca9397de643421a6b9465b54033221cb071c960b4ab05cce560e328322502a008b2981501321b6732046045f6468a3c2d66902a7023⟩
def b842:Cert (0x402001200100040000000000000000000000,0x44044474454400000000000000000000000):=⟨k 6 14 0x11508268f3c48b7c40f6a789421ae1400d61663c4d6e602cc28226d126163203c2a59a548581305abe11f30c8b70ce164004a67f0d6e3⟩
def b843:Cert (0x400101200100040000000000000000000000,0x46044474454400000000000000000000000):=⟨k 6 18 0xc6c6e708695bac3830034005956a4589249091aa12d946955149cd4ca6782543ab52f93c33262f16469b24fc216996744e5579923950b252614fe1236b8ac1983⟩
def b844:Cert (0x420001200100040000000000000000000000,0x46144474454400000000000000000000000):=⟨k 5 8 0x1e9164902d416193553a45e44343262eb69d74044606b⟩
def b845:Cert (0x400001200100040000000000000000000000,0x66144474454400000000000000000000000):=⟨k 9 20 0xaa081be5bca2491120c0a5a2d959e7c319a02c10c2cbc288a48cb15322149651d30da94ac5268b0f15484b3648581b4878384a9315b5b8c9d259559e1fd34aaccc9fa99308cbcad2b1515086b167248a861e4bc5c2c4bc4598525814b31829d10905562e0c4f2c98c3b96a43ccb6826583c3f4f9211d349a6159839295a9371ac0c4929749324daacd88d242abcad99c250b0250ab97a9cac739465af3a5725245b4b40b061001c65c887054b288b3ce118ca5202cc9c2d16ed42a49214ac24199582a5c574a04440c6592f32436a5b3c1ccd16e5402948118b045a8349d36521d57292250800ab90376b92c2527239c91f0f39c39511f0a494b250187c90960a02065e49cb8490c2cacf98cd05fa328a5522c15a9e2508599560f4b⟩
def b846:Cert (0x400010200300040000000000000000000000,0x44045474444400000000000000000000000):=⟨k 6 11 0xfc8ad70ea7c926a331bb48b8ce9e2e702f52440527da90c6b8bf592d295603525c4c18410b89c013⟩
def b847:Cert (0x400010a00100040000000000000000000000,0x44045474644400000000000000000000000):=⟨k 6 10 0xca2440c19473e305a034a6a6a9f3b112810272a0c06299be40f30643454e0589f27043068b83a680148013c2d1280868940d4af8b1491c53f5e0e4b⟩
def b848:Cert (0x500010200100040000000000000000000000,0x44045c74644400000000000000000000000):=⟨k 7 17 0xe4b9577f08e3680d25796d490121381275b5582a95b954ec1698c209663529c496d12e1392028930213812026dcc19230d0263cd1325ad5789326002167b5c305c2e8c84d73d9b34dc3af8b⟩
def b849:Cert (0x400010200100040000000000000000000000,0x144045c74644400000000000000000000000):=⟨k 8 20 0x1513d9b8a76b5e0a70e8248821716962ae58e448c68e9712857e4249ae59871e64e9c404303ce540988320495a244b99241aa4888716a34b6ccac97e902d3689e03803331e66cabf7519c798a810924f161d6138fc6a2a8a9a031661b5b93475ca4a84b0b0264b2b83951e60de664c6a3e12addc099af107854a565d5ed71584d12008e2768c72451caf519dd78645b644b2a481378605dac970121e06478ccd171d2f8dace9c665205d4246371a56a75f1619f1424980103109c102ae16a35e2409c00f8856e10f30272b2a95c58d78418d325c0b3480958c08568217cb37b14af13666b3416b30862c654185e97ab7082cb2fcdbef832e50931231ca95366d70655c48404c798aa1f4b8128c713a5121e7b5ab3⟩
def b850:Cert (0x400100200100050000000000000000000000,0x44055474444400000000000000000000000):=⟨k 6 14 0x3164fca604521b6ab7123194e20fb36c9ed206d124675e255249cda59384899b745424243be4888cbaeda26c90dd455338720b6c83ae6b1593d4b⟩
def b851:Cert (0x400100200110040000000000000000000000,0x44055474444410000000000000000000000):=⟨k 8 14 0x3648f0558c5d07da0a54c49e58f2126138804b89ae048eff28cb04044d4d6986cfe63d69809496555fb750776912b31054d73b584e0499a7687982896697127b02af07f96245ac40cdbbcd2902e45ae2709c0ade09864898765bba94d47351e5acd5af21e713653e595744f15a6a6d1562e2eabb3acd675acd5acaf161925d74887844580f156fc592da975f9530ddebb6d7c3⟩
def b852:Cert (0x400100200180040000000000000000000000,0x44055474454410000000000000000000000):=⟨k 7 12 0x53348a774586123365017c4619669427055e2a3317cb2a52e29c2d2cfb4d9a75369b3432f14d9a71120a79512669a7299d57e9dabc8f3c53a16d1668c9a0c916df291ad4b2a79916ed4da019ad425212e95c1d79a2ad86a94d70e2b⟩
def b853:Cert (0x400100200100040000000000000000000000,0x440554744d4410000000000000000000000):=⟨k 8 15 0x17961b35b4b2191d629a0cc02f230b42474d668908b49aa53b54a29f0328490c55988c6ebccfd069ea7866445d28d00b08782475d392ba92221e4f2be94b5c996eadc9a5232e1c56c5ca4b6990d228c4d1d393028cad624a4c50b312489c015ab88ac6874d392362a29b42ce1aa7294ba49d196c5824f9a4695a62cd263d54e191d7d92af23498ce99ad6196d3263ce9803312c07793a3194e5c0a4b16a77902709c3a32126aa05143a4e19217491a1d78cc5081a296b932d8b4da75cc926fd3e18bc10b12eab⟩
def b854:Cert (0x401000200100040000000000000000000000,0x44155474444400000000000000000000000):=⟨k 9 19 0x5c950b2c692d24df3e32a784e501685d56d94a1e3316957cee4e1f0858d7292124853fa53e5c27f7132ce245d97f55b7cb2b9c9de2cba22f2c2b5f25910e4bebd26598ed274e0b58245a5b166972257269b44f66693782d60972010891ae6d32059aa8110cc6aa54473e664fd2ccf4e963cda15a3cf48f34beacd25485354a3cc81f3ec9521101ef898c46793235c01188f96641da14654c9a10aae5384424ad9c8fb2fcb2c205982cd548ecac454f6b31a3c1aff255c5783c64b111c2786b909a55c96e487c306092009fa92ce906a92af850e5e808719fa92d4703fc8f2cf9c957193079223273912d6b45a3c662d0d609c5cab212e964ee4b435dedb22a0232c1c972ba7e8dc6f449aeab233361a24123186dae372c8c5916b3af8b⟩
def b855:Cert (0x400000200100040000000000000000000000,0x45155474444400000000000000000000000):=⟨k 7 16 0x10956edb7cb93af248db55bc918999da64863e4f97667980322f2c3918832ccf2bec9811c25c92accc26d6e0da24dcb2725601724631ac11bdc7ea0b775064db6b6db2d99e425b12f16badaac1bd6bd6a77eab4dcf6b⟩
def b856:Cert (0x400001201100000400000000000000000000,0x44044464444440000000000000000000000):=⟨k 5 8 0x3a99715ac5ba950264c09e53a88dd54998d9063479e5ed5a8826641eb⟩
def b857:Cert (0x400101200100000400000000000000000000,0x44044465444440000000000000000000000):=⟨k 8 17 0x14ac1b2c3e909eb052dbe1421643c5c31c4819320842e56c6d4df26c21f40a8ed6b10a96b50bf0240563c512729212942c09eb1ac17d50f7ab144cab55e4b1125c9959842f1b184d0c90debf500f405610849e2543530351061ed63b549a9b2c20785e2c1e873f8deb8dcc252c56d3150040ce3c663f34868058942d4b55a6450191534e1ea408a98cdaf495608e1db336ecd2294c69a39b26ecd1c5b3f5bc332da6db35201f8f5f4e68d58b3⟩
def b858:Cert (0x400001200100000400000000000000000000,0x44144465444440000000000000000000000):=⟨k 8 15 0x3659b8f1c87b6c68ad4d2dc0289f95a4e25449fa7689903b14aead4da9d60e43260d27331caa1303db19dae062b5eb31b95b4e059ea9f148490fb1a44c7124d1dbc996921b7b842e95d6ed6e3c0b3751bc4ac66351be448393037b510b7ac2c4c650b702cc15e899816d91605ec206d016e3463a5daa5026667b50879e27ce9481f0c6a5d664e3cc50f602c31b978aac43c09c98aa0d9f4410f1248f728404ccf122ddb6ab36b02319f32bacb012353723cc5900cd0859e978371a2a843ceb384241e1f3f4892e6f006e3c0216767df1944742ec18c11e013d63639489304584cf164410b3e48fd44bfa49842c78a174a2cdc623⟩
def b859:Cert (0x400100200101000400000000000000000000,0x44045464444440000000000000000000000):=⟨k 7 18 0x1ee9462498021a5070032ca9195d1498dd0bc556696c3648659509722b3d22ca87e7c9121e6114a06ab1b9a17c9cac2724e9a952b86e60391ca540918fd5566963b408074b6980c42e6bac991c2d39109bb8f140900e12ab4d4001b4465216a5a225c2d9dad43e4848029355723ad2a649019d3959a4ac91d700e5b26854c920332e2b⟩
def b860:Cert (0x400100201100000400000000000000000000,0x44045464445440000000000000000000000):=⟨k 5 8 0x62fd0eb69a846c51577e0100defd4996e6468b40763⟩
def b861:Cert (0x400100200100001400000000000000000000,0x44045465445440000000000000000000000):=⟨k 7 14 0x8986482490d5b44e0f3b719c8861d71b7d80b2385b03a678c9fe46af576b6c9a80f1ac5fb3e1b4df06b57f4da7ca8e062920e0c9f4826d43304b646b6cc97eb583664bdae4629fae2af7d801b5c5784c06fb31c1bec2a00a660992fa70304909291a2f5c5622b0da87f10794ac049254384c8f6b52f66aa8a64947d305be77143570301a6b8cae715873⟩
def b862:Cert (0x400100200100000400000000000000000000,0x44045465445441000000000000000000000):=⟨k 8 15 0xe3401df5cda83c8dea48da826a938912a418df526bf5b25e549f66e887d86ac56a915327f91ab91dedda016b668d5c0f0980dfaf4c456af0bd34c6196d71a0207599242b0c1ab5187345fcfe6c0d2d614d00d0849a2496a789242f8a13c585fd66dda66d5e418c48e616c384c703380f8f5aa78b6160b3292ac1a710b44a100c865b697e9a802294ce32242da85fd3459291b1c42e46d68cd2072378b51a96f9526cdda91d280d2b0aa02471943ec45749c2d4be9b85141ccb35c91152459fa74cf543ec357092a5279952617359b3⟩
def b863:Cert (0x400010200100000400000000000000000000,0x44145464444440000000000000000000000):=⟨k 7 13 0xad9b045f2890787c052063e2ef2151563080bcc911e7d315d254b02e44d1b331a0ad4d2dc364792731b644879c392dcebb49ed245dfef74c2b9a02c59eaf0a4c06a9184e9303b3036b52e164bdcd31c8dea4562cdf22c3a9ad47c90be1263da3e3884b816f159d3⟩
def b864:Cert (0x400000300100000400000000000000000000,0x44155464444440000000000000000000000):=⟨k 8 19 0x14a008f59229201f58ab0c164bfb87354b9494aa518023a93d0565d022354dac8d6b7afd4058ce9d2c5007270c3d756284be2d6bd6944b012b1598f3374677a24d8f888916188d14e99962ae5a41522121cb28e413153cd852c3914f66a7305fcd97c38569efb074cd9d2b95a9803dd60d0ae2a10242d4bb53a2d7c9ba081a6a40609149f15c204858978b212b0fa58b3044f5c8d6b42173241ce190a5b0a513c42d692a6445297c5d250804813c6ac74953d684b570fa58b351b29836e0a1dd4703⟩
def b865:Cert (0x4401000200100000400000000000000000000,0x44155564444440000000000000000000000):=⟨k 7 15 0x129123e4a4f904c2690421da647c4e663d5ae43c22e1ca5efb064218a2c21c0788588e560bf64782391fa48f81f6599d91e796c432027c2186479f455cc0521783c4488810b39259b2440f89dc9354d14de22a999b23885c2483d210081a6d0123638859091c2879ae912442c6a33cc95a7cffa32107af1b19d3⟩
def b866:Cert (0x401000200100000400000000000000000000,0x4044155564444440000000000000000000000):=⟨k 8 17 0x16902a5c07451c560e886d94202b0d4e9429b28575c234ba02c59d266ac5278b0a8185a2469cb0732d129575c96b9052ac522525f9420279c24c7096a1042c53e442eb84b96134cf649ac564f2a4220d41e67cd547969b0c89a2f8cd133cd940a883cf868ac7cd409244997746394bdf2560e9ad7eb8de2828587441727c0a2ac19e479a4d31826b49a3ceaa1924821528d69b4c9dd723708e9722422d738424c1ae547036672a0138899a3e4914759e1ca68091b3f4f58324b8d85c04be2fd38b25a1528b3c1e970920d9b06442a51216605a6d008f9664429490f07294216f4a35ca486233ce1f2425fe9810f1a2432f8bacaa64bb129920216674e978917886b5a2188e44842162cd4723⟩
def b867:Cert (0x400000200100000400000000000000000000,0x45155564444440000000000000000000000):=⟨k 5 9 0x1bb5d456b1eb5e51f1b9ba9f00654634c1f04b⟩
def b868:Cert (0x4400000200100000000000000000000000000,0x44044464444440400000000000000000000):=⟨k 8 15 0xf50c91054177ad94068a0d520028f31cd471340055cd1c986282715e0e26e1d162032388c51c0df30186c1ccb36066e9e83315a280f038d018206a5e2a923152316604f13148e7f028f28389a0432f3304021b3427fb64e3ca08953c114bb25272b2b65997640901852ed60bc4dde185e28d49b522a91912b0923e18b0d581381b0453926c18027032268a255835225039d6a45ca91ab221d3⟩
def b869:Cert (0x400000200100000004000000000000000000,0x4044044464444440400000000000000000000):=⟨k 8 18 0x2920a45141ccd82c04cd6a20716afb0ea39356c40fb505b119fd6281ef7910b2a6813110715ae4490e44a007b9d2faba9adcdd7d48e2b8b54f1f0933d191c51c0d4b7dbc48c714b263ed81a9c869504608a15819966c4264aa79b2922cc76de51900ab098b14946a4d738704b13d6c118e09315010361aa47db03bce92930914808cd47192251070e75941c4848a6c8081a961363ba91086cd86e103921198e254c18a9170314bde822b32ca3b34a44662a92922b16604d16817d30f0d901b658b92d51a9501a1e4949c2046af10005e1021170928fa3238a381913⟩
def b870:Cert (0x400400000200100000000000000000000000000,0x4044044464444440404000000000000000000):=⟨k 8 18 0x3b2e2bbedc9ad5bab6af373a9d2701b82c99ad6a51de4d9de439b2b5009245aac674da6a37249d78ae691464578a918b3ace069aa119b54519604fa6c4d01235ca338ae0b58f229a3a44d3ae2b84b658b4da40076cd36a835b1504e398acdf7950759d08a4b8b52c46d929576953aea4dcf33c58edc3f1697f9c02c523a714d64cc06950f0d9137894b0cd95d61dac2bb6299ace9e66eb3a98c6132bb7fb647342cd36a96651980d02e753583c537c8d46a4d8695009a8e6aa9006c714b51e656af2a404c46c13366098229010cb4278340bfb11bf27c9edf09d48e2303805d498b138a388c52d470a9fc34d6a8c0999703⟩
def b871:Cert (0x40000400000200100000000000000000000000000,0x404044044464444440404000000000000000000):=⟨k 8 17 0x2e2578f71238268d7a5bcd5f224fc587ae21626d01b90978a2cc3bd6964ccf6c9f56861c86bd6c4159ae1c698919864eb35921661cd506008ad9faa1f0110b1369d38afa6c739573c113e384523064f43ba9ae2d4b752114d444c7ae44888860cd6c562871ab7ad14eba928fc953d88cda8800c94d6c549c59a832327d362a39eada6694be2c09d640190988af445b299254068309a8cc402974932c09ca910176ae1360e9913b9a2348b82631c4628e73258433b6d667c35448e09c59ad75e2c228dd4c840cb11b8a971549c3996d5834a3fd46a51f730272aa7821171133d4dd10d2174c01111381d24288e4c65e2df6a9fdb6384cc06931ab3daa5edfa91c81a8e26c00e61358814422a08048065a13⟩
def b872:Cert (0x400000200100000000000000000000000000,0x40404044044464444440404000000000000000000):=⟨k 8 15 0x6cd217c439075392629527cc2f36e9170983ae06c97c5a96cb25c79a78909e1365b8453cd8a4f7205995220d83adb1c91d349ad7c2488ce220644dd4f823526f1092cb2677345bd91d149a1292648b2474db265a41cc099ed03d97e80291a8690619126ca6403c987cd27add64b3a03e78f1c19369040e0132268ac455259b5199b4ea09870f274353acf325f16a5d649489e94bfc8b3450e2cb074c999add5c20b3949d3526237323c32d09fa9910e202698ce92444f19c53⟩
def b873:Cert (0x4000001200100004000000000000000000000,0x444044464444400000000000000000000000):=⟨k 6 11 0x26e178201016d71ab09b5c3a6a4f902f0c3a556095295924114947d9722a0e4f71cd02a7ab7c838631cf8ba1158c09c0fb3215925db6e8da22b331b6d53e441346ab2928e9a93⟩
def b874:Cert (0x4000010200100004000000000000000000000,0x444045464444400000000000000000000000):=⟨k 8 17 0x1ca242a0a89a048aea86685e3cf9277e55ab8f92e0c69454c5ba882a4aa1c2336098ed5183600980ff6caea926ca811005042cd1914f54aa09336db8af69b0493e02c1660a5e47118ca00d9a8e931c45199b109600985345b6181f07827c1ca8431b247905b268858894667504d93c93e4108a024c01a440f346c769d8618c09a6528c2f744d9ea853ea0513568d477b61805cab9af12400f004f8209c42945489538c190514e52242ab015f1240c9600604cd519ad8a0413b2cf35df80a983c7be36cd6b1e8cd70209aa42815790a01f641447d50351a97795562e86644250f3cc884a7139e53135d041d2d0a6ea64b180d162a0559d3⟩
def b875:Cert (0x4000000210100004000000000000000000000,0x444055464444400000000000000000000000):=⟨k 8 14 0x256cbe152b0565a64398a60f9adb873609a214dc93e880c34cb0e4d1d64bd441c032b32561d7c829d24290714c323c1383838202bda14ce6a0f19d584d669cd60f505a254c1c240bd50083adae37797ba7f07079f10c729826638f23135c1352e93a78189b2da6c52d7cd5a81b0d9a9190d6235cb56585384c54d050d9ba428c1e90157259e64364b52c533c1e2248f3a6054ccbc50a40adbe4a5e666b318edccc105332b1813⟩
def b876:Cert (0x4001000200100004000000000000000000000,0x444055474444400000000000000000000000):=⟨k 8 17 0x22e81210d8a052399cd51b1eaac7c53d71340f2240045003e9aa28b172ebc2a05300e3626c5009d462e2bc19d016c111da6997024b0c401d5d6649a824b014359e7195df0860f84901d5e0db36115f9a2c5774d9b0036cc13102b1188dea02f690164ae4130a12eab1c88ba6489141e48b8e3662b62d26d571340f4db62a8e9a84024030c804546f5a214121209cc8f9b358f72eaf067582f81a390f8240256546a89947c9e600d4681344e6801536cfd050c8009f630272aab4331bab1fd7baf124854abd35e5e5510f86154ca06c8faa87137a8f8758340009783457a124576c8d68ac789289926e844a0800f72c0d738057e0f721e0c4703⟩
def b877:Cert (0x4000000200100004000000000000000000000,0x445055474444400000000000000000000000):=⟨k 8 19 0x7ac968f3aab4df1a362d54a86a60f994dcf064b8189ab8db226b4f55aa552e4fc2a053ba0cdb1a03e6a5c1f2c656030ca8126a30401992d6be8a8497414149cd9a5acd448aa4b81ce4390c1532e2f1daa0c8e8d5de6d82ddb345d2d366d5eac0e9d569b74e8c50d42a80e98a853323acd6ba4ea6946b99ac25cdda6dc0a665032a77911b1ceae96d11b03888d491d3aae17212626aef28dea919a16f6cc566fd1a28d5674da8e68e5b999675eae1236d1f7b5473590da20d02e0c005361a65872073cf16ca2f8e75f0cb4e8b7323aea926d94d6b90a6e99abda1de6b930cc237351b0d0db84da614cd265c0cc6f980896a3a0666e68b5454726b16068913cabc91ca2ed9fab14ab1356291278ba40fb99b255269b18b011502abb1813⟩
def b878:Cert (0x4000000210100000000000000000000000000,0x444044464444404000000000000000000000):=⟨k 8 16 0x52db4997a05505948c95c29365000c69b60cb02633499c2e1c96986d9513867b6cb6894651e0982b045f9013f5bc14bcce1334adea404d82a296c58a4f967a90987b54b31d2dd00b6c150cb804c05bc1b9a91d7159a9de19a0e390b454593bd69b9a27018c620e3a964b99704cf09d739489ebb4ad96dc61b652371eb01bb9d68b4424b0d88d4eb0260d6df291b8d60690acc0f3b51bc52433495362d4b827a35589520987499449d64dd526a4891e008a26765b5c932522731e4a5c13c20e558604fc910550544ee6d96f314a9340e4c40e19b2601500a1eae852433cb449d604e6b⟩
def b879:Cert (0x44000000200100000000000000000000000000,0x444044474444404000000000000000000000):=⟨k 8 16 0x7afad5719b213a4dba3e08410e0ceb89baa21470352fb23c13ead561f0c69930820008ca51d2948c1d96f5628f9bc09b3cb0844bbc3e63c11da4f924fd55bfd2082f92346351b280813952dc80e2b81b0555a737db6cfa7ac109d48eaab3a6a4e9235ab8700dc34c9c0556a4e9321bba4d9155e8c075d26d3b6db89b55a23c517da08a5ae4c373e21ad86e40cd866c3709c0c09bad2581933⟩
def b880:Cert (0x400004000010200100000000000000000000000000,0x40444044474444404000000000000000000000):=⟨k 7 15 0xd54ce8b4d91132dcd49926c900b1401501151c806ced315234769b75ec9d6959521b9912533c1a18107c52d4769d2276445d29765bd5a4dd02c57403476d8c969bb6eaf089d27a845d296dce1da489f5ed2cc519d3⟩
def b881:Cert (0x4000010200100000000000000000000000000,0x400040444044474444404000000000000000000000):=⟨k 8 20 0x1aa230e135c10018222ca32e0c70d7274eab0706adc65e1d08dd64607582c46660f116db8a629aef99e084424752d3998d70854492cae562f335d8c7c314cac73455003ad1d06caef98c09c573b7019054c82ccc3ac89fda28f04ee244937db57e3a305b6db162b305620da7c31855905855e57ab00206468ebf5622afd5c679918ab12b1c48cacf2c521c655b6f46813036b9dee340c0eabd5b7540efcab4b8fd786091e8c550f26383675db69b19ee6fb539559d3759044d1274222f33da34754abacf915ed27c025560b4ef8ca338ad13822aaa46dcd149b3cf56f90f3d6020b4ded2c9d583c5c78233e296a3⟩
def b882:Cert (0x4000100200100000000000000000000000000,0x40444054474444404000000000000000000000):=⟨k 8 14 0x40020336dcdb8db4349001a96c5c5fd5e37484a7aa419a34c9b3048b0412c5b0f1e24800f86c34b3a22ba4f032a4e8fc7fb609496e665a00675c64e92460ea2689ceb369d456c5aac6de07504c4baae11489e2bccd5136d56552cc457d5b2644145f0cc5221c98c9e18e1c4d3af07737e8c44630d5221833699b74576d73a2a854f8e452e12a7936f53624f623afa704fd6eba6c514a29391c6264be007d3dca29ce38497245643b9adc52caea467e34198cd3ad4703⟩
def b883:Cert (0x4010000200100000000000000000000000000,0x40444154474444404000000000000000000000):=⟨k 7 15 0x4604a8050649caad335569b19b01b9bed32e018a02a4cb2bd77823ea0498e267c4103057309a030238389c381cfca723170209ead4101ca322b01062304b33cb8bb92081d58af1780e47cd46a5aad870ec555a22a6454f168819fcd1b72ab5619fc8e75ce46c8d467d34e7a99ec4732db55a8d33b4ca3e29373546faae099d3⟩
def b884:Cert (0x4000000300100000000000000000000000000,0x40454154474444404000000000000000000000):=⟨k 7 13 0x9924803a413224e0df7b44f7b40b2c96618c2099169c12eafb5221be36f012eaffe799061bf012c122565288fc0d757a8e1309519127219265ee460070b965290d799ca721064e2b05009ecbc730832ba4896546546c04703⟩
def b885:Cert (0x4000000200100000000000000000000000000,0x40454154574444404000000000000000000000):=⟨k 8 17 0x33578a76dac7e0128ac26c5f0cda6997d5e11584d42f212fd5896beae97cb2a55896b715ccb2e7e5388272b94b454e2b809f04b296bb2e351965b824e209c0d13206609c714605595551ad16a9d8b8e68992d9f5699a2e65dc68d6e92491783248d5ab93823912789442382c509c60c56cb62d1482d384272390248151cbcaa7699213fbca63d16b845accf28c60f871596d8c98e1fac658b0c9904801975729e1c1387047213183098371bebed2298265f070e5237e8d62e09d2d8e1d3ae61943cc9ebc4fe8339591147559262f84a0c54f8458807111a0048b8271930806bc83e0851c0d4b⟩
def b886:Cert (0x300100000000000000000000000000,0x4444044464444400000000000000000000000):=⟨k 8 15 0x66d80394a82c36f1e594a81ad6595080b3c5f2c0f2be5d2c73a9fa0242cb3046e6124d224134d44578c1281c80609e3993f55a92f041492b051c2a84024e0b61bc381b8da055c4855e507c90522483d00141325227005c342675c26160b85419861bc7f88ae19280dcf94a1733ab1978f23cac1a4e12802fc264c40e137489618224fc627c017c5804adb3c7a03236d92600eb5263932257506d553267592c17448a2bc28f95c8c71684d4b⟩
def b887:Cert (0x10010200100000000000000000000000000,0x4444044564444400000000000000000000000):=⟨k 7 16 0x4244880060de366e9b38e0c0551f3a7eb66798d3148906b04963340b19b4f99317e3342d931cf391310495434010ac604fd7c9b689711f24abca0b4cc9381a95c0d6ef0367855e0c66cd38b91a28301f715924f301a8302548eeb4b01a8525a4890180f9af3eca101705a5582dd1b33⟩
def b888:Cert (0x10200100004000000000000000000000,0x4454044564444400000000000000000000000):=⟨k 7 14 0xa8112e009a0580c72c00b0bc9c454ec544226402c79da893648f04905dac1156ab55283ca09cbb5d07c11a9327499995bed22f002048d4629cc80ce9c340540a0b462ac2c010f385127894603144301b2d0055813⟩
def b889:Cert (0x10200100000000000000000000000000,0x4454044564444404000000000000000000000):=⟨k 9 16 0xb74a4728d492909384e8c192361d3494b86cb579c7f0c48136ae2a05d599578ab72be96c49f9599981ac53f59525926e5264314042572c8f569f0f388c9c3948865b040c7400b9f006c8fcb1573f29492b9406f972392f97c9a88a04d41e72766264c813700f33182d12635a6440160e09c074b8b1db17d50132ae8b152cb579225021ae4eacba44803e695b2d5649254264795a2b250e6c1a31af0784a7cc46a55ccd297a96508154bd4840f3ec80ff27c127290075f880b0253640a527cc46558299313d464c6724db479a5f0f13e5c70468800cd23cc6699c49c900d066203a502015595604ecb09be088058851a78c1db15a28a8c0b01f3448b0697ca5594ccc52cdf0e335470a02a80b9190d36f44a3ce3b62b014a046caac098b3⟩
def b890:Cert (0x100200100010000000000000000000000,0x4444054564444400000000000000000000000):=⟨k 7 14 0x4e40437a242d52e1ba8cd318d739a1da46f2acd4ab3315e0cb2a50111259ea583eae40cd1bda988f2cba22cad6334ab119251bc52cd9a7440bf54455a13c0ec2da4da6f85a7646dcea8eb⟩
def b891:Cert (0x100210100000000000000000000000000,0x4444054564444410000000000000000000000):=⟨k 8 14 0xac9a2e115718f2c01332cb34c9e94466931967aa42af9767d11b8da9ea88a0e109d7c908c6358a8918353e996cbc70fe08a8b2af66ecd8ad19a639421215525b9c8ed224607c1a331c5881f4dfe32fd4d3aaa28e52c57a334c1379a7c4d700563beef54f3c670f568ab8d0afbafb6cb645aaa09f9632974f15d96758a58f60038d3a34f572375f2903c2a8ab2c36a970b7f81b639d14568f0b⟩
def b892:Cert (0x100200100000000000000000000000000,0x4444054574444410000000000000000000000):=⟨k 8 15 0x2cd03c38349aa520d4c00c6b49aa565999035ce54a460e2b59a071ac09353837c570ce146ff501e227a2c1ce6168b3a582366c7fa80f326c165160e2be1a3c93aedce920346c37470df6cd7f391001af54f935c4165d7ce45a3fa7833ac36e284e047238f0c2da75c8da28e5c691b0cce98bccc804c15174db449cbe7c33a1aeab05abf951169d4c2915241f3060154039c6680318d6096a53311a5aa2c465993db235d0db374379a4808e81571b7c96a88ea54606b6c802aa1a2891862c30623c2d5369700351c0aa2b54f97535c5b6146d51929f3c5d288adb9aa893b9a249ffa4d7a1a3400448ce88dbbdc4e66b62bd1c8da1accea7559d703⟩
def b893:Cert (0x210100000000000000000000000000,0x4444154564444400000000000000000000000):=⟨k 7 14 0xa694c02e58d74a22533c72f0bc8aa0b31ad5c068971aef6e179580df3c5787444ad2fb20378596cc34a1391a67f21395138e95998d6698551e16a5f644bfe747f901bac1e200873703443ac082fa98e4abcb07ac9311278746eb035251b0d2a35bb4f47ad9700f2e725d2d98a5c13a59e6536d0a71e8db27241a5f0ceb⟩
def b894:Cert (0x200100000000000000000000000000,0x4444154574444400000000000000000000000):=⟨k 8 13 0xdb0a7ccc6cf18be4b11920b64b72d3c3759e5d316b582447c96a25391995b7038c66b716b1af570fab806bf511a2936abfcad59317e9a28aaab2c1aa993eae26808ca8ccbdac12862dd44669ea11833ac57d224c784dff59e083a4104c36e1524eb10a381eacf395c998db5c6358e46fa0c5824be55ae12b5d5d2b9381bc46eb3c1a2375f5083af8b45b539ca72e5d5e50add6968940e427ba158aca1672463a4fab1193ab9cdd6b5f0d4b⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 118 (s 95 (s 96 (s 82 b0.down (s 79 b1.down (s 70 b2.down (s 85 b3.down b4.down)))) (s 126 (s 92 b5.down (s 85 b6.down (s 78 b7.down (s 94 b8.down (s 88 b9.down b10.down))))) (s 121 (s 84 (s 80 b11.down (s 136 b12.down (s 129 b13.down b14.down))) (s 78 b15.down (s 114 b16.down b17.down))) (s 101 (s 127 b18.down (s 129 b19.down b20.down)) (s 136 (s 114 b21.down (s 78 b22.down (s 84 b23.down b24.down))) (s 131 (s 66 (s 150 b25.down b26.down) (s 76 b27.down (s 81 b28.down (s 61 b29.down b30.down)))) (s 81 (s 151 b31.down b32.down) (s 76 (s 151 b33.down b34.down) b35.down)))))))) (s 131 (s 85 (s 137 b36.down (s 109 b37.down (s 81 b38.down b39.down))) (s 99 b40.down (s 87 (s 137 b41.down (s 81 b42.down (s 88 b43.down (s 123 b44.down (s 74 b45.down (s 165 b46.down b47.down)))))) (s 107 b48.down (s 93 (s 79 b49.down (s 127 b50.down b51.down)) (s 101 (s 75 b52.down b53.down) (s 89 (s 123 b54.down (s 75 b55.down (s 71 b56.down b57.down))) (s 97 (s 79 b58.down b59.down) b60.down)))))))) (s 101 (s 127 (s 88 b61.down (s 123 b62.down (s 74 b63.down (s 144 b64.down b65.down)))) (s 115 (s 120 b66.down (s 138 b67.down b68.down)) (s 99 b69.down (s 123 b70.down (s 87 b71.down (s 83 b72.down (s 103 b73.down b74.down))))))) (s 137 (s 103 (s 96 b75.down (s 92 b76.down b77.down)) (s 87 (s 139 b78.down (s 123 b79.down (s 115 b80.down b81.down))) (s 93 b82.down (s 96 b83.down (s 83 b84.down (s 123 b85.down (s 79 b86.down b87.down))))))) (s 125 (s 81 b88.down (s 96 b89.down (s 126 (s 103 b90.down b91.down) (s 106 b92.down (s 136 b93.down (s 141 b94.down b95.down)))))) (s 107 (s 126 (s 140 b96.down b97.down) (s 128 b98.down (s 121 b99.down (s 133 (s 151 b100.down b101.down) (s 136 b102.down b103.down))))) (s 89 (s 123 (s 136 b104.down (s 126 b105.down (s 138 b106.down (s 133 b107.down b108.down)))) (s 127 (s 88 b109.down (s 67 b110.down b111.down)) (s 99 b112.down (s 115 (s 151 b113.down (s 81 b114.down b115.down)) (s 151 b116.down (s 139 b117.down (s 135 b118.down b119.down))))))) (s 143 (s 99 (s 85 b120.down (s 88 b121.down (s 83 b122.down b123.down))) (s 87 (s 83 b124.down (s 77 b125.down b126.down)) (s 103 b127.down (s 97 (s 71 b128.down b129.down) (s 109 b130.down b131.down))))) (s 149 (s 99 b132.down (s 105 b133.down (s 97 b134.down (s 93 b135.down b136.down)))) (s 155 (s 83 b137.down (s 77 b138.down (s 71 (s 103 b139.down (s 99 b140.down b141.down)) b142.down))) (s 161 (s 83 b143.down (s 71 b144.down b145.down)) (s 83 (s 173 b146.down b147.down) b148.down)))))))))))) (s 126 (s 88 (s 140 (s 142 b149.down (s 124 b150.down (s 136 b151.down (s 139 b152.down (s 127 b153.down b154.down))))) (s 124 (s 150 b155.down (s 134 b156.down (s 152 b157.down b158.down))) (s 80 (s 132 b159.down (s 116 b160.down (s 100 b161.down (s 156 b162.down b163.down)))) (s 100 (s 142 b164.down (s 136 b165.down (s 138 b166.down (s 144 b167.down (s 156 b168.down b169.down))))) (s 110 b170.down (s 90 (s 116 b171.down (s 132 b172.down (s 156 b173.down b174.down))) (s 70 (s 66 b175.down (s 58 b176.down b177.down)) (s 150 (s 105 b178.down (s 95 b179.down b180.down)) (s 105 (s 160 b181.down b182.down) (s 95 (s 160 b183.down b184.down) (s 125 b185.down (s 85 b186.down b187.down)))))))))))) (s 94 (s 128 (s 92 b188.down b189.down) (s 138 (s 92 b190.down (s 100 b191.down (s 156 b192.down (s 124 b193.down b194.down)))) (s 98 (s 127 b195.down (s 142 b196.down (s 124 b197.down b198.down))) (s 123 (s 146 b199.down (s 156 b200.down (s 134 b201.down b202.down))) (s 133 (s 95 b203.down b204.down) (s 103 (s 125 b205.down (s 120 b206.down (s 90 b207.down b208.down))) (s 93 (s 127 b209.down (s 131 b210.down b211.down)) (s 143 (s 68 b212.down (s 83 b213.down b214.down)) b215.down)))))))) (s 98 (s 124 (s 76 b216.down (s 85 b217.down b218.down)) (s 106 (s 85 b219.down (s 89 b220.down b221.down)) (s 100 (s 142 b222.down (s 133 b223.down (s 127 b224.down (s 139 b225.down b226.down)))) (s 76 b227.down b228.down)))) (s 106 (s 138 (s 92 b229.down (s 90 b230.down b231.down)) (s 103 (s 90 b232.down b233.down) (s 123 (s 90 b234.down b235.down) (s 133 b236.down (s 83 (s 158 b237.down b238.down) (s 93 (s 127 b239.down b240.down) (s 143 b241.down b242.down))))))) (s 124 (s 90 (s 85 b243.down (s 103 b244.down (s 100 b245.down b246.down))) (s 74 b247.down (s 66 b248.down (s 70 b249.down (s 86 b250.down (s 138 b251.down b252.down)))))) (s 100 (s 90 (s 142 b253.down (s 133 b254.down (s 127 b255.down (s 136 b256.down (s 121 b257.down b258.down))))) (s 86 (s 138 b259.down (s 58 b260.down (s 146 b261.down (s 66 b262.down b263.down)))) (s 78 (s 92 b264.down (s 85 b265.down (s 84 b266.down (s 87 (s 138 b267.down (s 120 b268.down (s 129 b269.down b270.down))) b271.down)))) (s 70 b272.down (s 92 b273.down (s 66 (s 80 b274.down b275.down) (s 62 b276.down b277.down))))))) (s 112 (s 90 (s 85 b278.down (s 92 b279.down (s 78 b280.down b281.down))) (s 95 b282.down (s 92 b283.down (s 74 b284.down (s 86 b285.down (s 85 b286.down b287.down)))))) (s 142 (s 97 (s 138 b288.down (s 128 b289.down b290.down)) (s 109 b291.down (s 103 (s 90 b292.down (s 86 b293.down b294.down)) b295.down))) (s 136 (s 97 (s 138 b296.down b297.down) (s 103 (s 95 b298.down b299.down) (s 109 b300.down b301.down))) (s 76 (s 121 b302.down (s 127 b303.down (s 109 b304.down b305.down))) (s 70 (s 160 b306.down b307.down) b308.down))))))))))) (s 94 (s 138 (s 106 (s 120 b309.down (s 80 b310.down (s 90 b311.down (s 110 b312.down b313.down)))) (s 136 (s 78 b314.down (s 85 b315.down (s 92 b316.down (s 127 b317.down b318.down)))) (s 86 (s 124 b319.down (s 132 b320.down b321.down)) (s 76 (s 80 b322.down (s 120 b323.down (s 110 b324.down b325.down))) (s 101 (s 92 b326.down b327.down) (s 81 (s 146 b328.down (s 156 b329.down (s 141 b330.down (s 131 b331.down b332.down)))) (s 111 (s 66 b333.down (s 56 b334.down (s 146 b335.down (s 46 b336.down b337.down)))) (s 131 (s 66 b338.down b339.down) b340.down)))))))) (s 120 (s 134 (s 98 b341.down (s 131 b342.down (s 133 b343.down (s 139 b344.down b345.down)))) (s 142 (s 128 b346.down (s 108 b347.down (s 133 b348.down (s 137 b349.down (s 83 b350.down b351.down))))) (s 150 (s 128 b352.down (s 131 b353.down b354.down)) (s 124 b355.down (s 128 b356.down (s 132 b357.down (s 154 b358.down b359.down))))))) (s 128 (s 90 (s 134 b360.down (s 127 b361.down b362.down)) (s 96 b363.down (s 78 (s 132 b364.down (s 122 b365.down b366.down)) (s 66 (s 150 b367.down b368.down) (s 132 b369.down (s 108 b370.down b371.down)))))) (s 122 (s 90 (s 148 b372.down b373.down) (s 96 b374.down (s 78 (s 132 b375.down (s 144 b376.down b377.down)) (s 72 b378.down (s 132 b379.down b380.down))))) (s 124 (s 150 (s 133 b381.down (s 134 b382.down b383.down)) (s 142 b384.down (s 134 b385.down (s 146 b386.down b387.down)))) (s 134 (s 90 (s 133 b388.down (s 105 b389.down (s 147 b390.down b391.down))) (s 96 b392.down (s 78 (s 132 b393.down (s 108 b394.down (s 116 b395.down b396.down))) (s 72 b397.down (s 108 b398.down (s 66 (s 132 b399.down b400.down) (s 132 b401.down b402.down))))))) (s 136 (s 106 b403.down (s 146 b404.down (s 110 b405.down (s 142 b406.down (s 150 b407.down b408.down))))) (s 116 (s 142 b409.down (s 132 b410.down b411.down)) (s 132 (s 106 (s 125 b412.down (s 110 b413.down (s 90 b414.down (s 70 b415.down b416.down)))) (s 98 (s 142 b417.down b418.down) (s 154 (s 146 b419.down (s 156 b420.down (s 96 b421.down b422.down))) (s 142 b423.down (s 146 (s 112 b424.down (s 133 b425.down b426.down)) (s 150 b427.down b428.down)))))) b429.down))))))))) (s 110 (s 88 (s 84 (s 134 b430.down b431.down) (s 90 (s 140 b432.down b433.down) (s 114 b434.down (s 78 b435.down (s 108 b436.down (s 60 b437.down b438.down)))))) (s 100 (s 128 b439.down (s 123 b440.down (s 133 b441.down (s 138 b442.down (s 78 b443.down b444.down))))) (s 106 (s 123 b445.down (s 93 (s 87 b446.down (s 131 b447.down b448.down)) (s 133 b449.down (s 138 b450.down (s 83 b451.down b452.down))))) (s 112 (s 138 b453.down (s 90 b454.down (s 78 b455.down b456.down))) (s 82 (s 109 b457.down (s 97 (s 81 b458.down b459.down) (s 121 b460.down (s 127 b461.down b462.down)))) (s 76 (s 109 b463.down (s 121 b464.down (s 97 b465.down b466.down))) (s 136 (s 97 b467.down (s 109 b468.down (s 85 b469.down b470.down))) (s 70 (s 109 b471.down (s 115 b472.down b473.down)) (s 142 b474.down (s 64 b475.down b476.down)))))))))) (s 134 (s 106 (s 90 (s 88 b477.down (s 123 b478.down (s 103 b479.down (s 133 b480.down b481.down)))) (s 96 b482.down (s 80 (s 84 b483.down b484.down) (s 88 (s 84 b485.down (s 66 b486.down b487.down)) (s 98 b488.down (s 84 (s 140 b489.down b490.down) (s 72 b491.down (s 82 b492.down b493.down)))))))) (s 90 (s 88 (s 101 b494.down (s 131 b495.down (s 116 b496.down (s 136 b497.down b498.down)))) (s 82 (s 103 b499.down (s 109 b500.down (s 127 b501.down (s 115 b502.down b503.down)))) (s 124 (s 85 b504.down (s 79 b505.down b506.down)) (s 116 b507.down (s 136 (s 103 b508.down (s 85 b509.down b510.down)) (s 142 (s 103 b511.down b512.down) (s 148 b513.down (s 70 b514.down b515.down)))))))) (s 98 (s 88 b516.down (s 112 b517.down (s 124 b518.down (s 82 b519.down (s 76 (s 142 b520.down (s 154 b521.down (s 166 b522.down b523.down))) (s 148 b524.down (s 142 b525.down b526.down))))))) (s 86 (s 88 (s 114 b527.down (s 82 b528.down b529.down)) (s 112 b530.down (s 82 b531.down (s 124 b532.down (s 136 b533.down (s 142 b534.down b535.down)))))) (s 82 (s 96 (s 128 b536.down (s 83 b537.down b538.down)) (s 88 (s 84 b539.down (s 78 b540.down b541.down)) (s 92 (s 120 b542.down (s 70 b543.down b544.down)) (s 101 b545.down (s 97 (s 81 b546.down b547.down) (s 99 b548.down (s 89 (s 84 b549.down b550.down) (s 83 b551.down (s 128 b552.down b553.down))))))))) (s 114 (s 88 b554.down (s 92 b555.down (s 96 b556.down (s 76 b557.down b558.down)))) (s 122 (s 96 b559.down (s 88 b560.down (s 84 b561.down (s 92 b562.down b563.down)))) (s 138 b564.down (s 146 (s 124 b565.down (s 76 b566.down b567.down)) (s 154 (s 88 b568.down (s 96 b569.down (s 136 b570.down b571.down))) (s 66 (s 112 b572.down (s 124 b573.down b574.down)) (s 58 (s 136 b575.down (s 116 b576.down b577.down)) (s 162 b578.down b579.down))))))))))))) (s 122 (s 70 (s 136 (s 144 b580.down (s 156 b581.down (s 132 b582.down b583.down))) (s 142 (s 156 b584.down b585.down) (s 144 (s 106 b586.down b587.down) (s 124 (s 156 b588.down b589.down) (s 128 b590.down (s 148 (s 133 b591.down (s 131 b592.down b593.down)) (s 160 b594.down (s 88 b595.down (s 152 b596.down (s 156 b597.down b598.down)))))))))) (s 78 (s 106 (s 80 b599.down (s 120 b600.down (s 60 b601.down b602.down))) (s 88 (s 84 b603.down (s 119 b604.down (s 133 b605.down (s 77 b606.down (s 154 b607.down b608.down))))) (s 76 (s 120 b609.down (s 60 b610.down (s 150 b611.down b612.down))) (s 124 (s 82 b613.down (s 58 b614.down b615.down)) (s 82 (s 136 b616.down b617.down) (s 64 b618.down b619.down)))))) (s 142 (s 90 (s 88 b620.down b621.down) (s 88 b622.down (s 98 b623.down (s 106 b624.down (s 100 b625.down (s 84 b626.down b627.down)))))) (s 150 (s 106 (s 88 b628.down b629.down) (s 88 b630.down (s 124 b631.down (s 76 b632.down (s 100 b633.down b634.down))))) (s 62 (s 166 (s 136 b635.down b636.down) (s 174 b637.down b638.down)) (s 54 (s 106 b639.down (s 76 b640.down (s 174 b641.down (s 166 b642.down b643.down)))) (s 46 (s 166 (s 90 b644.down b645.down) (s 90 b646.down b647.down)) b648.down))))))) (s 114 (s 142 (s 125 b649.down (s 127 (s 131 b650.down b651.down) (s 131 (s 100 b652.down b653.down) (s 129 b654.down (s 121 b655.down b656.down))))) (s 150 (s 128 b657.down (s 125 b658.down (s 129 b659.down (s 131 b660.down (s 121 b661.down b662.down))))) (s 158 (s 128 b663.down (s 132 b664.down (s 138 b665.down b666.down))) (s 166 (s 128 b667.down (s 136 (s 160 b668.down (s 145 b669.down (s 100 b670.down b671.down))) (s 138 b672.down (s 132 b673.down b674.down)))) (s 86 (s 138 b675.down (s 146 b676.down (s 128 b677.down (s 144 b678.down (s 132 b679.down b680.down))))) (s 174 (s 70 (s 128 b681.down (s 140 b682.down b683.down)) (s 62 (s 128 b684.down (s 132 b685.down (s 140 b686.down b687.down))) (s 128 b688.down (s 146 b689.down b690.down)))) (s 182 (s 138 b691.down (s 146 b692.down (s 128 b693.down (s 136 b694.down b695.down)))) (s 70 (s 146 b696.down (s 190 b697.down b698.down)) (s 138 b699.down (s 146 b700.down (s 128 b701.down (s 154 b702.down b703.down)))))))))))) (s 106 (s 136 (s 150 (s 96 b704.down (s 88 b705.down (s 148 b706.down (s 138 b707.down (s 158 b708.down b709.down))))) (s 142 b710.down (s 158 (s 144 b711.down (s 96 b712.down (s 156 b713.down b714.down))) (s 138 b715.down (s 146 b716.down (s 154 b717.down (s 86 b718.down b719.down))))))) (s 124 (s 150 (s 123 b720.down (s 133 b721.down (s 138 b722.down b723.down))) (s 158 b724.down (s 138 (s 86 b725.down b726.down) (s 146 b727.down b728.down)))) (s 132 (s 142 (s 125 b729.down (s 149 b730.down (s 131 b731.down (s 143 b732.down b733.down)))) (s 150 (s 148 b734.down (s 133 b735.down (s 143 b736.down (s 138 b737.down b738.down)))) (s 166 (s 70 b739.down (s 148 b740.down (s 125 b741.down (s 143 b742.down b743.down)))) (s 138 b744.down (s 146 (s 86 b745.down b746.down) (s 154 b747.down (s 148 b748.down b749.down))))))) (s 120 (s 133 (s 150 b750.down (s 142 b751.down b752.down)) (s 131 b753.down (s 127 b754.down (s 129 b755.down (s 125 b756.down b757.down))))) (s 138 (s 112 b758.down b759.down) (s 140 (s 112 b760.down b761.down) (s 142 b762.down b763.down))))))) (s 138 (s 86 (s 120 b764.down (s 124 (s 92 b765.down (s 82 b766.down (s 72 b767.down (s 132 b768.down (s 142 b769.down b770.down))))) (s 116 b771.down (s 132 (s 142 b772.down (s 136 b773.down b774.down)) (s 108 b775.down (s 142 b776.down (s 136 b777.down b778.down))))))) (s 98 (s 142 b779.down (s 150 b780.down (s 158 b781.down (s 78 b782.down b783.down)))) (s 90 (s 142 b784.down (s 78 (s 116 b785.down b786.down) (s 150 b787.down (s 158 b788.down (s 62 b789.down b790.down))))) (s 78 (s 116 (s 100 b791.down b792.down) (s 112 (s 136 b793.down b794.down) (s 124 (s 146 b795.down (s 136 b796.down b797.down)) (s 120 b798.down (s 128 (s 142 b799.down b800.down) b801.down))))) (s 142 b802.down (s 150 (s 120 b803.down b804.down) (s 158 b805.down (s 62 b806.down (s 166 (s 46 b807.down b808.down) b809.down))))))))) (s 98 (s 142 (s 116 b810.down (s 112 b811.down (s 124 (s 156 b812.down b813.down) (s 132 (s 100 b814.down b815.down) (s 90 b816.down (s 150 b817.down b818.down)))))) (s 150 (s 120 b819.down (s 116 b820.down (s 132 b821.down (s 112 b822.down b823.down)))) (s 158 (s 124 b824.down (s 120 b825.down (s 132 b826.down b827.down))) (s 146 (s 112 b828.down (s 132 b829.down (s 116 b830.down (s 124 b831.down b832.down)))) (s 132 b833.down (s 120 b834.down (s 116 b835.down (s 124 b836.down b837.down)))))))) (s 142 (s 90 (s 112 (s 88 b838.down (s 78 b839.down b840.down)) (s 120 (s 100 b841.down (s 133 b842.down (s 128 b843.down (s 137 b844.down b845.down)))) (s 124 (s 105 b846.down (s 119 b847.down (s 140 b848.down b849.down))) (s 128 (s 88 b850.down (s 100 b851.down (s 103 b852.down b853.down))) (s 132 b854.down b855.down))))) (s 82 (s 120 (s 108 b856.down (s 128 b857.down b858.down)) (s 128 (s 96 b859.down (s 108 b860.down (s 84 b861.down b862.down))) (s 124 b863.down (s 116 b864.down (s 132 (s 146 b865.down b866.down) b867.down))))) (s 146 b868.down (s 74 b869.down (s 154 b870.down (s 162 b871.down b872.down)))))) (s 146 (s 86 (s 120 b873.down (s 124 b874.down (s 112 b875.down (s 132 b876.down b877.down)))) (s 112 b878.down (s 150 b879.down (s 124 (s 166 b880.down b881.down) (s 128 b882.down (s 136 b883.down (s 116 b884.down b885.down))))))) (s 116 b886.down (s 124 (s 136 b887.down (s 86 b888.down b889.down)) (s 128 (s 88 b890.down (s 112 b891.down b892.down)) (s 112 b893.down b894.down))))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9.H4 :=
  OMA.AP216.finish OMA.AP216.closed_root

