import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
-- The bit-parallel checker is reused. The initial masks and search certificate solve this case.
-- Two red cells in a triple force the third blue. Fourteen blue cells in a
-- progression of length fifteen force the last cell red. After propagation
-- the tree splits a remaining cell, trying central positions first. Each
-- packed block proves its contradiction by kernel reduction. The last term
-- combines the blocks by cases on the colors of the initial split cells.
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

private lemma pow_dbl (n : Nat) : 2 ^ (434 * 2 ^ (n + 1)) = 2 ^ (434 * 2 ^ n) * 2 ^ (434 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 434 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 434 n = 434 * 2 ^ n := by
  change 434 <<< n = 434 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 434) : tiles n m < 2 ^ (434 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (434 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 434 * (2 ^ n * 2) = 434 * 2 ^ n + 434 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 434) (hj : j < 2 ^ n) (hx : x < 434) :
    Bit (tiles n m) (434 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 434 * j + x < 434 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 434 * 2 ^ n ≤ 434 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (434 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 434 * j + x - 434 * 2 ^ n = 434 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (434 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 434 → ¬ AtBit j m x

lemma low_lt_434 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 434 := by
  change (1 <<< N) - 1 < 2 ^ 434
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 434 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_434 hN) hj hhi).mp h)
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

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (434 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 434 * j + x - k = 434 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 434 * (j' + 1) + x - k = 434 * j' + (434 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (434 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (434 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 434 * j + x - k = 434 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 434 * (j' + 1) + x - k = 434 * j' + (434 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (434 + x - k) (by omega) (by omega) (by omega) hb)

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
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (434 * j + x) at hh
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
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hm2 : Masked N g m2)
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
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 216) (hmr : Masked N g r)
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
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmst : Masked N g st)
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
    (hj : j < 2 ^ g) (hd : d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let p2 := gatherAcc (make15 2 u b) 15 0
  let p3 := gatherAcc (make15 3 u b) 15 0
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
    have h1 : tiles n 1 < 2 ^ (434 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (434 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (434 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (434 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (434 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (434 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (434 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (434 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (434 * 2 ^ n)) * 2 ^ (434 * 2 ^ n) := by
  set S := 434 * 2 ^ n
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 434) (hx : x < 2 ^ (434 * 2 ^ g))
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
    set S := 434 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (434 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 434 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (434 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 434 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 434 * j := Nat.mul_le_mul_left 434 (by omega)
      have hle : S ≤ 434 * j + y := by omega
      have hle2 : S ≤ 434 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 434 * j + y - S = 434 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 434 * j + z - S = 434 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (434 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 434 * 2 ^ n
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
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (434 * j + x) ↔ Bit h (434 * j))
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
    set S := 434 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (434 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (434 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 434 * 2 ^ n - 434 * 2 ^ n = i by omega] using hb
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
    · have hltS : 434 * j + x < S := by omega
      have h0ltS : 434 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (434 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (434 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (434 * j) ↔ Bit h1 (434 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 434 * j := Nat.mul_le_mul_left 434 (by omega)
      have hleS : S ≤ 434 * j + x := by omega
      have h0leS : S ≤ 434 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (434 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (434 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (434 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 434 * j + x - S = 434 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (434 * j) ↔ Bit h2 (434 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (434 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 434 * j - S = 434 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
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
    Masked N g mask ∧ mask < 2 ^ (434 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (434 * 2 ^ g) := tiles_bound g (low_lt_434 hN)
  have hu_lt : u < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => (bit_and.mp h).1)
  have hp_lt : pool2 < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (434 * j)
  · have hf_y : Bit full2 (434 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (434 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_434 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_434 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (434 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (434 * j + y) = true from hmy, show full2.testBit (434 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (434 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (434 * j + z) = true from hmz, show full2.testBit (434 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (434 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (434 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 434)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 434, AtBit j pm x ↔ x = p) ∨ (∀ x < 434, ¬ AtBit j pm x)) := by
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

private lemma one_lt_434 : (1 : Nat) < 2 ^ 434 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 434 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 434 n))) (434 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 434 * j < 434 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_434 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_434 hN) hj (show x < 434 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left434 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 434 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 434 * j + x < 434 * n; omega : 434 * j + x < Nat.mul 434 n)).mp hb)

lemma join_right434 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 434 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 434 * n ≤ 434 * (n + j) + x; omega : Nat.mul 434 n ≤ 434 * (n + j) + x)).mp hb
  change Bit d (434 * (n + j) + x - 434 * n) at he
  exact h x hx (by simpa [AtBit, show 434 * (n + j) + x - 434 * n = 434 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 434 sz) a (Nat.land b (low (Nat.mul 434 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 434 * j + x < 434 * sz; omega)).mp h)
  · have he := (join_hi (by change 434 * sz ≤ 434 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 434 sz))) (434 * j + x - 434 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 434 * j + x - 434 * sz < 434 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 434 * j + x - 434 * sz = 434 * (j - sz) + x by omega] at hb1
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
      let cut := Nat.shiftLeft 434 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 434 l.size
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
            (Nat.land s.1 (low (Nat.shiftLeft 434 g)), Nat.land s.2 (low (Nat.shiftLeft 434 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left434 hN hj' hv'.1, join_left434 hN hj' hv'.2⟩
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
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 434 g), Nat.shiftRight s.2 (Nat.shiftLeft 434 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (434 * j2 + x + Nat.shiftLeft 434 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 434 * j2 + x + 434 * 2 ^ g = 434 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (434 * j2 + x + Nat.shiftLeft 434 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 434 * j2 + x + 434 * 2 ^ g = 434 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right434 hv'.1, join_right434 hv'.2⟩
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
        let cut := Nat.mul 434 f.size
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
        let cut := Nat.mul 434 f.size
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
              ⟨join_left434 hN hjf (fact_or hsf.1.1 hfpm), join_left434 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right434 (fact_and_left hsf.1.1), join_right434 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left434 hN hjf (fact_or hsf.1.1 hfpm), join_left434 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 434 (Nat.lor s.1 bit) r.red, joinBits 434 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 434 (Nat.lor s.1 bit) s.1, joinBits 434 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 434 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 434 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (434 * 0 + x) = true at h2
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left434 hN hj hv.1, join_left434 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right434 hs.1, join_right434 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left434 hN hj hv.1, join_left434 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right434 hv.1, join_right434 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left434 (n := 1) hN h0 (set_color hs.1 hp),
            join_left434 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right434 (n := 1) hs.1,
            join_right434 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left434 (n := 1) hN h0 (set_color hs.1 hp),
          join_left434 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right434 (n := 1) hv.1,
          join_right434 (n := 1) hv.2⟩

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




def initR : Nat := 0x200000100000000000000000000000000
def initB : Nat := 0x8228248200000000000000000000000
def palCh0 : Nat := 0xa02321a6ad27a72ca2292e3225a5349e312d9c96369f9d982f33596c99a1a3542b35606b3840655a9b615e6d3b95373a8b7d923c843e90426788395f976e5c895094453d7c8c8d516491417a9387534c70443f8662795b804978728a8f5673774d7e4a7f85478358744b4e6a554843768e468252
def palNc0 : Nat := 0xaf21291d252ea79e343127969cad9fa59836389d603e922d992b2f40a13a6c5a33a354849490373c9b3b426b9788356d956e8c8b5e9186657c595c5f50398d934c418a706189447d7a643d7e4a8e8072678756624645514e48788f4d585b7f3f74496a79767773854383474b82555352
private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem l0 (d : Nat) {st : State} (h : reject0 d 7 5 st = true) : Impossible st :=
  of_leaf0 h

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 7 5 height code st = true := by decide +kernel) : Impossible st :=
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h104
    · exact h129
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
    · exact h111
    · exact h123
    · exact h99
theorem b0:Impossible (0x240002900008000000000000000000000,0x8228248200000000000000000000000):=k 9 5 8 0x8c8cdd125d5d278a2ba4993d7795eeab7ce24dca078a1f4decf120f3
theorem b1:Impossible (0x204002900008000000000000000000000,0x48228248200000000000000000000000):=k 9 6 13 0x156a140d805c51b0d26353ab9264cc30dea818f3c739811c44d965cd1ce4c86248a8e956f05e060cef30b04d2b348ed0e7aaf78395facd0d704c4b
theorem b2:Impossible (0x201002900008000000000000000000000,0x4c228248200000000000000000000000):=k 9 5 7 0xc4998cd6d4c942d92f78a4468504dd695212ac57a3
theorem b3:Impossible (0x200102900008000000000000000000000,0x4d228248200000000000000000000000):=k 9 6 9 0x61a4c11a079aeac53345ce1e0d80dc2630d9aeaf2bd5ca82e09332e0d6cb6460bbdaf50370499c131182829bda933f58e3b25303e2eac923cd0b
theorem b4:Impossible (0x200002900008000000000000000000000,0x4d328248200000000000000000000000):=k 9 7 12 0x49854275a5cc926cd2d1b93c1b2484aba79201da507569c4ab85ce2b1496d24d86f476b24496e79ced4094ced4080cd284cd86c77bef07d4f5663c498638b4cf5e74d78011a838f15a3b59cc0b2f4e858f3
theorem b5:Impossible (0x2200000900008002000000000000000000,0x822a248200000000000000000000000):=k 9 6 11 0x45f3d08275a22cf8a2f2f959998c12aaab45f8ecb454a3578ae2292d736a8e6aa7405135a9d564b4c6d72e98128d112e47caa755d11dc1ae6e50ba251f8db31c91893
theorem b6:Impossible (0x200080900008022000000000000000000,0x200822a248200000000000000000000000):=k 9 4 5 0x89b54aa25d46636ebb50e84b
theorem b7:Impossible (0x200080900008002200000000000000000,0x200822a248200020000000000000000000):=k 9 5 8 0x6c9d195afdd2d5342598dbae0474d4aadd74bc6cf31a35186fb52b
theorem b8:Impossible (0x220080900008002000000000000000000,0x200822a248200020200000000000000000):=k 9 4 5 0x929961058cd266494ae63
theorem b9:Impossible (0x200080900008002000000000000000000,0x202822a248200020200000000000000000):=k 9 7 10 0xead51dd86ab5097a355589a8c48d912ec453fa69bd468e7135e8f9c66c324b52b825f93252561a863e812e4e7ee4b6e8a3a9a4b78b619f395dcb1d431784d198a63b8a4eac859c5815012dda04744ac4fd2946a64a6362eab
theorem b10:Impossible (0x201000900008002000000000000000000,0x20082aa248200000000000000000000000):=k 9 6 10 0x292a1892444bf4e268a4be531bd6234a6d16d32d4c769d694397a31a24a9ea4b44e9769f183534a2a7a3f512621db458f3
theorem b11:Impossible (0x200000900808002000000000000000000,0x20092aa248200000000000000000000000):=k 9 4 5 0x39a4464952a69e0b44c9e3
theorem b12:Impossible (0x220000900008002000000000000000000,0x20092aa248a00000000000000000000000):=k 9 5 10 0x668cd63f49aab1f25c2b1d284ccc510ed63d71132fd90974575c29882f1288974543
theorem b13:Impossible (0x200000900008002000000000000000000,0x20292aa248a00000000000000000000000):=k 9 7 10 0x49d1e782a05922e93ea55e87e395d709966c9b65f9a726117e5c2e8f39adf15cbae099998e1486a5745cbc58a7af6e21193c68af7f22a50ecbe5b4b5069d698eeb8289a8d57c92a743f083
theorem b14:Impossible (0x200000980028000000000000000000000,0x822a248200002000000000000000000):=k 9 6 12 0x10dfbc387557a91855e3ed957a572719b57e9e337e80256620b7c8140a2bad1027240b04d9bb11a2ccb
theorem b15:Impossible (0x200000900028000000000000000000000,0x822a2c8200002000000000000000000):=k 9 7 11 0x19922a4802e23c5d57ea0c1059e2aaca982cdd14cf55dde082ccef3e4aabcd15cbaafc60c1703f53a41b045cfbc00295c560e576a44f92225a49f1c0eabe491256858cde2abd284723
theorem b16:Impossible (0x200000980008200000000000000000000,0x822a248220002000000000000000000):=k 9 6 11 0xb5ee11cfabd4a527cd26953bbfb3c9f2d5439c16935189919d8b96a58324f2d33fc29ae5ca7cbaaccb69be7b4db2b2f84467a946fb4066a55523
theorem b17:Impossible (0x200000900088200000000000000000000,0x822a2c8220002000000000000000000):=k 9 6 10 0xac87705b35ee6aa2ba48006ea2be4950ce641e15795a3a005de8d0e08133996691e6c5a6d29b55f95272b4562ba8222fe86b
theorem b18:Impossible (0x200000900008200000000000000000000,0x822a2c82a0002000000000000000000):=k 9 6 11 0x8d22c7801cb1fa34563eeb8245a1fe66b88e2d72006bf3c5993aad55d3a1a9e6917a90de2eab42ecb2c8842fad93940517d66a90b01fab264995c1782951e21759018d723
theorem b19:Impossible (0x200000900088020000000000000000000,0x822a248220202000000000000000000):=k 9 6 12 0xa699df2c4cd335eac0a4f5714e28d26116f919753621a66bcaf57c7ab97ba64935e574e4e8b4364d664975f4735e31e3a60bdd7c982c6b
theorem b20:Impossible (0x200080900008020000000000000000000,0x822a2482a0202000000000000000000):=k 9 6 10 0x236494b4ccd067568346ab6524b52e7e369ad5a0db48f2a9a11ad2ae5ce48a3fa45fa6a2e6cbe989aad31a2c172e78eab
theorem b21:Impossible (0x200000900008020000000000000000000,0x82aa2482a0202000000000000000000):=k 9 6 9 0x7274e348b793e5890b9d930dfab22e1646babd178a08c818ccca9b0dabfe8b3e07835bad5fe7890b9f2dde49caf1d01e59703
theorem b22:Impossible (0x200000980008000200000000000000000,0x822a248220222000000000000000000):=k 9 6 8 0x149a4e1362f2a0c93997a6eb6a66905a64c3348960c9ad17d88b4494aac320cc16f918df2c29ac009663
theorem b23:Impossible (0x200000900088000200000000000000000,0x822a2c8220222000000000000000000):=k 9 6 11 0xd5938f0c6af16e4c78e0ae80b7499e487855a2dabf41ad9199cef008a3c329ad8b01a191e4d7e36cbc9da9c56c34cf59a1c16aa4d31c8e9499e5ca4ccafc703
theorem b24:Impossible (0x200000900008000200000000000000000,0x822a2c82a0222000000000000000000):=k 9 6 10 0x2f3944b24252e64b4c00ec98b04151d512d61c57c903d908ef335d988a5cf3f15007e8c2f79183355ad9eee03fa93c264f34d475fd5e22b1772d72ccd1f0d491d5703
theorem b25:Impossible (0x200000900008000000000000000000000,0x822a248220222200000000000000000):=k 9 5 6 0x1d6b32aa1616df6890cf5605d2cf312c66d70491a2deb
theorem b26:Impossible (0x200800100088002020000000000000000,0x8228a48200000000000000000000000):=k 9 6 10 0xe9410ac3a5eefa47cf574868198add7623a9d6432249a82f893579d59530b8550735f9cb2ab2523fd53f25903
theorem b27:Impossible (0x200800100088022000000000000000000,0x8228a48200000020000000000000000):=k 9 4 6 0x1068520beac1189eadd7d60518843
theorem b28:Impossible (0x200800100088002800000000000000000,0x8228a48200020020000000000000000):=k 9 4 7 0xc364777f25518d826175b58843
theorem b29:Impossible (0x200800100088002000000800000000000,0x8228a48200020820000000000000000):=k 9 5 10 0x19ee1f706400cd564b678231211b2d02304f0b29a55e0a6f93a9ed930b1ce9643
theorem b30:Impossible (0x200800100088002000000000020000000,0x8228a48200020820000800000000000):=k 9 6 12 0x35b3cea49bcadbbc71d506500531672c12d60b8e68bb2e162b84c120b653aea992d572e5b395aa47c20dab
theorem b31:Impossible (0x200800100088002000000000000000000,0x8228a48200020820000800020000000):=k 9 6 9 0x766f6d579a219a950d5862b48f232b85419f32523e97eb66bbf30b65b25e4ca40a6a88352d76cd017aa0a885999616534a6a0f5955fb3
theorem b32:Impossible (0x200800100098000000000000000000000,0x8228a48200002000000000000000000):=k 9 7 12 0xc6a9f6fe5e52261dd455680a6d2e52d26a09b12c906a0d9aed9cb61468352e96964814b452e970b9ef4aa4f4fb303f2eb6d862ee429b3545de43905ead53c906514d51c1322cc690d820e7205609c6d2db03f2d2b
theorem b33:Impossible (0x200800104088000000000000000000000,0x8228a48210002000000000000000000):=k 9 7 11 0x7927598d51cd5ed62e7798d9add4071b4ab5669a0d4bb4e9e40325a9f3dde84a0207e5a3e188a7a5f20e77b56bf94d7aac4c5922ad06437491d48f9949e6255a304d55221c0d2b
theorem b34:Impossible (0x2200800100088000100000000000000000,0x8228a4c210002000000000000000000):=k 9 6 11 0x8c57565d6254889d7cb9ae76833c1de470e3af9789960325222e62b48ea445f9f1e5a295c13
theorem b35:Impossible (0x800200800100088000100000000000000000,0x2008228a4c210002000000000000000000):=k 9 6 12 0x2b6a9d588a770b42562557f342990f548b7cd846f363a0def01aaf564b52cd6ce95de76b
theorem b36:Impossible (0x200800100088000100000000000000000,0x802008228a4c210002000000000000000000):=k 9 7 11 0x72a570a8db13683f21e998cd70beba245b924bc4e2e58dbefe9dadb2a5b8c92d769139734e86f5fe9a2ca28690da9eedb26eed4d2c336525bd3b5a4b6cb39a44e5de64b9e76359ae762567688a6b054ae2b
theorem b37:Impossible (0x200c00100088000000000080000000000,0x8228a4c210002100000000000000000):=k 9 5 8 0x7366fd562f65aa8352ef2808998d5382a5f26a875a031ab49ac87f941e2688b
theorem b38:Impossible (0x200c00100088000000000000000000000,0x8228a4c210002100000080000000000):=k 9 7 12 0x40d6af582aae659aae81cca691ccb203af12408b16fd722f2d8935fe4b331379eb65ab3352cdbcd57660324c93531726a65301b7c9235226a6f4ef2a7e1112536445cf3448bb2a96ca458ada9da2aa488655a28b935381c53
theorem b39:Impossible (0x200800100088000000000000000000000,0x8628a4c210002100000000000000000):=k 9 6 9 0x1aed39d66914d7496e48926a6c3439e4ab589f648bca6b89b4c73cb6914f33af58266324982a6a703
theorem b40:Impossible (0x2200800120008000000000000000000000,0x8228a48280000000000000000000000):=k 9 7 11 0x3969f734e3305239568953076bd56d70d1a2221de769f99a9a5cf25a54c82339a66923cc34a9a0d3a21a2967d546bf2dc6f4ca68e789b5011aed7d5559625c00d0b7cca4c76595966c89205cf0eac60b9dcf964e435af3
theorem b41:Impossible (0x280800120008000000000000000000000,0x2008228a48280000000000000000000000):=k 9 6 10 0x3cb9595ec372faa61b8cca98c100635f6d5ee546ae0c11b25d8c56b274d4bcf520ed0d0732104352af18f4fab
theorem b42:Impossible (0x200800122008000000000000000000000,0x2088228a48280000000000000000000000):=k 9 7 11 0x391c953b495f77b5a3a40571c91bbdd4e15cae2a62799530260a4931d4f52982e574679e24ab2a6bcc1508146b6202d5c6bc5964b6f84b4ab19abcece4362837d161ccc9e9c2d9e08d8afab946b35b28da24ec6c3
theorem b43:Impossible (0x8000000020080012000a000000000000000000000,0x2088228a4a280000000000000000000000):=k 9 6 12 0x62494a69b50facd50d654c73e396e86bb2d124b64f42c6b8bc9adc5efa4ebf1254e48082b6a9cf342ae86af0a808d4ec6d92a41b63d5fabae535d995d50d663
theorem b44:Impossible (0x20080012000a000000000000000000000,0x80000002088228a4a280000000000000000000000):=k 9 5 7 0x36576cd3152ae15ce8dd1383a69e25cebc2aca982a1d788bc5617855ff3
theorem b45:Impossible (0x200800120008000000000000000000000,0x2088228a4a282000000000000000000000):=k 9 6 7 0x1835f30b6c6d4e1202ce635dabb5f9ad180d78fde4b67c50bb2f1ca8a42e2d1468b820d6e3
theorem b46:Impossible (0xa00800102008000000000000000000000,0x8228a68280000000000000000000000):=k 9 7 9 0x56a6893b4c948ed7a55ea6cf1cbb4b5179d570b52bc942bd72a67ce52035cf0573893059291a330cb92f2abb26793273e2dcb16491da578e4136c48de9a96936a69f3d3cb15d932a233b5ec2f8b268dc93e18868f98aad34b7a643
theorem b47:Impossible (0x200800102008800002000000000000000,0x808228a68280000000000000000000000):=k 9 5 7 0x315d528952314a51a9f9a2d28a982fa7087ca674b4f894e89cb
theorem b48:Impossible (0x200800102008000002800000000000000,0x808228a68280800000000000000000000):=k 9 4 6 0xc4c2a515384e510deb9a9d252f3
theorem b49:Impossible (0x200800102008000002000000000000000,0x808228a68280800000800000000000000):=k 9 7 11 0xdb392dd24a6335cb25a3454f16c2518b982ca9d2b8d7e179da578fcd153b512db3c557301ae4d44a6ab540e2374ac1453d5f8e470aeb52995fb1d3f474aa95c39a33fce14290c66c8d46e3
theorem b50:Impossible (0x200800102008200000000000000000000,0x808228a68280000002000000000000000):=k 9 6 10 0xec8170c239b6af4df9a4dc27e01301b07c511debad3b5c26c90dc70b5c91bc011ca629d6fa529f80e6536ca314b1bee3746eaa000b21da51b8161723
theorem b51:Impossible (0x20080010200a000800000000000000000,0x808228a68280200002000000000000000):=k 9 6 10 0x97c9738f88bac0cb294ca935d79a0da246fe45e2d339a7c4da8cc098cf7c84a8cdc7293e24d4a7e2b923
theorem b52:Impossible (0x200800102008000800000000000000000,0x808228a68282200002000000000000000):=k 9 6 13 0xfc8a6b927ee64b4c8389b5c3d2c99f2969f3f98ae131572c66f891a3394af2d2478099a408bc5a69369b92d4a7e246a5a2a51cf7af290eebce0633794a804c66c8f0b
theorem b53:Impossible (0x200800102008000000000000000000000,0x808228a68280200802000000000000000):=k 9 6 9 0xcaa9071bad7369c0471945c2f238d68190ae0419e1e152d5a77fbf661919b5cd054c32e309c66336bb3e7297aebc81ce57985bf3
theorem b54:Impossible (0x200800100808200000000000000000000,0x8228a6a280000000000000000000000):=k 9 5 8 0x1ac0449d17725fad1207d66064344c001b0d01dcecc160a37c28aceb8723
theorem b55:Impossible (0x20080010080a000000000000000000000,0x8228a6a280200000000000000000000):=k 9 5 8 0x1274ff55c5db038ef3975faae48c198cdb05b5bbc948c9408178764ca8c3
theorem b56:Impossible (0x200800100808020000000000000000000,0x8228a6a282200000000000000000000):=k 9 4 5 0x66c9ed5d7ea46fcc927493833
theorem b57:Impossible (0x200800100808000000000000000000000,0x8228a6a282220000000000000000000):=k 9 7 13 0x6432c384e6d43e8fc2f336c73c5293cb0c3b26bb64ec73e6335f69530a24fdf23067195e0320784ca2014a8c385b3b1ca8e33c8302b15819e494c8287f5aefd3c7fa619e7e819c8d4b
theorem b58:Impossible (0x200800100008200000000000000000000,0x8228a6aa80000000000000000000000):=k 9 6 12 0x2d2c20f2cd8c14e9e8306b6c02df335bd59a4a99ab0de6a101227c84755829d3550197329bc7ca01dc05c1072c669529905daf1dab95ca2e008ae09aad0061ace137efcac4573
theorem b59:Impossible (0x200800100008020000000000000000000,0x8228a6aa80200000000000000000000):=k 9 6 10 0xd9e1a785f02c752e6fcc1697014bbf8eab3c94d1ae0bb0df39735182aed6af678165829731ac4a875d5a2b578ebe09833
theorem b60:Impossible (0x20080010000a000002000000000000000,0x8228a6aa80220000000000000000000):=k 9 5 7 0x4b67ca8a74a1173c4190096c562cd57f284d4eb374c098b
theorem b61:Impossible (0x20080010000a000000000000000000000,0x8228a6aa80220002000000000000000):=k 9 7 10 0x3adfa75faaca0ae71cc16f805b8b176cd735cfe9b6fd70d8679249f3923af20674b615e9c2d89a78b1e35156119ba966c2392546b3a0168982fc324df1c89233fe1e5fcedf56579a4d52e06a3
theorem b62:Impossible (0x200800100008002000000000000000000,0x8228a6aa82220000000000000000000):=k 9 7 12 0x25326ae69d2c86cd651d323af1b10a3ac4821ac96c30d18fd32567d3c960557d3b5335a4b6058fc60a741aecb059e04d02ce826b53302cd1f088b3467374ff061ab7541a7ccd6c0d06833c251c13
theorem b63:Impossible (0x200800100008000000000000000000000,0x8228a6aa82222000000000000000000):=k 9 6 11 0xeb51bcf00896b957a25f263c3176b1504c06c35c6e9fad12cc54131ae14164864b9d1daedd222ab456a6ef0176b57b1833b2d4b
theorem b64:Impossible (0x200080100018220000000000000000000,0x8a28a48200000000000000000000000):=k 9 4 5 0x8a5cdc9d10b64c55941382
theorem b65:Impossible (0x200080100088220000000000000000000,0x8a28a48210000000000000000000000):=k 9 2 2 0x3edca
theorem b66:Impossible (0x200080100008230000000000000000000,0x8a28a48290000000000000000000000):=k 9 5 7 0x21b544b042362b466137aa080b2ce57ab0423
theorem b67:Impossible (0x200080100008220000000000000000000,0x8a28a48290010000000000000000000):=k 9 7 13 0x25bdbd79568205566d4e9826abf902f4755b273ba7299e3af822cd8566496aecf44f175f55741a21e05a392651dba551d14725a6f57000bbcf92b7acb30ebb19cdebee83492ec35996be5d56859576e9d7c979a11973
theorem b68:Impossible (0x2200080100088020000000000000000000,0x8a28a48200200000000000000000000):=k 9 4 6 0x94e31e95363996d8251a75a242bb32aa09af3
theorem b69:Impossible (0x200080100088022000000000000000000,0x2008a28a48200200000000000000000000):=k 9 5 10 0x10d626a8d14620c4ba75b6c4d5502df32a6af56d4dd5887592f57f134c41a31b15c13
theorem b70:Impossible (0x20000000000200080100088020000000000000000000,0x2008a28a48200202000000000000000000):=k 9 5 8 0x6ac5feb58b9ce9e77dd1c9796394f5f0453588cc5104c6b
theorem b71:Impossible (0x200080100088020000000000000000000,0x20000000002008a28a48200202000000000000000000):=k 9 6 10 0x960af305d59646b8542694560a9dcb3f45e6e9b3c5473b7dc29b146c57b925b638a1ab5b4dbc27019d5e9689a6fdf239eed821d00d9a6a6c3749d595c530d821acf9bd3
theorem b72:Impossible (0x200200080100048020000000000000000000,0x8a28a48280200000000000000000000):=k 9 5 11 0x7cab7aa35e74c93a55286a8a76adce3e8d16010e3300b9fa5d78bab8165de46b
theorem b73:Impossible (0x1200200080100008020000000000000000000,0x8a28a482c0200000000000000000000):=k 9 4 8 0x5b3cb957c2d108305be60abdf08a9829d3
theorem b74:Impossible (0x200200080100008021000000000000000000,0x1000008a28a482c0200000000000000000000):=k 9 5 7 0x84d900dc22e7d7c24a6f9ecbd52e7637581f24c6f0d8b
theorem b75:Impossible (0x200200080100008020000000000000000000,0x1000008a28a482c0201000000000000000000):=k 9 7 12 0xb984d9656ea618955828f33a24d2eed45b78acb14987ef3c4acf1b7d5dad5ca16237ab723e73bc518f1602987cf565cda9c969b35af963c9998b124e4bdddd355aab5d50bb2fafbc8d78d91371e7862dd46ac745b
theorem b76:Impossible (0x200080100008020800000000000000000,0x200008a28a48280200000000000000000000):=k 9 7 14 0x6c98df11504e539484750444813112a17a36af05cd46924e901739264ba3c177b58a8264b58904a6f2c5e453164311a048c31a650514f2beb41aaa7cd562b19b17c138255a6fe1cb1ac5204236e9ae508e8d4f86c577556754ca1a44b13827c3
theorem b77:Impossible (0x80000200080500008020000000000000000000,0x200008a28a48280200800000000000000000):=k 9 6 10 0x1334950a286bb324b7dcd351a8560d58b1a7a7134f80a74d26e97565461a34d1998d6af041aec37abe1c4d8bcebaedd2eac0b
theorem b78:Impossible (0x80000200080100008020000000000000000000,0x200008a28e48280200800000000000000000):=k 9 7 11 0x5cc117304e384db2d59e0d8531930d6480350fb2fab25a17c909285d8fc6d36af72821cdabc0bb3e32045cc93b74023a95a3c6ef15d504f86d582d02ba3902d3acd6cd353b3eab5170e9158d1a9e64b93087f3e2eafeb
theorem b79:Impossible (0x200180100008020002000000000000000,0x80200008a28a48280200800000000000000000):=k 9 6 9 0x22f055a6f0314d9ef9827d5a294d3d56d9e754cc96f96d982350ea59b178bcc323958d86a159e23
theorem b80:Impossible (0x10200080100008020002000000000000000,0x80200008b28a48280200800000000000000000):=k 9 6 10 0x186aad6d02467d482696c36c8875701b84136c473466d4c936188c6c362fea25b03b0c4ed60ba13
theorem b81:Impossible (0x200080100008020002000000000000000,0x80210008b28a48280200800000000000000000):=k 9 6 10 0x55ad342956906fa9a7ca74be989b0d4260b5ca08c369998dab05a6226b57ea64b076242e1137480b6268f139ba2639a31c24ff34799851f305c1b05d5e968ce26e92aaf3427a3
theorem b82:Impossible (0x20000000200080100008020000000000000000000,0x80200008a28a48280200802000000000000000):=k 9 6 10 0x17304b29204d2ca53facd784179a30d346b81062e86928d3b1f8ed496ceab609159d3cdacc45bc31a68346893ae791a681ab
theorem b83:Impossible (0x200080100008020000008000000000000,0x20080200008a28a48280200802000000000000000):=k 9 6 11 0x16668b859fbd29da62fa604d5e6b93e7a44378e34c94084bda98d092b74bc9de8d46977fa25e1b56d9ca2e3a7eb551ac86e46965c339bcb5e87cf4b277e3
theorem b84:Impossible (0x200080100008020000000000000000000,0x20080200008a28a48280200802008000000000000):=k 9 5 9 0x2304742e167ef4a72b4cfe3b56d9e0bdf48a68dfc0f980d62d002f01a7a3
theorem b85:Impossible (0x2200080100028200000000000000000000,0x8a28a48200020000000000000000000):=k 9 6 12 0x17e89042817eaad9a7d331c11ec49297a08d447355102c36f191613305bfde136c4a6a299f3319b4c03973e95688ef395af3
theorem b86:Impossible (0x2200080100028000800000000000000000,0x8a28a48200220000000000000000000):=k 9 6 10 0x44c1295508daabdd98d3024149f3c73ced6bd2488681398eaf4cf9c53534449e0eb452db046299a2529b578826883f5e38cb8dcb
theorem b87:Impossible (0x20000002200080100028000000000000000000000,0x8a28a48200220800000000000000000):=k 9 6 11 0x1090e72de2f841498cd6f8c493cff284436a8c3578e1c1345a60b157eb1e1ff3449933cfd3d36a68a2c0a70e5964b95dc7699dab46c78ceb
theorem b88:Impossible (0x2200080100028000000000000000000000,0x20000000008a28a48200220800000000000000000):=k 9 6 10 0x16a146d725e22df2d76b8ea6e515499cce36af3e1bf315f04b7c18bff92d3a7296620f9aa8b0c866b5714c133a267ccc5636c1014ebf1a2d30c6bceab
theorem b89:Impossible (0x200080104028000800000000000000000,0x2008a28a48200020000000000000000000):=k 9 4 5 0xc378e7dfd6889a2964a4b84eab
theorem b90:Impossible (0x200080104028000002000000000000000,0x2008a28a48200020800000000000000000):=k 9 6 11 0x68d9a5d776e4b559b1192ade48c48275b5a6b10441352e36c132b44c1225a9dd20885bad979310eb
theorem b91:Impossible (0x200080104028000200000000000000000,0x2008a28a48200020802000000000000000):=k 9 5 9 0x45f1c701edc964bcd1bbbed5e6796bc9983a34e63b78b8e0198c3
theorem b92:Impossible (0x200080104028000000000000000000000,0x2008a28a48200020a02000000000000000):=k 9 7 12 0x6b250987e38e21178e8341b243ac57a3fbd8fcca6aa20e9e6a0df6a2f8f664a47f664d139bed7e7b9e26e30e57c9f934ee7c33e60f9f94d3507593aec9bed31afcfd8c1a6a0dd6b9e58530b
theorem b93:Impossible (0x200080100029000000000000000000000,0x2008a28a4c200020000000000000000000):=k 9 7 12 0xa531be38ef47ce33c329d4c126dd6cfab4ab12642da9a0dfbc38a115aa29c3d5a85dd317ecf10fca55118afdf94f5b96755588df037a958029d0c126c6f4f3053a353957bc4396ea75a972a4dc58a38f1b50b957af0b
theorem b94:Impossible (0x200090100028000000000000000000000,0x2008a28a4c201020000000000000000000):=k 9 7 11 0x424e89629b4d03b50b3e8e9eb04b995c24069d86b0fc12f13c186af86eb05cea08469351609c4d1bb0d49ac0d9a36270984e8da9fe5bbe9c99d5e345a8b7e9199286d60bcf2f2aabc24ad0b
theorem b95:Impossible (0x8000200080100028000000000000000000000,0x2008a38a4c201020000000000000000000):=k 9 5 8 0x55b97b29d004a466937090bece170c36e52cbd2d8ee7cd49eb
theorem b96:Impossible (0x100200080100028000000000000000000000,0x8002008a38a4c201020000000000000000000):=k 9 7 11 0x2740b52901d1a4068cda6a2d01ca95752b29a333e22d45a742add5784858389aa0e693708b314aafebe4b51290b953ae554b7af12c328593a004255b6755f2541f355a014b1192b12afc58ef54a0f9a952b0c2c5284a14b088f7c3
theorem b97:Impossible (0x200080100028000000000000000000000,0x8102008a38a4c201020000000000000000000):=k 9 6 9 0x4a85ddc94f6e53e1c6d9a21fc07fbec1bc233ca11d3d7559e46fb5788dea4f0a3e6f362f55ae2a8476b64f6e531a8f5d93
theorem b98:Impossible (0x220080104008000020000000000000000,0x8a28a48220020000000000000000000):=k 9 6 10 0x3e5555894f5588acc7ab823a12f73d44efa4c430d5aed9eed43aae7634d894314b68b756496a7e3
theorem b99:Impossible (0x220080104008000000000000000000000,0x8a28a48220020020000000000000000):=k 9 7 12 0x950053540bdcde55ba537c98db6f3525b0d13bfc6d364ab9b4d8a18aaf8e573425fcd45ba7a336af8629921313bcedaac49936de69a8c325b27b6d3ac06d96d40ccf2ab659af352d97290839343443
theorem b100:Impossible (0x220080180008000000000000000000000,0x8a28a4c220020000000000000000000):=k 9 5 10 0x52edcd8742902f54dbb0d6a9ae2c52ecc16fb7f24b00be1bad21cad714bd4b1db2d5d73cb
theorem b101:Impossible (0x220480100008000000000000000000000,0x8a28acc220020000000000000000000):=k 9 7 12 0x96cf74efe019ab640366849966685996496d96ea24e39e2418d5e00981759519425e182db29e6b340b7672bd914f0d799e501272b0e35133d5e3a50b345a47b35d5e1cb33caf73ca26580b066d9e04cf1235342ccf243f2cb2d4fa22d4b0d9e5598d28c4b
theorem b102:Impossible (0x40220080100008000000000000000000000,0x8e28acc220020000000000000000000):=k 9 6 9 0x5da0cf0c0f2eac00b9e3b3f4f9f380c606ceb237f652bc8801629e1c6d9a46dc22b00b1ac787fcf1b230c4b
theorem b103:Impossible (0x220080100008000000000000000000000,0x40008e28acc220020000000000000000000):=k 9 7 12 0x325d698f19ad335c82dd2d4a2684fe2827b993d5692c535641099c10cd3af8c173cd0b61b9cb24cb082c6b2c970268002f8f16c34e84cce695ce78013b2399c82357e340e4dc18249704258327d7361a4dce894e2b
theorem b104:Impossible (0x2200080100008200020000000000000000,0x28a28a48220020000000000000000000):=k 9 5 8 0x75a6b60b2bc2f24b9f331182cc55ca0221893a1a99eaca8aa03aaae652f3
theorem b105:Impossible (0x200080100088200020000000000000000,0x2028a28a48220020000000000000000000):=k 9 4 4 0x1d3d9200590d53e086b
theorem b106:Impossible (0x200080100008200020000000000000000,0x2028a28a482a0020000000000000000000):=k 9 6 13 0x215ebcf1f2f5a2d02f168def91bc05ddc7f00db6c936da0404e26668cdb68205f129779008594d9b1b6de21ac4033d4f13d2ad000590e3319b66495e3d08e2eab
theorem b107:Impossible (0x200080180008000220000000000000000,0x28a28a48220220000000000000000000):=k 9 3 5 0x6cd56570430
theorem b108:Impossible (0x2200080100008000220000000000000000,0x28a28ac8220220000000000000000000):=k 9 4 7 0x12034eb449a9d768338da7404bdc4b
theorem b109:Impossible (0x200080100008000220000000000000000,0x2028a28ac8220220000000000000000000):=k 9 6 13 0x11363284983a8d10126930857a6034684994fe986d120561ae4b2499c86b51cf3956af6c11b65a334cae40e5cd9bd4038d6bcf4a14b8c312429f049658170af901c936823
theorem b110:Impossible (0x20008010008a000020000000000000000,0x28a28a48220220200000000000000000):=k 9 5 10 0xd56cba8733acae134bccf204598f9eab0db3c34b
theorem b111:Impossible (0x20008010000a000020000000000000000,0x28a28a482a0220200000000000000000):=k 9 6 15 0x2d98025cb8878ed3ae06cd6d901870162f460a072e6e50f62fc60b5eab6a1ec5d56d99a7604d166081e5cc268d70377361b1a62d470360f81ba3751db6ccab3b0064b945cce9f950c5d73
theorem b112:Impossible (0x2200080100008000020000000000000000,0x28a28a48222220200000000000000000):=k 9 5 10 0x3ad15cfc75a7de38d5ee804a3255ee0cd2699fc352ab444b
theorem b113:Impossible (0x200080100008000022000000000000000,0x2028a28a48222220200000000000000000):=k 9 5 8 0xea37f663b3888698da2d8de756218ba643509a99d316ea604b
theorem b114:Impossible (0x200200080100008000020000000000000000,0x2028a28a48222220202000000000000000):=k 9 6 11 0xcb2c01aa01886f6b9e2121becb17224bcd8093b9a2c7f1233ba6b9a542eac0b5cf11d588c373b0d4df3d7d87c9862ceb
theorem b115:Impossible (0x200080100008000020000000000000000,0x202028a28a48222220202000000000000000):=k 9 6 11 0x6d124caf34c856aad5d54035016a31db5c61e9457add78ba8dd7f7991dd38a18533951e6ca3788f01097e4c2fa149c7c853f3615b546b97ef1b636c72d9f130eb6a8f29a33
theorem b116:Impossible (0x200080100008800200000000000000000,0x28a28a48220020020000000000000000):=k 9 6 13 0x2f223469b6b5e6b58450909914cb98a60acb367797678b51d18e3ba8d65c14f8019280f3d96c5ba8a4b8742630f8bccbd7c6395ce3493399f241894bccf903
theorem b117:Impossible (0x200082100008800000000000000000000,0x28a28a48220020220000000000000000):=k 9 5 9 0x12b5008a44d5fb444a571dc0bc6c8d389eadab3a36679da0a62aab44d5e95c0d13a3b3
theorem b118:Impossible (0x200080100008a00000000000000000000,0x28a2aa48220020220000000000000000):=k 9 7 11 0xf32a748ee05ca930e9c5aada6c856429565366a2159593367798490d2e71cc52851ded9aaab0d9aad822b0c10d82c86b57c5d57798e129b30674a8ddd692b87af2bd24c065571ccb3e2984cca7c95e703
theorem b119:Impossible (0x200080100008802000000000000000000,0x28a2aa48220220220000000000000000):=k 9 6 13 0x2976fc42962c19a6a25aeeac6af063546c5de694f99b3a525ac3f1c5a3341ad4ac3a63c94d9bb019c0d620249b5cb53bcc51dbdd331bc504eab61bcdcc8bc53aed066ea935a9d5703
theorem b120:Impossible (0x200080100008800000000000000000000,0x28a2aa48220222220000000000000000):=k 9 6 11 0x2e543a90df18b478c4f0a362e578b49bedd4303668cdd7f3a7b50c783665931e1d9a0d56170c413578e2d94c6a8d8baac52edcd97b406d56059d033
theorem b121:Impossible (0x20000200080100008002800000000000000000,0x28a28a48220820020000000000000000):=k 9 7 14 0x1b963c68c22dce86e8f1146c1e18a1a3c92f1eae79b26a84942da9a0d0a2b106b1313cc6c518b41a87b571704cd40e63480f30dac3aa02c4691f46b12af7ca335cbb3eb90f09aab53e609966c46a3159dd3
theorem b122:Impossible (0x2000020008010000a000800000000000000000,0x28a28a48220822020000000000000000):=k 9 6 8 0x353c48dc0a2f85b8cf3029546e0584db692da66bc8afa6c5f2d7a7d711be36859b81ca8f20bbb2086b
theorem b123:Impossible (0x20000200080100008000800000000000000000,0x28a28a48222822020000000000000000):=k 9 6 9 0x79b17929771200c5c2400940ca6c5ec362996661a4de0b1af924b94d7234f4f558fea1a31b15a33c52860d8258980273cf5508cb06d126c4aa02f6b
theorem b124:Impossible (0x20000000200082100008000800000000000000000,0x20000028a28a48220820020000000000000000):=k 9 4 6 0x132ecb39ad2640c68140e993eb99d22b
theorem b125:Impossible (0x20000000200080100008000800000000000000000,0x20000028a2aa48220820020000000000000000):=k 9 7 14 0xc37090b419a267bb262a098135207a351826b95cc535cbe609c56c4eab452905076225a59fb18d2e468d9da9332da07a6c2ac4ae715ae718ae16c6c3058a3a643051ac26d380281dc4a46bb26d98bc6ac10c180e53a6b9c0d2b
theorem b126:Impossible (0xa00080100008000800000000000000000,0x20020000028a28a48220820020000000000000000):=k 9 6 11 0x236e52afb2033b6ea5a93ce16c2d06689b5c9ce16d93a5abcc0b462976fd03db38bb0503de93cb9d9ad9a858ad8f46643551a36f0b15c5a57a9e2c9a8cca557883321c3
theorem b127:Impossible (0x800000200080100008002800000000000000000,0x20020000828a28a48220820020000000000000000):=k 9 3 6 0x186832a90995d46fb3
theorem b128:Impossible (0x800000200080100008000800000000000000000,0x20020000828a28a48220822020000000000000000):=k 9 6 14 0x1936c8b93bc19fad2cc7482cab0298262c6a1688dca7848ac469df04caf0352d1234279b202137c8142c0d2b85a1360bb9fae4146a0b6cdae2ee2bf2643
theorem b129:Impossible (0x200080100008000800000000000000000,0x20820000828a28a48220820020000000000000000):=k 9 6 8 0x16b94e5afcd734dc2693336496ab0188ebd4a96a48705daf03cb1f0119ea4d58b7659ee9695205a99319aa7f002794e2b
theorem b130:Impossible (0x200080100808200000000000000000000,0x28a28a48220820820000000000000000):=k 9 6 9 0x4a9d31219677285e53732c84db2cd426d9e05f0367d5de40963edb6446e4c79a4c026d3781d2902acd1b9b38ac1b3e86d37264971503
theorem b131:Impossible (0x200080100808000200000000000000000,0x28a28a48220a20820000000000000000):=k 9 6 11 0xf37fff6fb378e8c9e31e04ec4e7aa59929a0e2ad3ad8ba5b3c366ec61925d98d91d3160cf3303
theorem b132:Impossible (0x200080100808000000000000000000000,0x28a28a48220a20a20000000000000000):=k 9 7 11 0xab679d494501faae369851e681ff7b015a0cf6b9cbb2d903542992f8043875a3e1b148a3afac0b21cac7036f6df66b9c4d9b0d19ea7162d8e43427a7a9069249965c91d3160cf56b82bfa9b1dd780ce07c3
theorem b133:Impossible (0xa00080104008000000020000000000000,0x28a28a48a20820820000000000000000):=k 9 6 14 0x250a58d751e516ef9c5244cc2ec942a2ff16949653f4d17ef9c5a58d46a60f3c9fa4299f305e2be6912d92c19f0d16a90fe4a0eb6db7e1e36de6b2192c50f36cc97d2948a6d4d4b
theorem b134:Impossible (0xa00080100008000000020000000000000,0x28a28a4ca20820820000000000000000):=k 9 6 10 0x1db6df13af1535c9216cd2bc7871dc96e844c96eb37a29d70e7d5c116438d44cf8b24ede87acd522115e6787aad47ad12e564359b3
theorem b135:Impossible (0xa00080100008000000000020000000000,0x28a28a48a20820820020000000000000):=k 9 6 12 0x76857703b6ab4cf13102d62ee60a4b24c583374d501459d57c3d503dc128334ad06c17005c13dd9c5350a6dea992c506b2a699785b319bc56b5b925b5362d721cd4b
theorem b136:Impossible (0xa00080100008000000000000000000000,0x28a28a48a20820820020020000000000):=k 9 6 9 0x426afd58dbf441aab13d55603589e00b21c6dfa58ca0225af5a966a0c7cdf2a937f83e69366b29ae48eb952d7355e97c3
theorem b137:Impossible (0x200080100008000000000800000000000,0x828a28a48a20820820000000000000000):=k 9 7 10 0x1d285f4048016284f0af540484d96aa1205f2428042590d26a8d20fcfd93982628c20c583361a74c7bb00aab0592b2449f35ccd10ca3b143105eab12f86eb6c9dba24099e4d9ecda5a413992cd279c00aab149d03362d4b
theorem b138:Impossible (0x200080104008000000000000000000000,0x828a28a48a20820820000800000000000):=k 9 6 12 0x22dffeffa479f9f6d8e77fdb3dcc41a64566fb4b36ccaad390b48f59ec2f798ae3c566340ccf24b529f8dae66e8ae5510ef6f0f6eca9cc5367f23c0cd4b
theorem b139:Impossible (0x8000200080100008000000000000000000000,0x828a28a4ca20820820000800000000000):=k 9 5 8 0x3136b5ca0a28f847b89a3369b653bfd9aa925733
theorem b140:Impossible (0x200080100008000000000000000000000,0x8000828a28a4ca20820820000800000000000):=k 9 7 11 0xd4d62f1a4af872781290debc4833b2d5f8e482f4434247302c9329323d67975a3fbaa85a959e4821239832cf74b6387c25b65f6c853c739bd3bfde262f42e0797ac8f6598bc68f243ab357af999b3
theorem b141:Impossible (0xa0004018000a000000000000000000000,0x8aa8a48200000000000000000000000):=k 9 6 9 0x157cfe5b3fef4661b5726c92f4bec877c5a8dc295595928732b9285f9695e3a10aea6bd584ad3e5f2c6b
theorem b142:Impossible (0x20004018000a000000000000000000000,0x808aa8a48200000000000000000000000):=k 9 6 11 0x21265de804409b50424eba9a73309509bbed4094cd36a1f00d9cd6cb294bc36cd604f2cf9ea75518446cd11b169bd381a6c89b45b1193e4c2569f29b089a0c36cb089e404f4b
theorem b143:Impossible (0x6000401a0008000000000000000000000,0x8aa8a48202000000000000000000000):=k 9 6 9 0x139d3cd8e9761565b4d924eb3baa1c366e47668e730b4f9e24ab363739ca65d855996caddcd88b55881d9933
theorem b144:Impossible (0x202000401a0008000000000000000000000,0x408aa8a48202000000000000000000000):=k 9 4 5 0x1e936e7481b446c41fa5cb
theorem b145:Impossible (0x2000401a0008200000000000000000000,0x20408aa8a48202000000000000000000000):=k 9 5 7 0x3a752e37af6bf4e78aab19988f52c3fcf9193
theorem b146:Impossible (0x2000401a0008004000000000000000000,0x20408aa8a48202200000000000000000000):=k 9 5 10 0x18a535324da6a17a9d1b4d73d0f8c136e7435bbda5dbe5457de7d0949760cb
theorem b147:Impossible (0x2000401a0008000000000000000000000,0x20408aa8a48202204000000000000000000):=k 9 7 10 0x8c9d2087b439f91a753a3a27cd8aad068adc73f0854f26db5483552532ce9043da87f97d4d39fa4d854f4c02a013d4951e9b0d4d8d4b7381e92bca9f13f4aaf9200e7175912f09b0dbda33bf9e1154a9a29de85e5a04e6e3
theorem b148:Impossible (0x2200040180008000000000000000000000,0x8aa8a68202000000000000000000000):=k 9 5 6 0x4db29da5211a64087b52f11f961b4d21423020d3
theorem b149:Impossible (0x200040180008000200000000000000000,0x2008aa8a68202000000000000000000000):=k 9 6 7 0x189e5125a7e41b5cf897a6041a6cbe55de89a6b9fe49588d159237f96d36069b3461cce939b3996c3
theorem b150:Impossible (0x200040180008000002000000000000000,0x2008aa8a68202000200000000000000000):=k 9 6 10 0x7e44ee04a56ff0676e95609f944ec069ed396d352f139916824ab643e25e34c36669b5061b436851934b3e0d0d224978d30fcb
theorem b151:Impossible (0x200040180008000000000000000000000,0x2008aa8a68202000202000000000000000):=k 9 6 11 0xc9f3f80aa5e34e546854f241890db2a95ed3971971e5951059361ac374e34f68d3a12bc268ce73e7b010ca8ce76f918f9b44fb4b0fcb46084af6a32c128699f3
theorem b152:Impossible (0x201002180008000000000000000000000,0x8ae8a48200000000000000000000000):=k 9 6 11 0x6a5c9388764d1f1c761b1e982a777212cd69319729c739804e72259902e64466c34e84f5a655829de45d56b573afad96b26ab439ed66654a2f5608ac4ac462b294199392e4546412f0b
theorem b153:Impossible (0x201004180008000000000000000000000,0x8aeaa48200000000000000000000000):=k 9 6 10 0x18a64610b568c0c805da58e23ca12940c1a78d8fa22604e125c49ba30a32666983cd96c966cc574e0c1ae447678b2b746cb4683ce8b
theorem b154:Impossible (0x201000580008000000000000000000000,0x8aeea48200000000000000000000000):=k 9 7 10 0x16d9afa9cfdf15f0d72017a678ae4021b3fcfd0af9ee46ce734ce12022b1a72940f46522e04cf99ed4bd686a05db6b8c96dbbb10788779a12c89a6de1035c634cabb1a6ca64de93709d8da24e73949a44f24e6649cb736a6c3
theorem b155:Impossible (0x201000180008000000000000000000000,0x8aeee48200000000000000000000000):=k 9 7 10 0x1c9c4a97394e4513089e24894434d32b912e1a572a308799a3c69aae3359a813d512c899564369801d274c5a5e4b14e54b69bc53764d74b4889ccd69ad2a5f3c26c321b347b40b0669d9bad60c592d2e2b18800e64f3db64e6b12f0b
theorem b156:Impossible (0x220400180088000000000000000000000,0x9ae8a48200000000000000000000000):=k 9 5 6 0xcc8b14f9dbc324d735459933cb4dac226d90c992d9a9e15643
theorem b157:Impossible (0xa20400180008000000000000000000000,0x9ae8a48280000000000000000000000):=k 9 4 7 0x1cd8d9281adceb34d6b9c26f9627651273
theorem b158:Impossible (0x220400180008000000000000000000000,0x809ae8a48280000000000000000000000):=k 9 7 11 0xe4f949781a4cd0b92442192b53196b5a8ab7202766ed0da2ce8b7192d3ac60a4ab72b4830a9381b5cba2f3334c5e655539bb341dad4e6ac9759e0aa1caafd275f17136880bcc9062cd5d9993
theorem b159:Impossible (0xa00400180008000000000000000000000,0x29ae8a48200000000000000000000000):=k 9 6 9 0x5a4c53f6bb3e5aa9d793254f72e069530e60b596a1605d922ce2dd874d9297d5e8c5ca5e34c2e54066990251113b2e06b14e6898b4baca1e01892b25e5eaa6ddd214d643
theorem b160:Impossible (0x200400180028000000000000000000000,0x829ae8a48200000000000000000000000):=k 9 5 9 0xccb2d5a6f5c95c66455e2fb2e11548181cf336598766c599cc95715a463ca8b
theorem b161:Impossible (0x2004001a0008000000000000000000000,0x829ae8a48220000000000000000000000):=k 9 7 11 0x4b4f6c9352eb4452d4cabc4f5425a9933258ad5496d96896a15335d266072879d2241a9f16134c5915082a96656797b4c099aad1ebfcd6638ee7be440098164b756b33790c39a4c95a9659812f5508a8aa43b1ba7d96628b
theorem b162:Impossible (0x200400180008800000000000000000000,0x829ae8a68220000000000000000000000):=k 9 5 7 0x397699295ae68aab09a54da4a066436aab295a9684
theorem b163:Impossible (0x200400180008000000000000000000000,0x829ae8a68220800000000000000000000):=k 9 6 11 0x6572abc19caeb68969bd741ca64cf6a2f4dc84b09a8cf20264344839213d523a104fc491d0804f3224a7e6496d14de2590cd44f426b4cd54b6b8b33899a21d166a0c4a0268ccab
theorem b164:Impossible (0x220002180008000000000000000000000,0x9ee8a48200000000000000000000000):=k 9 5 10 0x84d71aa89c8abd254e4e37cd13b13bb920f951a2e2ee8c9b2d5e3952cf6b910c4b
theorem b165:Impossible (0x200002180008000000000000000000000,0x29ee8a48200000000000000000000000):=k 9 7 12 0xe58ae58a11b25a8abd53ac5923a7049cc24c9d97c964c968330d9027d1aa7792a2d112f4b6481207d3252b64d1623c49a89655dd66b7f26cc36831ebdf28f85a6ce52d404ff2404bd2f5300082912cab1c8119ba0118f3
theorem b166:Impossible (0x220004180008000000000000000000000,0x9eeaa48200000000000000000000000):=k 9 6 11 0xe523a7705a9dc66b9654e319a0ce3d1a2d176683ccc2d921f09b221a2342cc1945a288d516eccd4d50889832399930dae5d284ce3c668cde2e39925d9c29574e516c3
theorem b167:Impossible (0x204004180008000000000000000000000,0x29eeaa48200000000000000000000000):=k 9 6 9 0x956532308e72b74e94496a3a50b22649b5a2c6a6c3e2e554f84b934e84885644ef3f4e422e4302639bc917bc90cc9caa9e442054c06ad3c88e9ce8b
theorem b168:Impossible (0x210004180008000000000000000000000,0x2deeaa48200000000000000000000000):=k 9 6 9 0x1a0cc5861b4af0630e2de6a5f991a7e52aa5d648604cd69de8429d14df65ae3c48d3428266cf12c232c2ab01ac2c9caa968a44d96a1c198e5810e8b
theorem b169:Impossible (0x200004180008000000000000000000000,0x3deeaa48200000000000000000000000):=k 9 6 8 0x65a7b469e648150c89c2acd73bdad2aed4d87ca6c26117b4830699ae80612913e56acab9c96d22ee3107cc2b
theorem b170:Impossible (0xa20000180008000000000000000000000,0x9eeea48200000000000000000000000):=k 9 5 10 0x357558bd5e104fd34d986c9775da50f6a6200d5cb6a731a267699e593b22dc989ce8b
theorem b171:Impossible (0x220000180008000000000000000000000,0x809eeea48200000000000000000000000):=k 9 7 12 0x5a7d324298a2669cf9528e59572aa8b76e2a800e791334e61b68f2adc9c7690662d42901a7314957ca9472d069b54fd523c90584cf2f966f23f02af949841cb12d73a5f558a0925e245c4aeb61a7463856a8242a170be7cd745993
theorem b172:Impossible (0x240000180008000000000000000000000,0x29eeea48200000000000000000000000):=k 9 6 9 0x2f314ca4cd1329266231a0a4a84ad4638206db2e148bb96aa8cd5226432ae8693073a10a0854c8f6992354e6e5e2d44e596c3
theorem b173:Impossible (0x200000180008000000000000000000000,0x69eeea48200000000000000000000000):=k 9 7 10 0x256aae7713a57a036950977956f5b407346b6475b2b248685913c554861c55826c9b2d870b4086a55a234c3688ff3a79a6a227494cb91b24b618f349a55a765a20fb9518c73d5aadd6294222fa1284cc2b
theorem b174:Impossible (0x808200002100008000000000000000000000,0x8aa8ac8200000000000000000000000):=k 9 6 10 0x3736273671e573054ae7345a4ace259a47844d553300096301a041e7a3dcd9fa956e5f60c703c6bb44bf68134c810cbb5f1d33
theorem b175:Impossible (0xa200002100008000000000000000000000,0x800008aa8ac8200000000000000000000000):=k 9 4 7 0xd6c51179c89304b8354a85f9ec2f3
theorem b176:Impossible (0x8200402100008000000000000000000000,0x802008aa8ac8200000000000000000000000):=k 9 6 10 0xd6c2de5e2ca73c35a9c22d79c0d22027da053c12fb6f80273992a2d3985babb722c4a8644e2f28b0da04c49aedbff9ad02f6bbe5aae16af139c2dca2d72212f4b
theorem b177:Impossible (0x8200002100008000000000000000000000,0x802008ea8ac8200000000000000000000000):=k 9 7 11 0x7ce3ce2dc897d2c202c66e1ec94a78c068f375321e373f4e84a79fd74fc21e6c9e2fab42f94d6e90b84ca1b45aed1269757e3c5869d301bd58f309a4ca23db25d5e1635da5b94c33f949987f17a93ae3ce2b
theorem b178:Impossible (0x28000210000c000000000000000000000,0x8008aa8ac8200000000000000000000000):=k 9 5 7 0x1d4c9868f3402761a3dcc8e8810be49141741c3
theorem b179:Impossible (0x400280002100008000000000000000000000,0x8008aa8ac8204000000000000000000000):=k 9 4 7 0x30d6a11725ba335aad45bad2bccb9cd10f3
theorem b180:Impossible (0x280002110008000000000000000000000,0x408008aa8ac8204000000000000000000000):=k 9 6 9 0x7a773c48405d5f28f3c0d6f922cbc6b7285956237948b5ef0364b2dd137826ea4dd0b55fa2e7093a7c9405c423a51623
theorem b181:Impossible (0x280002100008000000000000000000000,0x408008aa8ad8204000000000000000000000):=k 9 7 11 0x65bc7b0d3a0f309b4465824038493a61368879b0de2fd30288cbe5b50447758f081b0930a45f8b1e1d355b459a94465bf3ce7ebc745a43d449a168b579391270361a83a898743049fae2314588ceb
theorem b182:Impossible (0x800020000210000c000000000000000000000,0x8088aa8ac8200000000000000000000000):=k 9 6 9 0x3d5abd112a030d8ae1ecc408cc269cd1e6810b65b03dce1e8386c347b9d19baed36130a99e50623
theorem b183:Impossible (0x8000200002110008000000000000000000000,0x8088aa8ac8204000000000000000000000):=k 9 6 10 0x50df03cc7c0f308e68f742f96eff03c11cf3c48de22a6df3c68b2465e13734559a74d0639255f3feda67243ccaba1a0196dde6454d1a21e703
theorem b184:Impossible (0x8400200002100008000000000000000000000,0x8088aa8ad8204000000000000000000000):=k 9 5 9 0xcb72bf32384cfdb4ccd8cb48ecb4499563922e255c05a2f0b
theorem b185:Impossible (0x8000200002100008001000000000000000000,0x408088aa8ad8204000000000000000000000):=k 9 6 10 0x1eaea3cdcb7342d9387fe501022699223d34bb1e248977d10263c7ca3cf12441658c468bea47c2b1a6743d0c60af41e655b2d5ee0dde8a63c63c12703
theorem b186:Impossible (0x8000200002100008000000000000000000000,0x408088aa8ad8204001000000000000000000):=k 9 7 11 0x452e0045ae0e980d2220c736a65dadd7eb076e273c745ca3cc49fad9f56886b1e10f7257e17693a5dfe932dd6af0819150969d3b1d0d2a1e7b91ac2c148b5244d969a799942a623dc902ade9c53
theorem b187:Impossible (0x800200002100088000000000000000000000,0x8008088aa8ac8200000000000000000000000):=k 9 6 11 0x282993d38af6a49304c39a5cf2ba1b45aeb88d3ea437a7b923e73b19d7491e30d32f2f80346b842b00cbb1c97b9648325970cbf1b672e617159a4d314dab
theorem b188:Impossible (0x800200002100008800000000000000000000,0x8008088aa8ac8280000000000000000000000):=k 9 6 11 0x134019fe0786922c2699f63c3b361b15d869d7b9f165c502f31ab928184d11b6314f8e39ee453e3366aa1c303c22eab67f8f8b
theorem b189:Impossible (0x880200002100008000000000000000000000,0x8008088aa8ac8280800000000000000000000):=k 9 5 8 0x2c69809b254cf08269534f7992a677592638ec11b03b19cd22fc582e773bec6f5596d5e3
theorem b190:Impossible (0x800800200002100008000000000000000000000,0x8088088aa8ac8280800000000000000000000):=k 9 6 10 0x22d16d2fee0a651cc8f45bbccbc587664a9504bbcd262c5f3819b333e2f244f72d5c138b
theorem b191:Impossible (0x800200002100008000000000000000000000,0x808088088aa8ac8280800000000000000000000):=k 9 7 11 0xc4c751d780522dd419c59b366b54773546efcea92ad23cf08c1ec7c444f0996f80532c2f0ecdd4d98298ea1e117f1c5d9edc7b94ab3e09b97cbf0677fced4896bb8c26694a7cc132a7034d867c0de2b1f821bd3
theorem b192:Impossible (0x800000200002100808000000000000000000000,0x8808088aa8ac8200000000000000000000000):=k 9 6 11 0x3d2656b44ecb18f0669b1b995c44f3d606fccf279bbe0675fa7734503b2ed53b831f6cf3840519322b
theorem b193:Impossible (0x200002100808000000000000000000000,0x808808088aa8ac8200000000000000000000000):=k 9 7 12 0x92b3679b48da43a2e38d348fda4f7e08384da99760784b65e38499130194588dd6d9e8b0a4f048a0e2385de8e8f1e11d68b4449a2f1996159767d4ee440606db0648ccd6d1366058ed3cdeeb51f2f561715993
theorem b194:Impossible (0x80220002100008000000000000000000000,0x8808088aa8ac8a00000000000000000000000):=k 9 5 10 0xbbea71ab38eb64bb3fa6836d671aaca26c97d58d12da2d45bb5ab9d365b5ca292faa2b
theorem b195:Impossible (0xa0200002100008000000000000000000000,0x88080a8aa8ac8a00000000000000000000000):=k 9 4 6 0x5e62b15dadcccb09ad7c54958cd6b77b1e3
theorem b196:Impossible (0x80200002120008000000000000000000000,0x88280a8aa8ac8a00000000000000000000000):=k 9 6 9 0x89f4da9d689d24be5e52a10f16a1d38af962a00d08b2eeb2522a65d494558f5277aad97e3
theorem b197:Impossible (0x80200002100008000000000000000000000,0x88280a8aa8ae8a00000000000000000000000):=k 9 6 13 0xc4c033ec784ca66ef32f167be62d08e802699f84a490d028e39aa85369b4406b124269c0e53aec421c305b532f95e81362bb2bac8b5e7698bccfa5bac142b3fc623
theorem b198:Impossible (0x200002100008000000000000000000000,0x8888088aa8ac8a00000000000000000000000):=k 9 5 9 0x7362f4490fa6cb5d6c1947334c108696f4ce6e94f344e1e05c0
theorem b199:Impossible (0x220000100808000000000000000000000,0x8aaaac8200000000000000000000000):=k 9 7 11 0x65ae74169b272ed78f1d398131c952c84721b3547b13b36be0c365ae312578110f8193f5e3e2c721b2d4ab4924c9b0ecb8531a27aac01256260c945ed705acd70818010923560168acf72a4d9676b2982913327e3
theorem b200:Impossible (0x200040120808000000000000000000000,0x28aaaac8200000000000000000000000):=k 9 6 10 0x369500125c330cb95346882cde74892afed00604c66a1e6cc150fa2dd20109d9ed67b538d9dadb3a3f5026e6d9eac1d3c5739229502ec643
theorem b201:Impossible (0x200100120808000000000000000000000,0x28aeaac8200000000000000000000000):=k 9 6 9 0x295c01f29868164a078208e16ca0e42334b34c83803e505685f285f8b010fb2e1400179763
theorem b202:Impossible (0x200400120808000000000000000000000,0x28beaac8200000000000000000000000):=k 9 7 11 0x11b4abb9d1dac72431c8800f34a845d31c886a695b4dd6de5a98acf34a02e8932779accf35e7038cc066051ed0210c8bbdb3981daaf715026c086ab35b5817f973b32cf95b3cf6c971435a0dcef2b258e528883965c510e550f1a9a8adae8b
theorem b203:Impossible (0x200000120808000000000000000000000,0x28feaac8200000000000000000000000):=k 9 4 5 0x453014398a1e6134cb
theorem b204:Impossible (0x200000100808000000000000000000000,0x28aaaae8200000000000000000000000):=k 9 5 9 0x266a8c23abf74e2ed519f3a52186d50a59a495c9798881a4df3833
theorem b205:Impossible (0x201400120088000000000000000000000,0x8aaaac8a00000000000000000000000):=k 9 5 9 0x435d2dc928a61dc58837eb31a1c03fe99629b57b940c26b
theorem b206:Impossible (0x600400120088000000000000000000000,0x9aaaac8a00000000000000000000000):=k 9 4 5 0xacf2f5597cad5c260b
theorem b207:Impossible (0x200400120088000000000000000000000,0x409aaaac8a00000000000000000000000):=k 9 7 11 0x1d4efebc53458a5a9c16305a4c96d14102dcafa9a69341d6da2820ee59fac86d500b2996299d76598d8ae77a0d820e7f44b7c00cc6e54d229053590c96c1377921ccf187e9920268992ce1dfa4826a273f5a5464f0b
theorem b208:Impossible (0xa00400120008000000000000000000000,0x8aaaac8a80000000000000000000000):=k 9 6 10 0x4246f4a704719bd4734e96464f768d15325eadaf12a25e344b3590f8b39a39d27aebc21a2a2d161aca99cd1bf48c9d17e9bbd538a91b76939813
theorem b209:Impossible (0x80200400120008000000000000000000000,0x808aaaac8a80000000000000000000000):=k 9 7 12 0x214a96f9b9a02a14875921b4c53059c09b15b52483692b524bb2d1235f17091a25a55fcb6b92b33b2e16cd113a5e27992d8e1564322ec6fe579965a86381e387980e12d6a25a75b3765c2ea93c168f371d97a0934cb3e4a286b551a75a3cd2c2a1409c910e8b
theorem b210:Impossible (0x280400120008000000000000000000000,0x80808aaaac8a80000000000000000000000):=k 9 7 12 0x2ad71123f8bab24f1e4545bc74f9a33c2699217936cf0e791821d5817790e1979108c9022cd30324f16eb6b3fc44e7802675aed22bc90e2e002542004da980db3ef2631caf70210e8b
theorem b211:Impossible (0x800020040012000a000000000000000000000,0x80888aaaac8a80000000000000000000000):=k 9 6 12 0x72cf72abcb5781835c3a567c6b48c5e649a9996f130b45b500adb639b3fd0dacde921f79623533285a2e0bd6b9d06c96e9206c952038ceb
theorem b212:Impossible (0x8000200400120008000000000000000000000,0x80888aaaac8a82000000000000000000000):=k 9 6 10 0x159da204636a73b5a35d11533484d23dddf579fa5b3fceef2730b8da9df88d4314454d06807083dacb26732b4d9703
theorem b213:Impossible (0x200400120008000000000000000000000,0x8080888aaaac8a80000000000000000000000):=k 9 6 13 0x6cd8a0714b688350f55c2a1f34d459d2673a8eb6a6d7bb776e732a60cd10cd48bb4e118dbebfae1566af314de9de4e97990e8b5daf971c2d21c7341a4746d2f4c8ee3101b4c5f75e703
theorem b214:Impossible (0x200100120008040000000000000000000,0x8eaaac8a00000000000000000000000):=k 9 6 8 0xbce894a770dba34a10c95cb8b97aacb3270900425235b26f804b2e07791aa480c11a68c2b
theorem b215:Impossible (0x200100120008000000000000000000000,0x8eaaac8a00040000000000000000000):=k 9 7 12 0x6afd2f771099a12c08c366a133427b96594ee55f57836a807adb35d6d82704c3749dad9fc5d545e578be799c38430b06f5eecd2131cbb29c993cfb224f1735d264c72e09d66c95b9ed0a8266a6473e6ba2c6bd500c9007504e0986da93701d9623
theorem b216:Impossible (0x201000120008000000000000000000000,0x8faaac8a00000000000000000000000):=k 9 5 10 0x12b54e02acb690f4cf24683cd1c0c36952c826ede2525c08aef223
theorem b217:Impossible (0x200040120088000000000000000000000,0x9faaac8a00000000000000000000000):=k 9 3 4 0x1aac931a3000b8a
theorem b218:Impossible (0x2200040120008000000000000000000000,0x9faaac8a80000000000000000000000):=k 9 5 9 0x1a9264e7461dfca7304f697686d3004cc8433da5439262736498ecb
theorem b219:Impossible (0x200040120008000000000000000000000,0x2009faaac8a80000000000000000000000):=k 9 7 11 0x59b79da3db67c0d026d655e56d9b3d3bd5e7b5381b4abe3f438c36b73ab958edcead1e0d02e4961f16433da473a20dad0b01a65d3854d39ad64838d2b8b8ac5606a138153276592e500e53a6ccd541ed623
theorem b220:Impossible (0x280004120008000000000000000000000,0x9feaac8a00000000000000000000000):=k 9 6 8 0x1f34378947d250b820d65b4c132d6d166b46fa3c7995709858a795906d3af5313539951cbe2fab
theorem b221:Impossible (0x200004120008000000000000000000000,0x89feaac8a00000000000000000000000):=k 9 6 12 0x1834af30941cc52246b3270a02af3db24e320f9a2dae16cbc4c917c0db232e35e8cc5d68992958da04ca9a50c42d1e57f5193c2cd68f820df4a0c1192e9209158f3
theorem b222:Impossible (0x200000120008040000000000000000000,0x9feeac8a00000000000000000000000):=k 9 6 8 0x42b9e82cad2578e4abb0c87c992792cd70835da8009e96190eebb4a249bdd273e5ba3278598d73c3929ebc864b7afa2b2c2b
theorem b223:Impossible (0x200000120008000000000000000000000,0x9feeac8a00040000000000000000000):=k 9 6 11 0x448d3293374888afc8d745fe4ebf205c57e46bd1a327ddfa0724702ebdd303107343835d1735c646aef8c98d10e20138d13301f2a545e21ab
theorem b224:Impossible (0x280000100008000000000000000000000,0x8aaaae8a00000000000000000000000):=k 9 7 11 0x1c9064021393ae41466af5cc8044666b0b8453e01051af3358232539f3460f6563e078d95796324d83a634cf6a30d20c02354064a2cd8b4c4b4b7576ec46ca2abf95182cf9e4d2a0338023
theorem b225:Impossible (0x200004100008000000000000000000000,0x88aaaae8a00000000000000000000000):=k 9 5 8 0x4aca8332bc0896c5fd4e47b4ab6145e66f2022b4648ab21ad55c02b1813
theorem b226:Impossible (0x200100100008000000000000000000000,0x88aaeae8a00000000000000000000000):=k 9 6 10 0x66982c964e98b6e634293db05956991e302563dd8254464fab5caf7ce55625b35e91ded95efa534d592d9763
theorem b227:Impossible (0x201000100008000000000000000000000,0x88baeae8a00000000000000000000000):=k 9 4 10 0x6b917d265e69017726167
theorem b228:Impossible (0x200040100008000000000000000000000,0x89baeae8a00000000000000000000000):=k 9 5 8 0x189021904f9c925010b23279cd3207f05cc97425080ab4e60a05dc91b22aef264e8b
theorem b229:Impossible (0x200000100008000000000000000000000,0x89beeae8a00000000000000000000000):=k 9 6 13 0xa6f3c28b30c9ba6e7291ae550f31bc3408b52f307592cd6c5eac2cd31715d2f1c0b96d6b776502aae0940cd4096558e5cb5da4ccef449b54010336ca3139813a4ecb178299ad8763
theorem b230:Impossible (0x2200000900060000000000000000000000,0x8228248208000000000000000000000):=k 9 7 10 0x332bc0a7c8a987ac041774ab8a0315e2c103ea9c082e719b2fc729551015bd09247235e9099baaaed2adeb598907680f50e00d188d5dae332d8a91e1c9a7f91249345b24008581783
theorem b231:Impossible (0x200080900060000000000000000000000,0x2008228248208000000000000000000000):=k 9 6 10 0x8954bd78941c98a10f4b5c738cc50a529ebe2d36a04bc09cae053def8a86087668b5c8288b
theorem b232:Impossible (0x202000980060000000000000000000000,0x20082a8248208000000000000000000000):=k 9 5 9 0x2341bc2847cd1807c324f2024adc3eda236d667e553709a966350f0e081c9b7a24aeab
theorem b233:Impossible (0x200000980060000000000000000000000,0x200a2a8248208000000000000000000000):=k 9 6 12 0x1d9038710b4f45695bd2b6ae53385252abc4c3a3c4b73062122946a0ac16a1e9545f17f942d3ab155b20cd496f92384af5355aad1665c4d027125eac554aa2eeb
theorem b234:Impossible (0x202000900060000000000000000000000,0x20082a82c8208000000000000000000000):=k 9 6 9 0xc5038a5891615e858ab6507f36579a5471e3325a558224e2be5bd906157d9401588fd4bbc33
theorem b235:Impossible (0x200000900060000000000000000000000,0x200a2a82c8208000000000000000000000):=k 9 5 7 0x8bc9d3d971153752e590ab30ab8b3264955a02a90bccd508c2b
theorem b236:Impossible (0x200000980040200002000000000000000,0x8228248228000000000000000000000):=k 9 6 12 0x6651eaed9fee81e9eaf9097434cf24e46ae45b634e44a705aa93254c8dceeb452bdc994af89ae5c9713688f80c7231eed326658e4d69f01854c5e64f8ca559b31cd178335b1c44f1723
theorem b237:Impossible (0x200002980040200000000000000000000,0x8228248228000002000000000000000):=k 9 5 7 0x58d6efca4ccb6ade3485dded952412a6c2679783056ab2e4a5fa4a819e2e4e142ccb
theorem b238:Impossible (0x200000980040200200000000000000000,0x822a248228000002000000000000000):=k 9 6 12 0x44d73f94ab3383258327ca4c705ce4192d3263bae537545c5a2c950da6d867241f4129dcd9da8cc270c9269e5e0c1201f6ad6535c723
theorem b239:Impossible (0x200200000980040200000000000000000000,0x822a248228000202000000000000000):=k 9 6 11 0x6db34da5514e048013454df978ac987249b6d53a0566500ed369a20cec104953b2a66db6c91bb2e9513b26b5c656b28084b
theorem b240:Impossible (0x20000200000980040200000000000000000000,0x20000822a248228000202000000000000000):=k 9 6 11 0x29264e7824c8a9b9db254c209146d376ba0d56a6ff308547271a0159228fb9c66eb019509535b75994e70769a1a8d17c8a24883a26e9aa0dec932d0b58278a49a33
theorem b241:Impossible (0x200000980040200000020000000000000,0x2020000822a248228000202000000000000000):=k 9 6 11 0x52d4d729db4c722a6f434d96b5827195c8201bad73e49d2e85bc04a649e132c9a743d117a9d92d6eb60806eb60a49d93
theorem b242:Impossible (0x200000980040200000000000000000000,0x2020000822a248228000202020000000000000):=k 9 7 11 0xd3676f96a9d3b731bb8da6a0f56adef901c91468a006b978a499a508c6c9302d036d1a9228cd3535860e438fd33b66905f134d9af833285bae5ac3066521c6d3506db40fcae39228e89d93
theorem b243:Impossible (0x200002900040200000000000000000000,0x82282c8228000000000000000000000):=k 9 6 12 0x172ca23a4d27cbb65306fe4a011c284c5e650bce7b7f975e157f647d5816b9112cdf287be46b6272e3284350addcc49152ebb4ff3078884232cab
theorem b244:Impossible (0x200080900040a00000000000000000000,0x822a2c8228000000000000000000000):=k 9 4 7 0x99abd338cc0f7cc71cb502b43
theorem b245:Impossible (0x200080900050200000000000000000000,0x822a2c8228800000000000000000000):=k 9 6 9 0x1e69cd748334636d8aa611605bcd64916e5e650a8729a055d93a4820600d9395a064c553186a3
theorem b246:Impossible (0x200080900040200000000000000000000,0x822a2c8238800000000000000000000):=k 9 6 8 0x56484344bec80e5227d0cae5343924405d2f1e0813a08ce2ba5b2ea5c903e80962b47cca9410170a8c070cd36a9013e6849315aa7025ac103eabf5f502e838d0b
theorem b247:Impossible (0x2020009000c0200000000000000000000,0x82aa2c8228000000000000000000000):=k 9 4 6 0x4edccd0fd418a455a24a849e65480b
theorem b248:Impossible (0x202000900040200000000000000000000,0x82aa2c82a8000000000000000000000):=k 9 7 11 0x46792c58ac5eeb72aa9c4910bd1caa003e595350818a455d97f919ed57955961b4d4181eca0c2ad9686fb518f372b60814635a261884a48dd4e098be192cd13a5e96d32580cd09480b120aa915603
theorem b249:Impossible (0x2000009000c0200000000000000000000,0xa2aa2c8228000000000000000000000):=k 9 6 13 0x2323529138e46b31e81c950c9992bcd6b7331dd729021bc41312b99210a42933318e409b235e8fc79910c50c33e832c66c2b10831d0da681e238b
theorem b250:Impossible (0x200000900040200000000000000000000,0xa2aa2c82a8000000000000000000000):=k 9 6 9 0x8cf1e8b6409b2751a11c59537196d43c68ca17c7a704103eab6c91f84e3e2c72735c765993
theorem b251:Impossible (0x2000009000c0020000000008000000000,0x8228248228200000000000000000000):=k 9 6 12 0x62f8a00981d24ca2b15a5372988a364f9ee856e0f19b25cb74e9e87e9ea2ccf380158d68da855d749da678e17af0be4a874b8332866235c82b931f2a35485664c5d4da023
theorem b252:Impossible (0x2000009000c0020000000200000000000,0x8228248228200000000008000000000):=k 9 6 10 0x4c520d922e185a010cc1255ababf4fab15662801e2b3285d31ac734b74fa91ae6c5d4d2a34d0d9823
theorem b253:Impossible (0x2000009000c0020000000000000000000,0x8228248228200000000208000000000):=k 9 7 11 0x42cd7da2d112e5da4af721fdba6875b6b86372baa6672346a79c9ba457cae48d70351ded23ccc2be78eb4b36d21ba734c4992404562d5a01348662a178be15a188dd6b160cd378399a333cad4b
theorem b254:Impossible (0x20000090004002000a000000000000000,0x82282482a8200000000000000000000):=k 9 6 11 0x566b56698510acfc5f3b27ce94f00d6a97a7519964ea94cb9aad1604a21374a9d0806c934af3c241a55928d3772a81d54cdd2c48a16699c57a3
theorem b255:Impossible (0x200000900040020002000000000000000,0x82282482a8200008000000000000000):=k 9 7 11 0xfcba6686f65972d9baad45a5cda1661ad4729510af485118562b47f3330e1455a0d5284c6f0b46fca62861678a0615badf14469a4faf039a8d8ef4502999572342f421562c0dcb55ba173c5e00a51eb3
theorem b256:Impossible (0x200000900040020880000000000000000,0x82282482a8200002000000000000000):=k 9 4 6 0x6361835948c31b950c31a35eb3
theorem b257:Impossible (0x200000900040020800000000000000000,0x82282482a8200082000000000000000):=k 9 7 11 0x246ed76546ecced646810576b0c8a91a26197b59903c180d728c62655ed0707acd1685354a3741ad60a005060dd34440cb830aee6eb0c03e501e158269ba7581441b4ca681f29d214e16c9c2906ccc6b
theorem b258:Impossible (0x200200000900040020000000000000000000,0x82282482a8200802000000000000000):=k 9 6 10 0x39da0fe0569aa68053ad0ac055ba6b814f164296ccc7facc0aea424d168515091070ae91fdaa46f9a75b7290333b5b50ad1da852b385a64660fec180c0b
theorem b259:Impossible (0x202000900040020000000000000000000,0x2000082282482a8200802000000000000000):=k 9 6 10 0x6cb815660129657d344333a6b8ca9a8d1245766465096b5571aadb71ad0708e50e20b9d73850fca66ef35cee966744e335942d068b54beca0db6e8581603
theorem b260:Impossible (0x20000000200000900040020000000000000000000,0x20000a2282482a8200802000000000000000):=k 9 6 13 0x2a69a546c8b6e8580ec6db7cad0755242864ace88731597ba548d6f9cca080b8a01d2d7a71756198a2a41e8da956e842573
theorem b261:Impossible (0x200000900040020000000000000000000,0x2000020000a2282482a8200802000000000000000):=k 9 7 12 0x4504e9e0684e9a802b748003d069daa475350baf8689a916ed3477b559a0f945493452f6d93d1ab32b5501a8dae6a34286b42b32b5423a5c6859a559b528da2d46d73f668a496654e0add3d40109832314b377054c57757b
theorem b262:Impossible (0x200000900840000000000000000000000,0x8228248228220000000000000000000):=k 9 7 12 0x15ae71dbb44620d3204f43b7580482c982ec408cc1400cd541807ae3d40d95b9e7ba1bd8baaa6f2895d664f5aadd40d09f968356a489442170d3e0290903470a1eec91fa52864f7ef75a12d4b
theorem b263:Impossible (0x2000009000c0400200000000000000000,0x8228248a28220000000000000000000):=k 9 6 10 0x3b40813158b5eb34c33025a78acc45af5e2d02fcb6c9ad8666729b0dfc6a325d1b24f9374adbe32cd927cfbcc46334cebb646032d084ca6f8f2b
theorem b264:Impossible (0x2000009000c4000200000000000000000,0x8228248a28620000000000000000000):=k 9 4 6 0x8cb1432af8c9d22d0c97c7d5b0
theorem b265:Impossible (0x2000009000c1000200000000000000000,0x8228248a2c620000000000000000000):=k 9 6 11 0x75a02786452330c28da2c14678bc0c5d36d51c609c18464b535a11ebd57be29d619b0d172b
theorem b266:Impossible (0x2000009000c0000200000000000000000,0x8228248a2d620000000000000000000):=k 9 6 13 0x34d8a19db8949219bbcd11afc963c4dd529f568dde658451b35fcb31aaca26f58ad71abbcee9e315e48ebbcf2ba57a0a6f1c557597bea96b
theorem b267:Impossible (0x2000009000c0000000000000000000000,0x8228248a28220200000000000000000):=k 9 6 12 0xd57020543b853b57a0ef3401b223aae166804f545c17a020588067005693341901ecc69b8288986404147adc909a25eba80fc2fcb
theorem b268:Impossible (0x200002900040800000000000000000000,0x8228248aa8220000000000000000000):=k 9 6 9 0x3295de6e2f96827685296d98155f8e76e53d206ca0aae8b0ced2a900654b6af15e94f024183
theorem b269:Impossible (0x200000900040800000000000000000000,0x822a248aa8220000000000000000000):=k 9 7 12 0x3ad0a0ed8183157280b401900078ed0a7c95683aaf934aeb544d37cd5615be5c6cb5ca5aa7003c1aa78fcc85f036285c50e479969b42e8ca45734493309e4d3569078319b59c183159ded93c579228e53d5c32c4e76cd619a238eab7ad4b
theorem b270:Impossible (0x200000900040000000000000000000000,0x8228248aa8a20000000000000000000):=k 9 6 12 0x72394a473cc955169341b85151b3e58551d50ad11195583f2f93b34198143e5896838b9d675598c86e0f628467b35e6e0eab921cdc6f9abf78b535a9799a3f92ac32ee9926cc1a13
theorem b271:Impossible (0x202002100840000000000000000000000,0x8228a48208000000000000000000000):=k 9 6 9 0x32af049768508ea6a7226b0deb9499029793cd92bc23fd44b761b1b9c6488298bf515a45258b028ab
theorem b272:Impossible (0x8200002100840000000000000000000000,0xa228a48208000000000000000000000):=k 9 6 10 0x1500808994898e7460910963dd3345a00573950b32c5532e00991eaa031553d0057e3
theorem b273:Impossible (0x400200002100840000000000000000000000,0x800a228a48208000000000000000000000):=k 9 7 11 0x6592f392a71d10e747e92a815ccd693348a84b1ce1723638ec6285a2da6a1e23b244206b226d374bb7704cb264641989775c8dea2ad49511301be9619adc202719226ee9cfa8a84b1e76bd5a7ae7a89723
theorem b274:Impossible (0x200002100840001000000000000000000,0x40800a228a48208000000000000000000000):=k 9 6 10 0x1a7c566a0da92e749f0dcd9345a3b1addf97ab1e6796ee194c8f3ead334584643c7ad88368a913f5bbcd825c0ec76ab779d00fcb20b9ad12605168fd3a5f4751d28879e73
theorem b275:Impossible (0x200002100840000000000000000000000,0x40800a228a48208001000000000000000000):=k 9 6 10 0x3722b42b09a3cdce96157c22c268f0062c64c205d942b727a7a807e33cbd2101cc69735abac76b01e68ab91581f5373c6634bbda80d6aebc5ebec6b731e79cfcb
theorem b276:Impossible (0x280002100040808000000000000000000,0x8228a48a08000000000000000000000):=k 9 5 7 0xab440c89b83cce056679f2526af94e979c0d5bcdf38006aae422eab
theorem b277:Impossible (0x280002100040800000000000000000000,0x8228a48a08008000000000000000000):=k 9 6 11 0x1535d6cfdcb5675817990ccf9dab03b3cb919965b25f65c79c568bb2c86ee4899d7cb578274aced40ebb6ab1e78fcba2619357a724abe7a2a48f089d96cb4eb35c1b6d5660f2c0b
theorem b278:Impossible (0x800200002100040800000000000000000000,0x88228a48a08000000000000000000000):=k 9 6 9 0x558a592655875faaa9d739802cf89ab64bd1f365aa930eb6af1a652a4f75b2c26a664b3ac16911d35665ce585aa5643448ebbad56268b3baec8171753d062f702783
theorem b279:Impossible (0x200002180040800000000000000000000,0x800088228a48a08000000000000000000000):=k 9 5 8 0xd4869dee052ac1663cf12cb5851596993aeeb153a32e26b1e268134183
theorem b280:Impossible (0x80000200002100040800000000000000000000,0x800088228ac8a08000000000000000000000):=k 9 6 13 0xeb808b9a7cf1cfd75bfa506bccd3a5ce589d9c4ddfa986f93bdaa28a7ed1288bd599cb372473be29e46405897d94a02649d0eb4c80c5923
theorem b281:Impossible (0x200002100040800000000000000000000,0x80800088228ac8a08000000000000000000000):=k 9 6 12 0x1ed01a6a04d86036478a1e2c0671786406cbd761c8e662953c0bc894021e4019e765b67a64ebbaf92d4246599324d8d7a6eadcd8699628e4091e33
theorem b282:Impossible (0x2000021000c0020000000000000000000,0x8228a48a08800000000000000000000):=k 9 5 8 0x236c04eebb74b09cb25926ac0e483498143252d28ab
theorem b283:Impossible (0x8002000021000c0000000000000000000000,0x8228a48a08820000000000000000000):=k 9 5 9 0x9b4801ea922f2c0eed44ad4b4c298a48f0a489833474d4b4d4b4a
theorem b284:Impossible (0x2200021000c0000000000000000000000,0x800008228a48a08820000000000000000000):=k 9 5 9 0x94f506d721ae921b5ca69a0d3a726a927d92193292e432deb
theorem b285:Impossible (0x202000021000c0000000000000000000000,0x800028228a48a08820000000000000000000):=k 9 5 7 0x3692c979016c903cd23c86634c4e5e6652431ee4b9c92badeb
theorem b286:Impossible (0x2000021000c0000000000000000000000,0x820028228a48a08820000000000000000000):=k 9 6 13 0x4a5381903c932786d7a781c86b2562c1c53975c33fcc91a9d777ca4e9a880307996d2660deb61e201d5c9e3a4a2c644c004269ef803575913
theorem b287:Impossible (0x200002180040008000000000000000000,0x8228a48a88800000000000000000000):=k 9 6 8 0x5b700f21a279b67fa629013baeb2d7ab35244c7bfa648e88bdd7a5b26afa3d595c81a6ca272226f96af0b
theorem b288:Impossible (0x200002180040000000000000000000000,0x8228a48a88808000000000000000000):=k 9 6 11 0xd9a8c63e92d3c8570becddfd9c2d8f59660142b4c899a6b9a6de2c26ac86f9720f77cb70799cb1b25d95d759c18ab0325de44ca92b
theorem b289:Impossible (0x200002100040000000000000000000000,0x8228ac8a88800000000000000000000):=k 9 6 10 0x1d6e9f81d6a57c95a23c07543089ae78031b2e4f40dae5d590c88c354f9764088113f5418562a0429c2c5245ae586735b245a5723
theorem b290:Impossible (0x280800120040000000000000000000000,0x822aa48208000000000000000000000):=k 9 6 10 0x2ad1a017354809cf0ab4c8b0db075e011e8b5ed5e84902dc643155212649b49f1eb15d624d5e053818ad522ac4b
theorem b291:Impossible (0x2200800120040000000000000000000000,0x8822aa48208000000000000000000000):=k 9 6 11 0x3d540917b9abd2d38da69c6654f5200b6d243d6669d02c4acd429ddee15cbdf2e979bd0d5e80b71fab8bc9872f257414c4b
theorem b292:Impossible (0x2008001200c0000000000000000000000,0x208822aa48208000000000000000000000):=k 9 5 11 0x224b40765c62b9455f50ac570c1a92e15c3df8036bde94e14c6e4e170e62eb
theorem b293:Impossible (0x202800120040000000000000000000000,0x208822aa48288000000000000000000000):=k 9 6 10 0x1710b4a940110c73add4809ce45fa89311a5b6cf01a1c717e207867490dae4c66802db3ce2b8804deb45b24012795683
theorem b294:Impossible (0x2008001a0040000000000000000000000,0x208a22aa48288000000000000000000000):=k 9 7 12 0x5409ddc96ad1c306672a0425a832dae301eaaaa736a42c51510ecbacb9d2f7a727e6d0a2d19529438de80d8d2165bd00998f13d35c60b79b82de6f67b05ae341fe594b368ab31a02654e94550010072a047266a8059a53
theorem b295:Impossible (0x200800120040000000000000000000000,0x208a22aac8288000000000000000000000):=k 9 5 9 0xb409a71cd977966153b4d4d8bcabaa4fd1a24090af4d2996debc68c643
theorem b296:Impossible (0x280100120040000000000000000000000,0x8a2aa48208000000000000000000000):=k 9 6 10 0x1cc003971f69930790d640730c45f23a81b8fd255021824cb681372d2672643391aa7b90abe5c6f23589b920625c2d6ca9396eb4096986153714b02c1f295eaadce05967423
theorem b297:Impossible (0x200100120840000000000000000000000,0x88a2aa48208000000000000000000000):=k 9 5 8 0x2d46bd26425965080674ab469c9c2dd6398027813
theorem b298:Impossible (0x200100120040000000000000000000000,0x88a2aa48a08000000000000000000000):=k 9 7 11 0x2af5432f377aad727a57901a4e42ac7204ef234d921da80cead6eb026939623b52bc7263a939990b20374a03aec80c09c2c33abd38de0a07758e4cf191e694326978360f6a9cd1838d683268956e4c4b
theorem b299:Impossible (0x2000401200c0000000000000000000000,0x8b2aa48208000000000000000000000):=k 9 6 12 0x1122206a4ce03461b8822c54401c8a197cecbbc464b73461986d11c560d81b93043825fd20731cd14d001c71c0f51cb8e1992910011c8d61c960909a7bc4456ac0ecaeb
theorem b300:Impossible (0x200040120840000000000000000000000,0x8b2aa48288000000000000000000000):=k 9 5 8 0x962bea649b2817a5706cdd80369a546501ad63b4a8401f0769428a2db3901bd7a3
theorem b301:Impossible (0x200040120040800000000000000000000,0x8b2aa48a88000000000000000000000):=k 9 5 8 0xd6caf3cb01eb71dad9f759ac9f02cf3ac891c005d15ac069ed319b3220da61ca0603
theorem b302:Impossible (0x200040120040000000000000000000000,0x8b2aa48a88800000000000000000000):=k 9 7 13 0x899da147a16d51494acc9ea6f8077272dd6833db8986e253f20341e97592523816085146a4db40fc431350e968302608ad51ea68a025779de7b76a02b62d0e4d9a2d168371bd6036688e0b893d2895bdec3
theorem b303:Impossible (0x200000520040000000000000000000000,0x8b6aa48208000000000000000000000):=k 9 6 10 0x1a15856a9912265c725a648b9c89112d425b0727a4abd942763d6159972a2aa1102ee441bd7ea2cf572624e72f79505783
theorem b304:Impossible (0x200004120050000000000000000000000,0x8b6ae48208000000000000000000000):=k 9 5 8 0x37384a52a241175d27087803d2548822d926b529c9637deebb5b243cc2b
theorem b305:Impossible (0x200004120040000000000000000000000,0x8b6ae48218000000000000000000000):=k 9 6 9 0x2d4d86b47b85ee44a7b973b2c5392db2e79a0bd28035ef60143cc863b63215db1521404cd845497bc4815032e76af7851a932d6eb0da04c2b07858b071e603
theorem b306:Impossible (0x202000120040000000000000000000000,0x8b6ee48208000000000000000000000):=k 9 6 9 0x352e71501e290c9689634aae4229c80c594cf16d5ebf5720de25dd62af5a9023b1684680b689663
theorem b307:Impossible (0x200000120040000000000000000000000,0xab6ee48208000000000000000000000):=k 9 6 12 0x18ac272f7a06024b5a0dc4b1da25dce4b9c8909181a890a80c2bf2f72471da03b5123d081af738c5212dcbc47bc56aaab758b02856e8c05e43b51e1812ccb
theorem b308:Impossible (0x282000100840000000000000000000000,0x822aa68208000000000000000000000):=k 9 5 8 0x4c883ee09ee20cf6a00660a108cda8306796344c881512a27f344b598e4420c8b
theorem b309:Impossible (0x202000100840020000000000000000000,0x8822aa68208000000000000000000000):=k 9 6 11 0x21617419321a5c1a0a250108cb68d5a9500c09c68a5c2ae9485029e4508019520e14b6f0c01e62f6e053052b4481c0b919ed722db024740a84b
theorem b310:Impossible (0x202000100940000000000000000000000,0x8822aa68208020000000000000000000):=k 9 4 6 0x8412031081974fe5da81d2b
theorem b311:Impossible (0x206000100840000000000000000000000,0x8822aa68308020000000000000000000):=k 9 5 8 0xeda01b578b93265544c128cd12dc2a06719127103
theorem b312:Impossible (0x1202000100840000000000000000000000,0x8c22aa68308020000000000000000000):=k 9 6 10 0x97bd8932c54352c542c9d13151009e185132212b1a1f38dadcc62711264e42ad0d198678bc537019aed320908ac8d1c703
theorem b313:Impossible (0x202000100840000000000000000000000,0x108c22aa68308020000000000000000000):=k 9 6 10 0x2245448128390f5827862b204a799e446d97388819ed41204092a832869911038c89264420e18d0ebe555a1c081b402883cb1a38e4b
theorem b314:Impossible (0x200080100840200000000000000000000,0xa22aa68208000000000000000000000):=k 9 6 9 0x4c857d201a3c01ee78e005982459e4f2dcdea07af57dcd33a42c22a5af780e0b4ca65d94066c0c07b92e093a4080645822ce2b
theorem b315:Impossible (0x200080100840020000000000000000000,0xa22aa68208200000000000000000000):=k 9 7 10 0xf2ddf13aeacf315c024c501689823ae1b15c70a6ab54b4481f86c57e1816a34528022b83a74a45674acf06b729bf5132d4f99d78e9658837ab1e007da434e8466362b9d414570c29ded13c052c4b
theorem b316:Impossible (0x200080100840000000000000000000000,0xa22aa68208220000000000000000000):=k 9 6 13 0x39aeba158a029ade4ac5d0755602a302cb6c51d0968aacf0051dd40304a068364a093307c0d8adc98242bcb04f002b41ae375b6a1cd1f850835684e259d6a5c3c0396a03760d3
theorem b317:Impossible (0x220000100840000000000000000000000,0xa2aaa68208000000000000000000000):=k 9 5 11 0x944a772a181e01360793260944952733269dc679c4f8e0b326447a550c4b4ca951deb
theorem b318:Impossible (0x200800100840200000000000000000000,0x2a2aaa68208000000000000000000000):=k 9 3 3 0x16a278301eb
theorem b319:Impossible (0x200800100840020000000000000000000,0x2a2aaa68208200000000000000000000):=k 9 5 9 0x18a37a25cfa38199d18a232da178df3cd17abccc9e94867148b54fd640c4b
theorem b320:Impossible (0x200800100840000000000000000000000,0x2a2aaa68208220000000000000000000):=k 9 6 10 0x1967835d515e114c6642b5665b50e358b44f14f98ad44a0c19896d973881281e28de2a87da87341a3c4682f8cf5310d18c9217a53c581e812d4b
theorem b321:Impossible (0x200040100840000000000000000000000,0x2aaaaa68208000000000000000000000):=k 9 6 12 0x1cab42a8346a3a681203ee0c12d9227c227a893f41d65344f51a1c9bad85a6464ab26096a1334c2668c2bf4dd6a58ae9d40d3865429e95d1ed81b6c418900d2b
theorem b322:Impossible (0x200000100840000000000000000000000,0x2aaeaa68208000000000000000000000):=k 9 5 9 0xa54a650e69f974e25c305c69e8980d35503a5665dad86049714e5ca74eeb
theorem b323:Impossible (0x200000180060200000000000000000000,0x822aa68a08000000000000000000000):=k 9 7 12 0xc86429e904dbad54568674684b5a87daa045e64724f8b959a193b33951c8c068b20ca08b3c47cd160f906419d2dc975c5559ad3e1541e19e244c17a3261940d1703e4734d3b9a2d17dd9296e3
theorem b324:Impossible (0x200000180060000080000000000000000,0x822aa68a08200000000000000000000):=k 9 6 9 0xf9a2f240c2aa95518554d414c53820f542961858172bc905aeded9e0e8906800e68d4b
theorem b325:Impossible (0x20200000180060000000000000000000000,0x822aa68a08200080000000000000000):=k 9 5 9 0x3921b41954f4e93c98e2738b32604e5bae3c66c16c37c88d16ae75bd57c90a723
theorem b326:Impossible (0x600000180060000000000000000000000,0x2000822aa68a08200080000000000000000):=k 9 5 8 0x117b6f901711058a543d05264c1681311c582d266116da6723
theorem b327:Impossible (0x80000200000180060000000000000000000000,0x2040822aa68a08200080000000000000000):=k 9 6 9 0x10368a76a338b0222c2d10c38b9019026a59cd7c9937a30ccc072208c02605865f33491dce332ce5409eb3
theorem b328:Impossible (0x200000180060000000000000000000000,0x8002040822aa68a08200080000000000000000):=k 9 6 9 0x14932c02991be6ea0b03e64619c0193ad522ce56568847c5c8d567255945e0baf09b1319a75cd3a381b6c5516674e491e66ca8fd0d5c5b53
theorem b329:Impossible (0x2200000100060000000000000000000000,0x822aae8a08000000000000000000000):=k 9 7 11 0x189755a78911e27c2a529c621cb1552750a7194af11fd54a78512b99b9333755aee9e0e310158365c087910e325be02b84b8ea037014cd633e7300352d16850b8b487b4d5acac4256a3
theorem b330:Impossible (0x200000104060000000000000000000000,0x200822aae8a08000000000000000000000):=k 9 5 9 0x18beaccf14e84643628aa140a5ae49c0820cc691f871e4474a3
theorem b331:Impossible (0x200000100060800000000000000000000,0x200822aaeca08000000000000000000000):=k 9 5 7 0x4a543302b12e70a5add707652b150a28c2b8becadfc15365bb3
theorem b332:Impossible (0x200001100060000000000000000000000,0x200822aaeca08800000000000000000000):=k 9 4 6 0x5482adb674b4a0321c08ba503bb3
theorem b333:Impossible (0x40200000100060000000000000000000000,0x200822baeca08800000000000000000000):=k 9 4 6 0x5e6942bf9f03cbb36543e55470f8b
theorem b334:Impossible (0x300000100060000000000000000000000,0x4200822baeca08800000000000000000000):=k 9 6 11 0x3124383a7838c54ab5b38b1883d6e2a7943a7396713409ea8dd2b05c11704e6ccfd5d9ea944009b965b56f3502644ece2e0a3
theorem b335:Impossible (0x200000100060000000000000000000000,0x4210822baeca08800000000000000000000):=k 9 5 10 0x116f13b08ba6a8f56adfc249ea146667941c3c1469b542570caa5716f9419e5473cd0b
theorem b336:Impossible (0x20200000180040200000000000000000000,0x822aa68a28000000000000000000000):=k 9 6 11 0x2a893a5d7e921596a0e68f958e6470210b067160c9e9c4a1acb73265348e65829c9f2d077365bcaf96e364d5ee711c1739d3a11f7651221e20ce86cbc78111be2d5431123
theorem b337:Impossible (0x200010180040200000000000000000000,0x2000822aa68a28000000000000000000000):=k 9 7 11 0x27321c4e71ba02ea33e7a9ba8a553e62335c3cd36894ea5ee68ac90bf4c9ce9d4e4c36a572db7c43e4b3641659a2ea066c32c871abc85546297381249852d2c790804887a915f2da90b0ca01206743
theorem b338:Impossible (0x200000180040600000000000000000000,0x2000823aa68a28000000000000000000000):=k 9 6 10 0x206c732f83f04863a2d02481240e132e32ba1d2655038a1a26461941836db2c650a6e20b51967009f1c5499626de0b618ad0fcb
theorem b339:Impossible (0x204000180040200000000000000000000,0x2000823aa68a28400000000000000000000):=k 9 5 8 0x1cda58622769542c930c55462b6582382f11e1d32c8d173040309923c9743
theorem b340:Impossible (0x200000180040200000000000000000000,0x2000c23aa68a28400000000000000000000):=k 9 6 11 0x1a9a2810789ed5472b07f96e9d399213a74e84650352a18e714a30ed752620053118e443032c782a20b2c3c1c80da0df992c02666005319a7c80a4e3a1b93
theorem b341:Impossible (0x200000180042008800000000000000000,0x822aa68a28200000000000000000000):=k 9 5 8 0x7cc14e687850f14510680d069d68cc16b4d3ae6b1a
theorem b342:Impossible (0x200000180042000800000200000000000,0x822aa68a28208000000000000000000):=k 9 5 9 0x727c256a6193ee74d504639cd1e578b9582e41664793627c35a85b8069a75a331a
theorem b343:Impossible (0x200000180042000800000000000000000,0x822aa68a28208000000200000000000):=k 9 7 14 0x564b2c32cc733e610275747378b6a6192cc73a184630cad119a6da3c14aad38b9cc8d89be46b4489f346021f6cb3683543323a6ad3be732c8afb8fb7cbc582c7f7aa27ced11b011dc33368566d11dad37c9d000248d4b
theorem b344:Impossible (0x2000001800c2000000000000000000000,0x822aa68a28200800000000000000000):=k 9 6 10 0x409c58a6575c4d4d2686d3e62c73a1956118eb217c112f0e2d89966b273759a0e2e6b6586422b599acd050f4b
theorem b345:Impossible (0xa00000180042000000000000000000000,0x822aa68aa8200800000000000000000):=k 9 6 11 0x233e5c78170d43d888c03d36f908acb1352d3996da3995d436dea9ab8b348136a6795a086622d10b4a26abd5c9509abb655017a58ad43d6840d6db54a6b
theorem b346:Impossible (0x200000180042000002000000000000000,0x80822aa68aa8200800000000000000000):=k 9 5 9 0x32a2d43e9e548cce6cd066e9f2396619e243e9f84b4fc816dd7652bf1623
theorem b347:Impossible (0x200000580042000000000000000000000,0x80822aa68aa8200802000000000000000):=k 9 6 11 0x13b5572a878407b6786cc5239b41070c77651660155c8030b2a3cad696b4c06d09a193cb
theorem b348:Impossible (0x200000180046000000000000000000000,0x80822ae68aa8200802000000000000000):=k 9 5 7 0x1ab849b5006d11f1719559a5a79941d0d1a3c3a5c169b554e80b4123
theorem b349:Impossible (0x200000180042000000000000000000000,0x80822ae68aac200802000000000000000):=k 9 5 7 0x139400b539e20cce919e2ed46698a1995251a19f34a0b655c88cb6ad391d73
theorem b350:Impossible (0x220000180040002000000000000000000,0x822aa68a2a200000000000000000000):=k 9 6 10 0x7b5574f5c9186d320a64605bad25048536aea969be4cb92d4e30c56c8d474b51b980a6678fa1a5a0eb3edd58d4435a986a1c79952ccd0cc84b
theorem b351:Impossible (0x200000180040002200000000000000000,0x2822aa68a2a200000000000000000000):=k 9 5 7 0xca2547d596fec4630c32d5d38548b812a1ad3c509bc454cb3c584d03e64623
theorem b352:Impossible (0x200000180040002000020000000000000,0x2822aa68a2a200200000000000000000):=k 9 6 9 0xc865998805b2146f9a0e3a523ce01247969be4ab88c13230a6f900adcb3c4d5a6dd1d56b35cad5771c837e3f0356eb7438f670b1712b3845bf155683
theorem b353:Impossible (0x200000180040002002000000000000000,0x2822aa68a2a200200020000000000000):=k 9 5 9 0x74d93f4d9a61cb7951290a34cf96197cd918654b4da6f5745ac4e6a405711d675883
theorem b354:Impossible (0x200200000180040002000000000000000000,0x2822aa68a2a200202020000000000000):=k 9 6 9 0x192a614326952408d32b411a5a6d0cd0e768524ea302e329c0c89d89988ce9744d36883083
theorem b355:Impossible (0x20000200000180040002000000000000000000,0x20002822aa68a2a200202020000000000000):=k 9 6 13 0xa502e6340ba9e473961965afae08f160fbac5e2e8097f96bdcfe5fb94704b9fcb7cf73c92cc16b5f5cf2e238c897acc32d7ab1409016994cf935c89793cb1083
theorem b356:Impossible (0x200000180040002000000000000000000,0x2020002822aa68a2a200202020000000000000):=k 9 6 9 0xca2569414360a295ce33539d1d81ed1be8130f4b0c8509270c6e5057cb61e2f1e272ae32c7d2f09d13
theorem b357:Impossible (0x2000001800c0000200000000000000000,0x822aa68a2a202000000000000000000):=k 9 7 13 0x9b4b3838b0b5217d0c6b4da8b8b46bf2f29a982708c6e1d22b5c0551f096994d3ae251bb3048d29f168506ff2d0609a5e2e6b15c3dd20d9226d018507384a238e0bac803a0bc29735c7432c86d26dc4f494b25d171623
theorem b358:Impossible (0x200000180040008200000000000000000,0x822aa68aaa202000000000000000000):=k 9 6 12 0x1b68b05688e32b4d534304f97849b7c846b3a52ac20ae9b74e03acd1ff9d1f1635d2f94375d2f162c9ac16db016d73ace8f00510681c581451a3354d1d06e16e3
theorem b359:Impossible (0x200000180040000200000000000000000,0x822aa68aaa20a000000000000000000):=k 9 7 15 0x56c928033215badaa15bb4aa51850242a89e13c5c383185b7ae22559c2a8c869d386711539511f90d04694604e5506a8c29d2e00afcb09b490a0105f13964b4b4b0301e2d463f1723
theorem b360:Impossible (0x200000180040000000000000000000000,0x822aa68a2a202200000000000000000):=k 9 6 9 0x4b64f98a85047393ef8b4315a3d139cd0466830cd288c52ad0755ea6898b92a34bd2a16e4e2c06a8a1b650503212f0b
theorem b361:Impossible (0x2020001000c0020000000000000000000,0x822aae8a28000000000000000000000):=k 9 7 12 0x1d36598dc56a0825ef1c15aa482466451d4d8eebc72d76c378dac5ba6b9c31015e264fa5060d79911d264a070aa78ae8719e10c626da141af335cf49978e0809f65005725990a2920e2cab
theorem b362:Impossible (0x2020001000c0000020000000000000000,0x822aae8a28020000000000000000000):=k 9 6 10 0x33301b2a0f9c70c939b201ea186bb63864618cfb24310240dcb49a79a26bb54b21190674b40f752503a1b6444b329b223323580c127c062920c2b
theorem b363:Impossible (0x2020001000c0200000000000000000000,0x822aae8a28020020000000000000000):=k 9 4 6 0x1c8ef42bb89650c55c9c423
theorem b364:Impossible (0x2020001000c2000000000000000000000,0x822aae8a28220020000000000000000):=k 9 6 9 0x44f0807c158e654896192d8bf1648ab0607430cb9505275038f18016090478c239e29f30a623
theorem b365:Impossible (0x2020001000c0000000000000000000000,0x822aae8a2a220020000000000000000):=k 9 6 12 0xe6b6b01e4b28bf70190146e949a54e0031050f14190046395da0c1c85743c50a711d3a46a1687140351b6626b97692ac56a80650ed21588d4b
theorem b366:Impossible (0x2000801000c0020000000000000000000,0xa22aae8a28000000000000000000000):=k 9 7 13 0xff4934304b33c513f09670bc146eb6b14ccea689e01f70ad26a8dc9183baf570c8aa1e905344c318beb82413e26b2b628643d49a8ae69e29f724e9248c50e069342f7234d0c46a5e2d0c28a85ca72950f4d06035cf8cd0d2b
theorem b367:Impossible (0x2000801000c0200000000000000000000,0xa22aae8a28020000000000000000000):=k 9 3 6 0x1f37972d2f0a808
theorem b368:Impossible (0x2000801000c0002000000000000000000,0xa22aae8a28220000000000000000000):=k 9 6 9 0x4ed4e1f036e17b35693b539e961b446cbc7cb0b685315a834ba18ad3e76d653e743ecc9e7cd2c2b9ccb38f95a1147c0a6a3
theorem b369:Impossible (0x2000801000c2000000000000000000000,0xa22aae8a28222000000000000000000):=k 9 5 10 0x1131c7c850523b88d36a912880a682862b44e7ccc6f89a61b670b2dab403f154f0a08f4b
theorem b370:Impossible (0x2000801000c0000000000000000000000,0xa22aae8a2a222000000000000000000):=k 9 6 9 0x1b334299a3a7480e86ea0715ac3040fd2d698207e1629e3cea16cb850122806bb7ebc00a6a375b2e07e2a5468614cb3c5e99475e324787cc2b048569623
theorem b371:Impossible (0x2000001000c0200000000000000000000,0xa2aaae8a28000000000000000000000):=k 9 5 7 0xb6f0106a6374f0cc8dfc34bd1c2a2786238b55b779e729c985734ddf24e471a291703
theorem b372:Impossible (0x2000001000c000a000000000000000000,0xa2aaae8a28200000000000000000000):=k 9 4 7 0x34a6850c6f9f196daaf941c718d667cb
theorem b373:Impossible (0x2000001000c0002000000000000000000,0xa2aaae8a28208000000000000000000):=k 9 7 13 0x19b6b6916754b75f1bb8df26246b8fc4b3619b696f1f74e40aa26634abd108b4498d3aeac8649c2fd48f8a54e07acfd52b9242b23af0d4c7ea475e40cc68ae33061530a629b4946d8465c5d3c5a143acad4b
theorem b374:Impossible (0x2000001000c0020000000000000000000,0xa2aaae8a28202000000000000000000):=k 9 6 11 0x12404522a2c968b2455a2dd6ee207ab15e576bd454470ab59232c92540ce2846ab529250cc9387f8d3ba547590af1759a27a9f6e8ba744eb6e9d420c6b
theorem b375:Impossible (0x2000001000c2000000000000000000000,0xa2aaae8a28222000000000000000000):=k 9 6 8 0x68542d62e2a1803428ca159560d97ecbe689b8c66a9fa58cdc4c614c968b8e648298562306cb8538a53a74b8f598ad1384e8079eb42547c656230a703
theorem b376:Impossible (0x2000001000c0000000000000000000000,0xa2aaae8a2a222000000000000000000):=k 9 6 10 0x246b1653a6966b403594d928ac5aa2d140d7885f4a94e19a2d5349259580c5710a6a0c81849f3edfb8c2a61588d4f
theorem b377:Impossible (0x200000100040020800000000000000000,0x822aae8aa8000000000000000000000):=k 9 5 9 0x286bd77501aed3e4702b31bc33212786175b6fb9d3a912031e4b2898cd008dfc628d683
theorem b378:Impossible (0x280000100040000800000000000000000,0x822aae8aa8020000000000000000000):=k 9 5 6 0x4e57bdabd286b980347cee6a2c41a02d0473
theorem b379:Impossible (0x200000100040000880000000000000000,0x8822aae8aa8020000000000000000000):=k 9 5 8 0x92353c49b47e211824f9f5eaa07c052751de727cd1944cf3012b
theorem b380:Impossible (0x200000100040000800000000000000000,0x8822aae8aa8020080000000000000000):=k 9 6 11 0x1769f383e5958bb503daf167423be668ee62b11005b8a78b7c88ea8075badea81b0cc44001d933c9e5d99268679e2cc6b172ccf21378bdc9d05984d2ca378ae000f7334d48075813
theorem b381:Impossible (0x200000100040800000000000000000000,0x822aae8aa8000800000000000000000):=k 9 7 12 0x13be54e98305061d724c61db37cc207a0527a70a09ab571a925379a77b852927c1963b856d580d0a1102e303df2c52cf16e457571f01cb41acaa4d5f80aeaba9ae4140c33aa2a8609720a81b1573
theorem b382:Impossible (0x200000100040000000800000000000000,0x822aae8aa8800800000000000000000):=k 9 6 13 0xa9a80e917b720665cbab01ae7f8fd7d7869dc120ccf2878e6d5c4d6244d0eb9bcdc222aad13a781e2935b15d0e73a4e5a5609e28bdb80bb38bab1a1481f4386c4c3
theorem b383:Impossible (0x200000100040008000000000000000000,0x822aae8aa8800800800000000000000):=k 9 5 9 0xd9d3f09732c02726ce16b90261a336cf06da95c119d0d15aaa8288b
theorem b384:Impossible (0x200000100040000080000000000000000,0x822aae8aa8808800800000000000000):=k 9 6 11 0x246cae55722bea80537c61d81e52bf262903e8617c9c007cf384b304d105205a3331b2c6bd17c35557805344c8b
theorem b385:Impossible (0x200000100040000000000000000000000,0x822aae8aa8808880800000000000000):=k 9 7 9 0xdb72858d4db495ab166562492d5f93a1aa458eab961e0b66035d586d5d54b35ce26d955958b1a85317f5403ad19aa4923fb4689f00e0ed9bcdbe751d078d58df668aa47b964ed6263340233aac8b
theorem b386:Impossible (0x204000181000200000000000000000000,0x8228248248000000000000000000000):=k 9 7 13 0xacd534e4c29a85fdf6ba742504c01a668849aba4f4ecb4abe9099a0f574b95142113039b8d43ed6d9c9980ddca93d1b973974b16250cb5a1830590cd4985b746634c8134e55e0190b698e48cb
theorem b387:Impossible (0x1200000181000200000000000000000000,0xc228248248000000000000000000000):=k 9 6 11 0x7a56f4a0063cc681e2e5134c35a55e8ccb55a600225c6d3381ba5e8e46ab7af19ac5b8d3a5bcd2a0065c356acc743
theorem b388:Impossible (0x20200000181000200000000000000000000,0x100c228248248000000000000000000000):=k 9 7 16 0x14f969048b9eaf944c72e5263455ac5284c6e6892005a71a4fd263f4b968adc36705fa5288adc366935bb8a9d68c818e87c9b210066307e8cc98e0685eec3629005c81ba3422cd964c7a738d495cc50d95c0916b8cbb3c2723
theorem b389:Impossible (0x210000981000200000000000000000000,0x2100c228248248000000000000000000000):=k 9 4 8 0x1499faa8988c892859adc1a3
theorem b390:Impossible (0x202000981000200000000000000000000,0x2101c228248248000000000000000000000):=k 9 5 8 0x2a81d8ab20734b164ce8873458c5759267a325adc2bfd27cc99e9be60e836663
theorem b391:Impossible (0x200000981000200000000000000000000,0x2101e228248248000000000000000000000):=k 9 7 10 0x1a9cc993cce10a9ea4980c4a7a931ca4a860d8dcf53a793cab5cea7468a64c72dce183e6a068968eb2540392e19a006332f52d4eaccb53a8a992db4811b99b0c694a1e3d4609262c370374e6003521166f16a457518c2723
theorem b392:Impossible (0x200000183000200000000000000000000,0x2100c228a48248000000000000000000000):=k 9 6 11 0x14a55690e30c4394a4c7801d065ba66853506e0c8a194ab11059258f230c870c8c150a88e67ca60c85444177cd269002743
theorem b393:Impossible (0x2000000200000181000600000000000000000000,0x2100c228a4a248000000000000000000000):=k 9 5 6 0x54994863b4db3c3e9b6705a264624e19064a3
theorem b394:Impossible (0x200000181000600000000000000000000,0x200002100c228a4a248000000000000000000000):=k 9 6 11 0x565684b0194225e5059a58e2482879991d668111c6235436df2dc4a93114ab7105cae0d95c29fc8cb9591c96888d66729948932aed26c314395a0cdf12accb9159c1813
theorem b395:Impossible (0x200000181000200000000000000000000,0x2100c228a4a248400000000000000000000):=k 9 5 7 0x934cf47912994b332aa6fe931d8d16ce8e8919aa8d1059a4c7514d82f438e4b
theorem b396:Impossible (0x200002181002000000000000000000000,0x8228248248200000000000000000000):=k 9 5 10 0x5666bc0da0dd2bb792d680f4bf57370854b58b39ce91d649a230c4843cd144b97900ccb
theorem b397:Impossible (0x200040181002000000000000000000000,0x822a248248200000000000000000000):=k 9 6 10 0x2934bb7a4d92eea92c4f898276fc6eb85d84ab5d4c069cf15a0bf5277ad00ee849824e9d2a28fb58518d3682cb4ebd6759fbce81e1ad3f329a7792966c2992d13920f4b
theorem b398:Impossible (0x200080181002000000000000000000000,0x826a248248200000000000000000000):=k 9 7 15 0x11d160d6f56922fb0640b7ce1761b24bd4df0c6034535b636a94aded46316609b0f813248a70f31ed629ea304ba362b9bac40892966c29ccd4184c07a59cd6a93c53d5e20356b04b566395c2d2d1b93
theorem b399:Impossible (0x201000181002000000000000000000000,0x82ea248248200000000000000000000):=k 9 5 7 0x5595dadc9a759b633ca804a7301a2ca7c96b0063
theorem b400:Impossible (0x200800181002000000000000000000000,0x92ea248248200000000000000000000):=k 9 6 11 0x2840a83a492db1c53b5bbdc9e592589c9744b5000e1915b29515781a7bbd9408d5f4ac67580d3af2d4e9d6ac2522ba2e1ea69311abaca2d656b4075b2b5663
theorem b401:Impossible (0x200001181002000000000000000000000,0x9aea248248200000000000000000000):=k 9 5 6 0x845ba275ed4203444f025a8f10baca813e000eeb
theorem b402:Impossible (0x200000181002000000000000000000000,0x9aeb248248200000000000000000000):=k 9 7 12 0x50d0adabae562ba0252589f135ca8f23ee44a4e91c8ab59b85b5381adb56ba5f2922d00eb315d972eebc9a54a26a4f24f3e3905624d32ec0251507d26e938dab47ae4a64c490616cae5e964b97ce683e941660b409b4dcdd863
theorem b403:Impossible (0x200002181080000000000000000000000,0x822824824a200000000000000000000):=k 9 5 7 0x3438eca5448973014e954f0a4a7cb32fb283cb0603
theorem b404:Impossible (0x200000181080000000000000000000000,0x822a24824a200000000000000000000):=k 9 7 10 0xad04fde1ca2681c6d1106178a2c348b26b715933b86583cca6b01f2f29978056a94a0382c12a02fb1bb3949931731be5966684988d4ba5c210a7d57d98661ff280c417f912e62c74b54aa8186580d3252617c3
theorem b405:Impossible (0x2000001a1000800000000000000000000,0x82282482ca200000000000000000000):=k 9 5 9 0x14925ba15026d2d9000705f644ba002f456332
theorem b406:Impossible (0x200000181000800200000000000000000,0x82282682ca200000000000000000000):=k 9 6 13 0x128b356d816556ab61c7bca4ab02bef1c1d0b108545875638a683558c42a85c930c9735caaa1e866963e4603
theorem b407:Impossible (0x200000181000800000000000000000000,0x82282682ca200200000000000000000):=k 9 7 12 0x2546ff946efcc3214c3277e54ab8e89a00c991b0d3459a687290a166e886c90c68c9a41e0eab2583d98436ab0eb9b1c120c160839832483ec0938db44a232c136ec59976723e18a9f272fc9c85381d54cda25570fcb
theorem b408:Impossible (0x200000181004000000000000000000000,0x82282482caa00000000000000000000):=k 9 6 9 0x7e6423620a428c1414a8b59643982c17960b416e958f0b79b542ba544cb6c9716216b391f0d126297c5a18383cb4418852782e1f2812cf420889b8dc242683
theorem b409:Impossible (0x200000181001002000000000000000000,0x82282482cea00000000000000000000):=k 9 6 9 0x19344c5ab4c93f4662574b382a80f9c558d36f293149b0c1a37356b0e2082c16e1e59ea526b45123
theorem b410:Impossible (0x200000181001000000000000000000000,0x82282482cea02000000000000000000):=k 9 6 12 0x65afdd8221c325a6695268c8d52e7ea98d93670e7cb476065a3237180db3c30782d0ab1a9624f15c947c215866b526837e96849d56aa97d5c2f6b2c91354d842683050859226a3
theorem b411:Impossible (0x200000181000100000000000000000000,0x82282482cfa00000000000000000000):=k 9 6 9 0x16456860765ab434d0c16838e146ea4a3dafb24451b59da00cd983436241b8d506c99aa00eb5a2c83250c5f0ee6a84045c968ff44aa45ad4b06b69d4166dd94e98b5ae1893
theorem b412:Impossible (0x200000181000402000000000000000000,0x82282482cfb00000000000000000000):=k 9 6 11 0x234d849d46fe7b30944b85351a8c3a4180d83f048a276cd146c78014c48d95386268cb62c46a11484de18624528b2b2a219d8f54cba5def0c82d6b
theorem b413:Impossible (0x200000183000400000000000000000000,0x82282482cfb02000000000000000000):=k 9 4 6 0x196aeb7ad739a6521694669d55ac0883
theorem b414:Impossible (0x200000181000400000000000000000000,0x822824a2cfb02000000000000000000):=k 9 7 12 0x28d225d7561d32d423f35cc0a26cb50814ee685015099649610a743226e304e12a509b6d54b260b5ad54580ca191341d656fb3b2ad416735050c8ba11464b61947c5ab5e696b51b34c5a1d4b
theorem b415:Impossible (0x200000181000000000000000000000000,0x82282482cff00000000000000000000):=k 9 4 7 0x51be50a970a8f6b956b860ab483
theorem b416:Impossible (0x200080901000800000000000000000000,0x82282c8248000000000000000000000):=k 9 6 11 0x26684041a949256dfae13d98a76b35c9705e2a8e3fd3174bc76ad0b16958b12a0a780f146be29b31606a5973
theorem b417:Impossible (0x200000901400800000000000000000000,0x82a82c8248000000000000000000000):=k 9 5 10 0x1ea795272627c9520e7e48196d429cbb531dd7f92bed26c0af068b96df43
theorem b418:Impossible (0x200000901000800000000000000000000,0x82a82c8648000000000000000000000):=k 9 6 12 0x62870ca6fc562d08f215aa4aa1ab5633333fa47860cbe556210735541ed7f93487229fe4e98bd4df2137599d283c567890ef88f0cb9ac4bf5ec99679520e7b9c1e5aa50603
theorem b419:Impossible (0x200000901000202000000000000000000,0x82282c8248800000000000000000000):=k 9 6 9 0xdcea98d8b94dca13d6b15d387354a0d528aaba039a8dc0b5aa50655cb3844fa4e8de6ae4f9e0d5402d48c49acd2cdd68d09081246a3
theorem b420:Impossible (0x200000901000240000000000000000000,0x82282c8248802000000000000000000):=k 9 5 7 0x2ba71511bf5a6d12e03c1e8dc20e2d6d70c5ee4d3f548e173d415213
theorem b421:Impossible (0x200000905000200000000000000000000,0x82282c8248842000000000000000000):=k 9 5 9 0x6e4c8237ef11a03c1c6d9a2a5e93cc66e48990cf82ece0cab84cf81294312e970213
theorem b422:Impossible (0x200000901000200000000000000000000,0x82282cc248842000000000000000000):=k 9 6 12 0x21dbc46e9eea924c01e0c120791e323050d3f2cd70574237ef5ac3c324daf966fbaa4e8c4b4215609d3cd75795a21982d6f54c89ada9e6cb0aa82801c33
theorem b423:Impossible (0x200000901020000000000000000000000,0x82282c8248a00000000000000000000):=k 9 7 12 0x1c9f2a4fd70bb36a01ba733eea083307dd40d56f5795967aa005f6accc1699eea08c8abb9a8049f0e14045456a941241669bacb9159664171aa19c2e4d3f5729304be0e53a7c5d3e962432eead6e8bbf8d0b
theorem b424:Impossible (0x200000901080002000000000000000000,0x82282c8268a00000000000000000000):=k 9 6 13 0x1ed84ab842b510b1144224c29e2bf3d52e3179a380be58a1368911689550259a80a63984b93415bf30e74a24fae10bd43b3
theorem b425:Impossible (0x200000901080020000000000000000000,0x82282c8268a02000000000000000000):=k 9 6 11 0x395c866c160fd490f1a862eb8da6412f8c44ab442bc1ee66f31a6332d52c5fc021c622d7918c6698baf03c1270cf56928d0f465c457ee145af2b
theorem b426:Impossible (0x200000901080000000000000000000000,0x82282c8268a22000000000000000000):=k 9 6 10 0x564962bacd24c8c1314b62d153fca19ba702e509f9073d1aa763e188b44995a9efb5e93c63c46a9f0cc1303f2febecf9653b3
theorem b427:Impossible (0x200000901800000000000000000000000,0x82282c82e8a00000000000000000000):=k 9 6 12 0x764891ea824293c2a798d1c300cf835ca0f861de12ecd9773e0c9e6b1f3c8183f2d52a962f736ab43cc1a1645dedc5423a62d5245d2c0f14c60da312d20f8603
theorem b428:Impossible (0x200000901000020000000000000000000,0x82282c8ae8a00000000000000000000):=k 9 6 12 0x92a350ba5e18a8775af286ea9423178aa0566a18fdd99f0cd2eab5a164b509e10f442f866c483018ad66ea2192942f818b426ad95cfa76501fd3b3
theorem b429:Impossible (0x200000901000000000000000000000000,0x82282c8ae8a20000000000000000000):=k 9 6 10 0x1976ed41c850fca8607774c3210b766e3e58689d9002b2a0c9935e00d321d9b33e1c207556ac12b487e57086073519e40e1c51a87c3c376683
theorem b430:Impossible (0x200080103000800000000000000000000,0x8228ac8248000000000000000000000):=k 9 6 11 0x12690e6f8c49ae5852a9d237a52192d3efe5d130555900a64a598aaad2b84c1ed4751544e87c9066a898978c1ed484aaacb1bb3
theorem b431:Impossible (0x200880103000000000000000000000000,0x8228ac8248800000000000000000000):=k 9 5 9 0xab41681dabb2e1d9904ab182d46a5cc52ec01638ad5682d4658dce0a528d0b
theorem b432:Impossible (0x200080103080000000000000000000000,0x8a28ac8248800000000000000000000):=k 9 5 8 0x2cd2c3701e2b93b7c5720e6012bf3c14763
theorem b433:Impossible (0x200080103001000000000000000000000,0x8a28ac82c8800000000000000000000):=k 9 4 7 0x11293653a592402b187856342
theorem b434:Impossible (0x200080103000000000000000000000000,0x8a28ac82c9800000000000000000000):=k 9 6 9 0xaa9b70b168b06992d724a51d8c16980c97159e503849b949e62519e2786a3fe7890e5290c688b5ca2b79ae7154a51a1789538570cd9aac51f714a57020830bd291bc10869813
theorem b435:Impossible (0x200080101000c00000000000000000000,0x8228aca248000000000000000000000):=k 9 6 10 0x2b2e141d0aa8a26237cf3a95a3b8c29d29b76215b434191f52a0958b81c301b8b03c5d249a14e874a14d20a12d4b
theorem b436:Impossible (0x200080101000800000000000000000000,0x8228aca248400000000000000000000):=k 9 7 10 0x891e8e5dd56b13504d2e2ad92f19eeaa5c6a714c15333de1925c1614c2b55a35c26c1352110dc679ec85f07d812c17531493e0b219d78c0d3ab1a67ea0fba659310936741d874c26ab32540d5a10b3
theorem b437:Impossible (0x200080101120000000000000000000000,0x8228aca248800000000000000000000):=k 9 5 8 0x22798bf4674c489f0106bb3b1dac50ad3ae0ec1541d8d6b42
theorem b438:Impossible (0x280080101020000000000000000000000,0x8228aca348800000000000000000000):=k 9 5 10 0x4bfc8e6225e2ecece849936756ca590a679aa3ad8b25a24f103
theorem b439:Impossible (0x200080101020000000000000000000000,0x88228aca348800000000000000000000):=k 9 7 12 0x426d4b9b522bb334d9e296b69a1424ba60bb043056a6251a12edca5a6a6233a3059d0099d62a6a279dee139c2569295588eb71c049929ac91c6e5e964930d7a2943a649805cc94bba178911a14cf2e3d1b93
theorem b440:Impossible (0x200080101080002000000000000000000,0x8228aca268800000000000000000000):=k 9 5 9 0x276810469f18610b3722e43815d284be962b5474b1dd790915aa33e6b993cf99cd2c2b
theorem b441:Impossible (0x200080101080000000000000000000000,0x8228aca268802000000000000000000):=k 9 7 13 0x52a0c4082c7269617964a81432a88ac46f92d1032a8e1992e285329a1441e56caa34a942b62eb224510321e2c7ae4878329a5953ae4b9f59d60368f23599f9e737482969ce42828a301a960903c3705cad2b
theorem b442:Impossible (0x200080101800200000000000000000000,0x8228aca2e8800000000000000000000):=k 9 5 6 0x3cd51cbc2568068138675eaf1c59c2499cc0d0bb566f84b1a2d5bf8603
theorem b443:Impossible (0x200080101800000200000000000000000,0x8228aca2e8a00000000000000000000):=k 9 5 8 0x18b3c5cf0e00ad51c925050b11d61cc5603b3
theorem b444:Impossible (0x200080101800002000000000000000000,0x8228aca2e8a00200000000000000000):=k 9 6 9 0x106c12de15cb3d356b3ac56a8c42c42f15091380299d31ea9300c0af6cc956b01da9dfc35c904758029873
theorem b445:Impossible (0x200080101800000020000000000000000,0x8228aca2e8a02200000000000000000):=k 9 5 7 0x5ca26076b830382b5f4ecc5692fd325d6efc466ea8780d62e06b10539e65b408fde0643
theorem b446:Impossible (0x200080101800000000000000000000000,0x8228aca2e8a02220000000000000000):=k 9 6 11 0x850176071c6835685b80aa14d0075dcd9ef345a76afb62a18850db119c4d81bf3719662975cb30ce48db5683914850c719662b065723418afa8eb0a643
theorem b447:Impossible (0x200080101002000800000000000000000,0x8228acaae8800000000000000000000):=k 9 7 13 0x92babf35281c24ebb5629735a0480e19a3141592dd60eec2cfd0018102ac73903854345dc65981d44b158c6d199284d821668ae4e46c0ea0af2b06a853659b6d7638c080b5550fb857c3058b
theorem b448:Impossible (0x200080101002000000800000000000000,0x8228acaae8800800000000000000000):=k 9 6 8 0x17203759c6d63e146d022734b96788b01728b3f84d2dcb0416b905680d19e4dc007720b1e9d0f53402b
theorem b449:Impossible (0x200080101002000000000000000000000,0x8228acaae8800800800000000000000):=k 9 6 10 0x1e79beb138e53b538bccf32df4b9daf35cb61e0f66bc4d4a81cad1119d0e53cb42b99a9c064b35cca519b0d729df192df0b91bd514c48de8683
theorem b450:Impossible (0x200080101000000000000000000000000,0x8228acaaea800000000000000000000):=k 9 3 5 0x4ae13ed42cae0a3
theorem b451:Impossible (0x800200002101080000000000000000000000,0x82a8ac8248000000000000000000000):=k 9 6 12 0xf573e284b4eb02e49a629ee7e9649d23d7ce5f3fda470e4978d9f162c79b25e8e5e3a1b258d9cb914d172b32d73eb57a831724b9dbec0669888b02783
theorem b452:Impossible (0x2200002101080000000000000000000000,0x8000082a8ac8248000000000000000000000):=k 9 3 3 0x9cc73102093
theorem b453:Impossible (0x200000200002101080000000000000000000000,0x8020082a8ac8248000000000000000000000):=k 9 5 6 0x2722371980d4491e24d399aad7d3c11611616e5a8
theorem b454:Impossible (0x80000000200002101080000000000000000000000,0x2008020082a8ac8248000000000000000000000):=k 9 5 8 0x1ab1eb20a45a73f5055a7a7a6d8a6395e2c5e160376986e5faa1d4828a3
theorem b455:Impossible (0x200002101080000000000000000000000,0x802008020082a8ac8248000000000000000000000):=k 9 6 10 0x13939a9dd66af772ce681394d9e2b030e73ea9cd66df166af360e5fd3b7daed0209711a071608d71e9113962348b19bed51e53
theorem b456:Impossible (0x2200002101800400000000000000000000,0x82a8ac82c8000000000000000000000):=k 9 3 4 0x9ce2e4e39cbf3
theorem b457:Impossible (0x200002101800400000000000000000000,0x20082a8ac82c8000000000000000000000):=k 9 6 10 0x348f3c133a91c479e062fd5cfa522f50220e4bf5418379be5d8e550f65ec6e9724c92ac199623ce2baccaa0c1b2c5709d7c3
theorem b458:Impossible (0x200002101800000000000000000000000,0x82a8ac82c8400000000000000000000):=k 9 6 12 0x1d315c218b7ab26906b8fa35b671e2d685a24e96016e94959e186b62b5ac56a9395a3ac890b99a4785316435501b256771fd02ad6ecc564f1572fd5060d7275873
theorem b459:Impossible (0x200002101000000000000000000000000,0x82a8ac8ac8000000000000000000000):=k 9 6 10 0x2c40b44c443d4d16d7eb87af0881b77244f4bf5226142d9e28f6b0da4acce73a4e5a8e5761135c83c34acf29780766d6c3419a91765a796221a8c06ed20c2b
theorem b460:Impossible (0x202000101800002000000000000000000,0x82aaac8248000000000000000000000):=k 9 6 12 0xb5a22a0a05bcae35e6099360436684b5da596223803273b4cb88c142f12e96b0f599ed6047a4c1689a0e62a035cd108ff315d695825853d516ee44cdd6012bd4aad16b42483
theorem b461:Impossible (0x202000101880000000000000000000000,0x82aaac8248002000000000000000000):=k 9 5 7 0x7ae54524dc5ba21e25790d2be6991763d55611e4ae3288623ac8d296a5703
theorem b462:Impossible (0x202000101800400000000000000000000,0x82aaac82c8002000000000000000000):=k 9 6 11 0x1cc28cf3e06d05a21a51ed2a42461176379a544c8ad3690f22262cf6aac51c703d490d7045b1508023
theorem b463:Impossible (0x202000101800000000000000000000000,0x82aaac82c8402000000000000000000):=k 9 7 12 0x64832ef65a942cc8689d888b74b10823c6815fa4c9678439fab81a68b648b495e8c56574f0475c9f0df792b3c08a102ceb32444c03af7287b8eebb5d3b933dab7d9c164ae90b5da6462c405643
theorem b464:Impossible (0x200000121800000000000000000000000,0xa2aaac8248000000000000000000000):=k 9 6 13 0x150aa48adde87dac9fd7dd5536db4527c08a78932d145aec70dd0f331eab56782c8639a9c200b951393932708569362a492a0767b50aa1c247b3c1603
theorem b465:Impossible (0x220000101800000000000000000000000,0xa2aaae8248000000000000000000000):=k 9 6 10 0x32b4c9c20784599159e72c347c304ad744793348f661558c09d245bd9d86393264304bed1a104a05aa5d8e288923d068b3322db43f195fad9fc70c4b
theorem b466:Impossible (0x200000101800000000000000000000000,0x2a2aaae8248000000000000000000000):=k 9 6 9 0x18a071581a301ae56781abe04625a2c27d6060a2312d4bb513d2b44f569ec2e4c62a8dc2b5c99ec0508e32e12a0643
theorem b467:Impossible (0x200800121000000000000000000000000,0x82aaac8a48000000000000000000000):=k 9 7 13 0x189050efb5d270f027294c28c2aa32685544d19a2ad4281eb34a218a97081ad9d28636b053175b911dbc801325163b00100ad460a60288e6b678adad698ad9c822072e46d026e455baf0683
theorem b468:Impossible (0x280000121000000000000000000000000,0x8aaaac8a48000000000000000000000):=k 9 6 11 0xabe7323a12df062c6ab6101ce6130d82d50ce142e72b595aa851e9c4dc601246adf23409bf3e5365134666925f1c0c86e3a49af8e721c1498ec6646a5c3a623
theorem b469:Impossible (0x200000121000000000000000000000000,0x88aaaac8a48000000000000000000000):=k 9 7 11 0xeb81182f9578543163e5dbcb982c1d309b39468809b5d8e091f3da812c704032ad57e8061c186f9485b597066b707865b78a508865c9cf9c062372f72f358895a41b409acda2ec6397236513b046c3
theorem b470:Impossible (0x200800103000800000000000000000000,0x82aaae8a48000000000000000000000):=k 9 6 10 0x2e685efb54053333382ba5298b774d9d0b503353b989aa205674ed508869d59db9f268815873060e29319962aa1d3f40a75d13153ef57b00a643
theorem b471:Impossible (0x200800103000040000000000000000000,0x82aaae8a48800000000000000000000):=k 9 5 8 0x1e9ea4934e6a05d296859631491d6852e5441cd29ea8aa56a3
theorem b472:Impossible (0x200800103000000100000000000000000,0x82aaae8a48840000000000000000000):=k 9 6 9 0x12851ceb423a6d701cd06a9e595bdc6ecc26fe4caa98e60f5acb2b7a8c14c4d2d34afd52bea69684b
theorem b473:Impossible (0x200800103000000000000000000000000,0x82aaae8a48840100000000000000000):=k 9 6 10 0xa9f24567e44bc4a8cd438e381a4ae750439a789212b9c0a28cd5c6692009290d46e22b467d9b50ee8c5406ad47036e6c00e6e3fcf6546b421c53
theorem b474:Impossible (0x280800101000000000000000000000000,0x82aaaeaa48000000000000000000000):=k 9 5 6 0x653210a7c8d54e56208b74b115e4a5c119ad83e0643
theorem b475:Impossible (0x20200800101000000000000000000000000,0x882aaaeaa48000000000000000000000):=k 9 5 7 0x126e9308d69ad6e6e5d9d17af35b19ab1620c694
theorem b476:Impossible (0x1200800101000000000000000000000000,0x200882aaaeaa48000000000000000000000):=k 9 4 6 0x354a2ef81290e5e09d3174b702704663
theorem b477:Impossible (0x200800101000000000000000000000000,0x210882aaaeaa48000000000000000000000):=k 9 6 9 0x2365d4429d8f951c2b18b384d4466725a47c205b074e18ec645966188d8cb2c5a2c464c603ccd9e182059d93fcfe4065c25b83b1b07d1927f6b534e2558d56c50458626a18eeb
theorem b478:Impossible (0x282000101080000000000000000000000,0x8aaaae8a48000000000000000000000):=k 9 5 9 0x357db0dc86e57495670e69888bcc99ece54c434e26bf08ea423
theorem b479:Impossible (0x202000101080000000000000000000000,0x88aaaae8a48000000000000000000000):=k 9 6 11 0x1ed60bb4187de38643561e3305d510630530031622642c400b110c09c64ce4cdacd64698eebb1a64623335c9655e2480d201a8d0abec9011ed3263bb2579c64ab22dcb
theorem b480:Impossible (0x202000101000000000000000000000000,0x8aaaae8ac8000000000000000000000):=k 9 6 9 0x6beae5f2b4d009cccb84d0e5a912f32080ab1c91fa95e1540dcb11a257ad069ea8cf06a14dd48f4188c2b
theorem b481:Impossible (0x280000101080000000000000000000000,0xaaaaae8a48000000000000000000000):=k 9 4 9 0x286883ee6772b3a3e345039416034cb
theorem b482:Impossible (0x280000101000000000000000000000000,0xaaaaae8ac8000000000000000000000):=k 9 7 10 0x1aad7324e668b452d55af00340a6eb679e864357ae7ccd58b9af8d79bf37595b14fd669eae56ea4781c3939222bc870cd0a56f0d072920805263b39d0d4e903686d166382c06f298ccbe53be09abc623
theorem b483:Impossible (0x200000101000000000000000000000000,0x8aaaaae8a48000000000000000000000):=k 9 6 9 0x5e5b3f578c369548dd29a4a7afe92adcb41fab9e54a2ce69f195a3145659e2941570c4b
theorem b484:Impossible (0x280400100801000000000000000000000,0x8228249248000000000000000000000):=k 9 6 9 0x2133348e39438d217ad4b12e12444312bc6841eb8cccd41b2897b5d17490169007cdcbc7ea99f2eb2408829bcdf3c122d769573a10df9b24688ddb6a822d0783
theorem b485:Impossible (0x204400100801000000000000000000000,0x88228249248000000000000000000000):=k 9 6 8 0x3d30c0ce76358e2515a664bb5b794e7e30b84a51a897434ca56edc739aab53b6de32b4a8d4eaf66b6d2d4d9749f8ed44783
theorem b486:Impossible (0x200400100901000000000000000000000,0x8c228249248000000000000000000000):=k 9 6 10 0xb34828d866887e4e9aa62d9ad694b12e66f91640f7e10d4889470d16a3482899be588048b4183b59bc8e3364f03000d2b
theorem b487:Impossible (0x200400100801400000000000000000000,0x8c228249348000000000000000000000):=k 9 7 11 0x2be482b2c159a8dd55aa04312eb333486458a13518240f2391213eb49ba5d9255b79a45852202cd21bf364a82105a578925a656dbf5abdb2b0123e6995a20dae5578c9abdb29f3b278315a94c9c6765c0885e3
theorem b488:Impossible (0x200400102801000000000000000000000,0x8c228249348400000000000000000000):=k 9 7 12 0x8372f70ac41aa5ca952a4f9ad72b8179c66d8c7844b852b49b834ca54d36e7f915ab5a0852b2252266cb874a12655261996eb335860d36cdeb49590d06ad072a91941ac3b66598cd1719b261ab31510c1060d0b
theorem b489:Impossible (0x200400100801000000000000000000000,0x8c22824b348400000000000000000000):=k 9 6 9 0x1a4851ea3666db087832491cc8e693312cb334a3faa55c8de43069449fae124009916a3486285d32c0866a95d53c49022f4b
theorem b490:Impossible (0x200004100801400000000000000000000,0x8628249248000000000000000000000):=k 9 6 13 0x1a7ef1a4ad03201b6406f234ad094a8089cad954af078932c4e0f28ab0dab5879085e6528898dd01f948583818ed424ac8db3f7c9f838afd5c28b67502b0ec29244c6b
theorem b491:Impossible (0x200004100801000000000000000000000,0x8628249248400000000000000000000):=k 9 7 11 0x12348ea9de11cc7885507bf00edca428ac3a1390b5a8d24c51891e0bafaf15c108da5423cc90260540c33d5d262b84a1765dac961c8fd2e5220ad4057a33cf0615aa6193d09aa7ea882bbac6b
theorem b492:Impossible (0x200040100801400000000000000000000,0x862c249248000000000000000000000):=k 9 7 14 0x324c0c8518cafaf8546d10d5aca06e534cb504c4ad928715a4a04d4644e165b34a321bd70931bb992432529c567354fb4a9f2d9387f0458d759506ab470a033e5d1315a57144c298edda54bd3f3950a6e5acd7241ba825e9b8558302d0b
theorem b493:Impossible (0x200100100801400000000000000000000,0x866c249248000000000000000000000):=k 9 5 8 0x66f175c8d536baed46968c765d4a526c8a472536eaba6c4a217d5c2b2d819575133
theorem b494:Impossible (0x200800100801400000000000000000000,0x876c249248000000000000000000000):=k 9 5 9 0xaa45c29e7a245f00910d521422c86b015c1816cb48906d954c062cd5cb98327ad2b
theorem b495:Impossible (0x200080100801400000000000000000000,0x8f6c249248000000000000000000000):=k 9 6 9 0x34c270fbb586948ad8af3254a8515f57eb99c16fb4a24817897ae56910312a064cd33f49494c063
theorem b496:Impossible (0x200000100801400000000000000000000,0x8fec249248000000000000000000000):=k 9 7 10 0x958a4258016c44346bb1ab59de2a490bc553b059a1425a5293b1b27e27c91245aed8193344c0b1ab485dd76364fd4b1393c610a1ad8a142eeb5c98d09e0d93871ce1c4a4b0a44720c449560dd225c9684ccb
theorem b497:Impossible (0x204000100801000400000000000000000,0x862c249248400000000000000000000):=k 9 6 10 0x9952e6b433238d81988caa882a6ccc19a85148d44a599a852e98d1005689651acd68fc1ec125125984276aa3548348aecb
theorem b498:Impossible (0x200040100801000400000000000000000,0xc62c249248400000000000000000000):=k 9 6 13 0x23245d284a4f35327b79895b2b559a84a91ba67b9560cb6b7765b25b24c69341897a91022153ec911998ad53c88404b7afb2447bd0acb35a51a66b49947bdea5d2a0c2b
theorem b499:Impossible (0x200000100801000400000000000000000,0xc66c249248400000000000000000000):=k 9 6 11 0xa9f16a843535dae4fb24a601daa7900ae87e28b2db0b94347a91a8dc1e2483df028663
theorem b500:Impossible (0x200000110801040000000000000000000,0x862c249248400400000000000000000):=k 9 5 8 0x2a719ef14f547d0e40ed59bd4c1acd227eaace0b
theorem b501:Impossible (0x200000100801040000000000000000000,0x862c259248400400000000000000000):=k 9 7 13 0xa970ead9c190ca6db081ad0327ad09478edc1a8d226a921209284db982d7bd29c53d5aac91872dbd5e326feb54a3f8a2d976f704505b6d56597648cb659b2d24c4f49758d64941a5d9dadc4ad525278a84bafeb
theorem b502:Impossible (0x200040100811000000000000000000000,0x862c249248440400000000000000000):=k 9 5 10 0x3b245ab72b15b45e1836d41b29179514d32a3d42a8b9ae9214a7ab3
theorem b503:Impossible (0x200040110801000000000000000000000,0x862c249258440400000000000000000):=k 9 5 7 0x355591421b44a7b8f1eafd549290317ab147023
theorem b504:Impossible (0x200040100801000000000000000000000,0x862c259258440400000000000000000):=k 9 7 12 0x5a48bda48bbd6cb487235921453c89d99a21bd6204b29a6b14e18c5bce4f44eaa0de6e0a690e46c50978aa7911eff521c534a6cb95d423b283b203489c5370f5c8d11d9223d625a0debde88663
theorem b505:Impossible (0x204000100801000000000000000000000,0x866c249248440400000000000000000):=k 9 6 14 0x60daa13294cb4974aa3710b8560fad96e02025bcfa92e46886231c266aa8d9566c9fbe498fc62bb4c0d49b2888a8143b2fb2a1596368a6becb1c6954c6b
theorem b506:Impossible (0x200000100801004000000000000000000,0xc66c249248440400000000000000000):=k 9 6 12 0x27019267e876a022e5354ff22025a57d50c961325c8cb68edd278331b8d59a9921259a98f17eb1aa1a264f32e8b
theorem b507:Impossible (0x200000100801000000000000000000000,0xc66c249248444400000000000000000):=k 9 6 11 0x2a546e031acda3a53b204e01ac940f26ff7a8310bf5ea3790fa4268c8f06b352a1243a1b2d9e659aa50b6850d64a15f5f8d8b
theorem b508:Impossible (0x200000120001800000000000000000000,0x8228249a48000000000000000000000):=k 9 7 12 0x3178f2cd96f97add716eb5be6b555982e8c90bd5b0b9e64b2e14a6692632c57562d1568993d6cce0bdad926110af8f32860b6af55a9f375b47505b676f0a3a5ac4b86924474c6b
theorem b509:Impossible (0x2000001a0001008000000000000000000,0x8228249a48800000000000000000000):=k 9 6 13 0x25345a7b12ab92cd707f2d0cc915b6a1007399af484b2da83546ad6aa4cd155f170e83adab8400a50968071780c8599cd8a7499d28a6b136da8457d526b82cc6e0ccb6b
theorem b510:Impossible (0x200000120001008000000000000000000,0x82282c9a48800000000000000000000):=k 9 6 10 0x7c91f021246bd754cf391a8402d1e2c055ed77932d10cc1b48461baa2ad6560c145629460b86625b66c88e2543
theorem b511:Impossible (0x200000120081000008000000000000000,0x8228249a48808000000000000000000):=k 9 6 10 0x45ba51b83fce9ef38535b57170cd12f568fc68b54be942d125e8c74bf4b4c4c76cd7e20b
theorem b512:Impossible (0x200000120081000200000000000000000,0x8228249a48808008000000000000000):=k 9 6 10 0xadaa3318964095ac6face11965659ba0af2321ca7210acc70cd14ca1b20a6f932026690adeb
theorem b513:Impossible (0x200000120081000800000000000000000,0x8228249a48808208000000000000000):=k 9 5 7 0x458907a10182867497c8130a1ac7682b595c235853
theorem b514:Impossible (0x200000120081000000000000000000000,0x8228249a48808a08000000000000000):=k 9 6 11 0x257e105ae835e8696f3aa4ade032b2cbdf8b958d4d70ab79d628df35d13aaf140454301235ced91b002b7e7e598d42450304621992fd3d634eb45a2e96f51be00795853
theorem b515:Impossible (0x200000120001000800000000000000000,0x8228249ac8808000000000000000000):=k 9 6 11 0x6a64347cadec42a1b21a292c0632129ce494e4afc19d31acd4104ce402b22020d7439cd16119600a04c205c0ee4c18d609c0642cdeb
theorem b516:Impossible (0x2000001a0001200000000000000000000,0x8228249ac8808800000000000000000):=k 9 4 8 0x8a4166d5e9a19184166b439cb0dbccb
theorem b517:Impossible (0x2000001a0001000000000000000000000,0x8228249ac8a08800000000000000000):=k 9 7 11 0x972aab57296aaa69eae551199eae52d439544d69964b2b5964eb7e6f943cd3a33a26db282c0b7cab1f214b5e51d2d77da595a614c95f9be6083995ab4290b3a02c69e2cd215f9b0026af1f0461881c31a60cbdad4b
theorem b518:Impossible (0x200000120001000000000000000000000,0x82282c9ac8808800000000000000000):=k 9 5 9 0x4903e176b04d008eab4c8b6cb312b2cdf7ea9ae04602b52892c00b5a643
theorem b519:Impossible (0x200002100081800000000000000000000,0x8228269a48000000000000000000000):=k 9 5 7 0x152e376b8a8b87131dd6b34cf91630cf93f149ab
theorem b520:Impossible (0x200002100081000800000000000000000,0x8228269a48800000000000000000000):=k 9 6 9 0x42bd0edb2ea452e57291c9af3c7a41ba468af7a0a6190dae585b039b2cca8325414e92a4c0b
theorem b521:Impossible (0x200002900081000000000000000000000,0x8228269a48800800000000000000000):=k 9 4 6 0xa4d165fca19eac0b1a7a
theorem b522:Impossible (0x200002100081000020000000000000000,0x8228a69a48800800000000000000000):=k 9 6 12 0x2574ad599cae96133202737cbe669bd0d459676aa2d0c3d285c2e03961b436c8dc9d6cf45a18649c2c0b
theorem b523:Impossible (0x200002100081000000000000000000000,0x8228a69a48800820000000000000000):=k 9 6 7 0x432114398282c568b236a1da15c32059a85107a5cb345a496005bd4a5990a55bd11ec9314079abd72cf0b
theorem b524:Impossible (0x202000180081000000000000000000000,0x822a269a48000000000000000000000):=k 9 5 10 0x11a3b05ae2142905668c70c558835390a318d304a912b
theorem b525:Impossible (0x201000180081000000000000000000000,0xa22a269a48000000000000000000000):=k 9 6 12 0x35487053eab8350adc82ca5209403a182d618acd29e9423051582c01ad61a31a68a030ba5a0cd5d3854922c95164c52fb385a93
theorem b526:Impossible (0x220000180081000000000000000000000,0xb22a269a48000000000000000000000):=k 9 6 8 0x43406e8e6811a7cb37a960cd10c55fba0255ad3c22de8b52c850df22cb1ff67838cc6d933c812023e9763
theorem b527:Impossible (0x200400180081000000000000000000000,0x2b22a269a48000000000000000000000):=k 9 6 8 0x1794009109580d0ab3f15cbc5318d38ccd62b1341098c1365a962b586295ec169a84469ccd0296f0f01a708500969e9643
theorem b528:Impossible (0x200800180081000000000000000000000,0x2b62a269a48000000000000000000000):=k 9 6 8 0x8a54b1a83842b8518ca698a2b2d26a919f32a454d070ff2612b650a19d889b504d695a443
theorem b529:Impossible (0x200000180081000000000000000000000,0x2be2a269a48000000000000000000000):=k 9 6 13 0x5288520ae4d4e3966c5bc56cb0e62cb7b608318d3bc9841c39511087752695e2a9cfbb021b2fe469c65168b4ad14c592052c068044c174b3590f8b
theorem b530:Impossible (0x202000100083000000000000000000000,0x822a2e9a48000000000000000000000):=k 9 6 10 0x48dcae1e47db0ccae004a37495317c00caf0686b4db2072a0562a88e67cb5e143f2cf205590a659026c3b5aa41e0169ce390a31b13c0d3
theorem b531:Impossible (0x2202000100081000000000000000000000,0x822a2e9a4a000000000000000000000):=k 9 5 6 0x14926565463304a85265609522871ae54b43f2c063905ae58d3
theorem b532:Impossible (0x200202000100081000000000000000000000,0x200822a2e9a4a000000000000000000000):=k 9 5 9 0x22d3e0d0f27c1a28c4291c6c3126d8c2b748045a34d01570b195225743
theorem b533:Impossible (0x202000100081000200000000000000000,0x20200822a2e9a4a000000000000000000000):=k 9 6 8 0x12acc0ca91470ac785a34e5688dcb0563e52005a03a18281d0028d30ad16b9152146ba0e950e7ccab
theorem b534:Impossible (0x202000100081000000000000000000000,0x20200822a2e9a4a000200000000000000000):=k 9 7 11 0x2468cbf49e01433951a58f8628d7c55268961e2dbeda65e1d0f1782f7c59eef4e1435225628d3ee764d978ea450090af2f1469e281f799005c3daacd1d2bf261963a04a042f02f2c721434e899f3
theorem b535:Impossible (0x220000900081000000000000000000000,0xa22a2e9a48000000000000000000000):=k 9 5 6 0xb37407c552a2f5f43e19640fdae0094ac6b
theorem b536:Impossible (0x200000900081000200000000000000000,0x2a22a2e9a48000000000000000000000):=k 9 5 10 0x69baf1c521b3a76a9a93d97574b27619a406ebd7c0d3c9ccb2b
theorem b537:Impossible (0x200000900081000000000000000000000,0x2a22a2e9a48000200000000000000000):=k 9 7 10 0x5cd73866f27cfbbc0a20176a0c7e013aade7544c69e65d5cf0a81f97693248874056698605f40d30405d9345b4ad7658aa00a467cc7340abd94264703e18644fc24681f64df3647ccd20c8c0fa0540cd2b
theorem b538:Impossible (0x200800100083000000000000000000000,0xa22aae9a48000000000000000000000):=k 9 6 12 0x7adc5922ae0766b214d0694d37daf4fdb254d80630ab1cc57d90a40e29bedfa76669f4b1c50adc6cfa12b2ae76a5f03cae11cc9f7589b180f1305c33154da95a9432c5a05341c3
theorem b539:Impossible (0x200800100081200000000000000000000,0xa22aae9a4a000000000000000000000):=k 9 6 13 0x5674e2ca48005a1456032c70c57099e9325a3ccd8cabaca2b8e079582c331a01a65fba2b056e5eb580d9af87aab423
theorem b540:Impossible (0x200800102081000000000000000000000,0xa22aae9a4a200000000000000000000):=k 9 6 9 0x1270fe38874c50d707488eab30ecd06aaf45ae219a715588f9385c3a26e97488d26f0ff355448439037185324c08ab035540069cad4b
theorem b541:Impossible (0x200800100081002000000000000000000,0xa22aaeba4a200000000000000000000):=k 9 7 12 0xb4e82f05b75c463c4b341ac4ba38e76fe7c470f96be585759c2d2dc3f3b4b05bc5b9cdde674e14b2db4b600cd2a720c70d131314c171393c7335c63991a58537562457ba16d8afbcba39cb6f8dab74ad683
theorem b542:Impossible (0x200800100081000000000000000000000,0xa22aaeba4a202000000000000000000):=k 9 6 12 0x2d33dde82a49f2010329b34b4001685229828269d8d94c9cf0cc1c59aed9e4a2a8358ad1638155aeaf7cb0c468a2cac9d61445a65bc80754cad4b
theorem b543:Impossible (0x200080100081000800000000000000000,0xaa2aae9a48000000000000000000000):=k 9 6 11 0x10a0b150c9a21be46f110a831a78bc3accd59703c2b93e229a37d8026bb5b27cc2b10a5fad10bb580852f8053
theorem b544:Impossible (0x280080100081000000000000000000000,0xaa2aae9a48000800000000000000000):=k 9 5 8 0xccf1c82969e79b51af2cf9b2e57064a9e7c1ae160634d26f015a34f16a9623
theorem b545:Impossible (0x8200080100081000000000000000000000,0x8aa2aae9a48000800000000000000000):=k 9 5 7 0x1f374feced1061f674f5a60b72bcf200d315aa423
theorem b546:Impossible (0x80000200080100081000000000000000000000,0x808aa2aae9a48000800000000000000000):=k 9 5 7 0x228d7c4f969b4161d5e58166bb403786791a72cf12a423
theorem b547:Impossible (0x200080100081000000000000000000000,0x8000808aa2aae9a48000800000000000000000):=k 9 6 9 0xd54b4f3e03d585e27c0d22b5696c3049385b0116fb49a2b586b3446637c0d77511b09678cce6f9ec0426dc4f972352a00d3c488f19b33
theorem b548:Impossible (0x200000100081000000000000000000000,0xaaaaae9a48000000000000000000000):=k 9 6 11 0x194f379720e20b199781a65936151881cb234d8f034f4969ca6ce64697282ed7c62385ae98ac6b827705ea02cf204348a87e2ed6fa7464962e2cec60ba7f1956390272f0b
theorem b549:Impossible (0x200080900021000000000000000000000,0x8228269ac8000000000000000000000):=k 9 5 10 0x31a3b5c72926e35e969fb2c3b526fa4eaf1e031ae1e9ab4a
theorem b550:Impossible (0x202000900021000000000000000000000,0x82a8269ac8000000000000000000000):=k 9 5 10 0x216d7c8c96a4806692be01ad72131ebd18aa5786ac5515a9a55170a1567952eb
theorem b551:Impossible (0x201000900021000000000000000000000,0xa2a8269ac8000000000000000000000):=k 9 5 7 0x57869ec993244b614adc68e89eb14f81da0cc2b
theorem b552:Impossible (0x200000900021000000000000000000000,0xb2a8269ac8000000000000000000000):=k 9 6 9 0x2cdb4ade1c7ae1607690ad94394415c5c2d9e54b572c292aebb4da607ca6dc2b858385397e3
theorem b553:Impossible (0x200000180021200000000000000000000,0x8228a69ac8000000000000000000000):=k 9 6 10 0x15b5483cc826c8d1f2569c010eb15c38ab082e96d8d16d97808b54b9180d183cc81323a7c926ec246e4e5655b84cd00cb1a2d9791e977983cc06407a38b
theorem b554:Impossible (0x200000180021000080000000000000000,0x8228a69ac8200000000000000000000):=k 9 7 11 0xa566e1c724532819a43ba3345320ef5584da272d3a832c2e146e1981c322ababeb969d2944c30b0a65932c07c54c0df6f5276ab35bc8699073aae570b02c133c98142cc382c130c16995160b55b808a2a628b5e8d4b
theorem b555:Impossible (0x200000180031000000000000000000000,0x8228a69ac8200080000000000000000):=k 9 5 11 0x42d025288dc9bc876b840707c207dac1caedee453c416d51c8c26e9c2698a2f8b
theorem b556:Impossible (0x200000180021000001000000000000000,0x8228a69ad8200080000000000000000):=k 9 6 8 0x2a4e89b446905efb406ad38447b5c168d9252a8334c6d688b391a27ef5107983a3662bc168f8b
theorem b557:Impossible (0x200000180021000000020000000000000,0x8228a69ad8200081000000000000000):=k 9 6 13 0x2b49406d051f9cd1b204c430c599b57b357eef4f1748c982d11ca74f61d8e169926681310c38be5d0c0cb4db3410b35f9ca81783
theorem b558:Impossible (0x20200000180021000000000000000000000,0x8228a69ad8200081020000000000000):=k 9 6 11 0x3e6455e279a4ab330dac018b4e32adcd4eb45a2258a02b4f46ab3ea6b9d157ab0837c30ce56fce121a6a75ad106c29cacac17c961c59edc2c0b
theorem b559:Impossible (0x200000180021000000000000000000000,0x20008228a69ad8200081020000000000000):=k 9 7 12 0x2e7449d14e98e76fb1e267ca6c615a2f169b694d4e9c335dbeab7e7f459bcba38b52c26e10169ccd38308e681e144583ec19607e6f4cd6df0cf32613788c816e0c09c2753951a9052474a4aa1f9a90504663
theorem b560:Impossible (0x280080100021000000000000000000000,0x8228ae9ac8000000000000000000000):=k 9 5 8 0xa7c40a49b545aa938d068d1d0c503a929b2495abd8c14c68b17e3a53ca0dab
theorem b561:Impossible (0x200080100021000800000000000000000,0x88228ae9ac8000000000000000000000):=k 9 7 14 0x2a538492658f1b252980c6077da85f5ae61874b04374d85adf6ad2574b4e6c0026593af1405ef845a30515c5aa60a29c98d76b347dafcfe92360e14dc62a23148179602d91a4988b712c7e7c3
theorem b562:Impossible (0x8200080100021000000000000000000000,0x88228ae9ac8000800000000000000000):=k 9 5 9 0x31281954883d36544c332869c72c9e78df0590305a23
theorem b563:Impossible (0x200080100021000000080000000000000,0x8088228ae9ac8000800000000000000000):=k 9 6 12 0x4585be73ce8e38eb1c81bf3148add1d57d961dac33076b0cb0212b34e8a1be7abdc282f8c4516e172bdbee022898ac332ce8b10c1095e33f5f5fa5bed954929e98a9170c4273
theorem b564:Impossible (0x200080100021000000000000000000000,0x8088228ae9ac8000800080000000000000):=k 9 6 9 0x189408b6fa78e310eafdee6d571b7cf8cdd506eb235fbd573371ba88e66d10f283702139cb3
theorem b565:Impossible (0x200000100021000000000000000000000,0x82a8ae9ac8000000000000000000000):=k 9 4 5 0xe552e5b288c17c604575c1f5a0c2b
theorem b566:Impossible (0xa00000102001008000000000000000000,0x8228269ae8000000000000000000000):=k 9 5 9 0x1469cde67fc39a9cdc92dfd6bd2689b7862199c2d9e0872c14178bc3cab
theorem b567:Impossible (0x200000102001808000000000000000000,0x808228269ae8000000000000000000000):=k 9 5 11 0x1094af0eb44c66f158321cbd3960e5307d80af13232cf8eab41a844586548ea15a13
theorem b568:Impossible (0x200000902001008000000000000000000,0x808228269ae8800000000000000000000):=k 9 6 11 0xa3528156ca4f1389a4268ca6fd6a3529c521f38de59b9151a5eb4ac668578d16faa91570a15eabd783
theorem b569:Impossible (0x200000102001008000000000000000000,0x808228a69ae8800000000000000000000):=k 9 6 11 0x21321c92a1217bd2283302a5eb2ad6982a50d30484d1ccd3eef43a82f1ded9a5b7aa2bf061782933ce95824645e240f7c9951ff469d1bd70a978bff13f5a00b2a45e3cc9eb72f0b
theorem b570:Impossible (0x200000102001800008000000000000000,0x8228269ae8008000000000000000000):=k 9 6 11 0xc54266647f3598bc90e574ef2ea6585e6415b679832a1e2d63fc13193e3198a60f26315f391c26507a1631cbaaef2ea4dccb0521285c8fab05939832755af2b
theorem b571:Impossible (0x200000102001800000200000000000000,0x8228269ae8008008000000000000000):=k 9 6 10 0x6268f802a464d2a05ef520198242952e5bd40f668652b0c8336144ef264179e6cf54a1e1cf132e862a67bd6e599c0c12bc48eab94854b0d2f5a33
theorem b572:Impossible (0x200000102001a00000000000000000000,0x8228269ae8008008200000000000000):=k 9 6 12 0xb32357e8e95994195e665bbcc8066297293933160a6cf65f46586486ca4c774e982ccb0cd0abd19c94621199996d6b
theorem b573:Impossible (0x200000102001800000008000000000000,0x8228269ae8208008200000000000000):=k 9 6 12 0x5e6ebfcda202af3aafab2853e72a617fac023dc9cac27cb54b7f25ab422a74354ade670e029960a6454deb1dec39544d08e9aadd245b331db8182de748dc8a1faca22aadcb
theorem b574:Impossible (0x200000102001800000000000000000000,0x8228269ae8208008208000000000000):=k 9 7 13 0xb2a3529f5966c50326ac768b0986415459a42bc6ab058c64c9ec839d595329c9e939b8d21be3e82b2a34bd60cd9327f165c1819426c345a5419327adf68650b161950cd307d90578bec95d2f096472eab
theorem b575:Impossible (0x200000182003000000000000000000000,0x8228269ae8808000000000000000000):=k 9 5 11 0x3db20aa13a9ad2b3996ac8d868b6680543c29553c280403709f9ad3
theorem b576:Impossible (0x200000182001000200000000000000000,0x8228269aea808000000000000000000):=k 9 6 9 0x7c994899b2116e26462ba74a0e7e4e862a546961a3344386454901961a21c2ad69838992db81467b94ae04a91a93
theorem b577:Impossible (0x200000182001200000000000000000000,0x8228269aea808200000000000000000):=k 9 5 7 0x5d3d52c37c8730293445439d0d14072d0c158665c8
theorem b578:Impossible (0x200000182001000080000000000000000,0x8228269aeaa08200000000000000000):=k 9 6 10 0x7e68ea9527a584052a33038648cc12650345bb4e08c023e60ac454d00e664c90a25791d560b441b529444ccc7a5381b686396e272c7a34532f0b
theorem b579:Impossible (0x200000182001000000000000000000000,0x8228269aeaa08280000000000000000):=k 9 5 8 0x79a1479a15e599cd527b366b13fca299f85a337e7937091b86429ad39db87eaa9339ab4c0b
theorem b580:Impossible (0x280000102001000000000000000000000,0x82282e9ae8808000000000000000000):=k 9 6 11 0x2d48b8012a6a96b90d168a686a360f9833f007916eaa7ba916428629f00ad40cd69c8ff2c4ca5a4cd66619abf8330016e924e53f30c833c0a5fa4cf0e48e1a93
theorem b581:Impossible (0x200000902001000008000000000000000,0x882282e9ae8808000000000000000000):=k 9 5 11 0xaac54962f5c6774c5327b2ead156fcad1498e5854208c866c8fc0670603
theorem b582:Impossible (0x200000902001000000080000000000000,0x882282e9ae8808008000000000000000):=k 9 5 9 0x12a147e4ae074853b57e6e345063f3af608b95ea80d4b5482e4fcd488b
theorem b583:Impossible (0x200000902001000000000000000000000,0x882282e9ae8808008080000000000000):=k 9 6 10 0xb55a18d1a5a1173354b8562fcad34aed302d7604a71de4a8e0ab950a3f1730c5cd0ff36455a566990a5c8d4ab57ee95432a71cb374bf734d92372a80e30472c352c122dcb
theorem b584:Impossible (0x200080102001000008000000000000000,0x88228ae9ae8808000000000000000000):=k 9 7 12 0x7da64a942c80b312009b9835eaec2f3c4a51abc28db003a8b324d57cd3bb94b3d2f9293786944975966a5c252b010c9355ef9e08ba1ba7a92f700b482111609ebc8f7537a92b833c4b3c2f13ea4286ead5a58ad2185ad3
theorem b585:Impossible (0x200080102001000000000000000000000,0x88228ae9ae8808008000000000000000):=k 9 6 11 0x5c4d9f2b1a24a17ebc3a3b94ad5e9e4d146871fba970e59825c0a7c60a3a96957352b1334f8116cccd2a791104a39a45c3a3fab875520a70e599e52999ad3
theorem b586:Impossible (0x200000102001000008000000000000000,0x882a8ae9ae8808000000000000000000):=k 9 6 11 0x35ebdd247f02729c224a77818179810e6993d37e73b78117a90e699a54f461151309d23ffc1d94ac86b4e162511548757ca6b6e831e1196578923f56e3
theorem b587:Impossible (0xa00000102001000080000000000000000,0x882a8ae9ae8808008000000000000000):=k 9 4 8 0x455bde6e570420e764640a3515d49443
theorem b588:Impossible (0x200000102001000080000000000000000,0x8882a8ae9ae8808008000000000000000):=k 9 6 10 0x99a942b529f974ed37c7ee952cfc698694bf269a32e6dcd72df885c52a8d755fe50b0fe266b9253468a95e568ae7e133176bf74e25073c490fab
theorem b589:Impossible (0x200000102001000000000000000000000,0x882a8ae9ae8808088000000000000000):=k 9 6 10 0x15a4981a3165a9968a2c325e1cd7e614e1fe5fbd108b45b840a8bc3ca0e6e932d2be4f295f014b0a425491395a5643
theorem b590:Impossible (0x200000900101000000000000000000000,0x822826bae8000000000000000000000):=k 9 5 6 0xe699229324629e3a0cb22351a79d1867000d2b
theorem b591:Impossible (0x200000180103000000000000000000000,0x8228a6bae8000000000000000000000):=k 9 6 9 0xd90d9524185a6d4143d3a6db3e8d23da830ba14580d622126987aa8e82cde282e83e6fcf962b99b749ad39d6a3
theorem b592:Impossible (0x200000180101008000000000000000000,0x8228a6baea000000000000000000000):=k 9 5 6 0x450bd288d8c5568029629425a00f368eb415c2f47c3
theorem b593:Impossible (0x200000180101000000000000000000000,0x8228a6baea008000000000000000000):=k 9 7 12 0xba904ad0a9ad62963d9e8514ae0ce9a6d2bcf94181973b4269921349e98a4c998d6184d6238f0b4429a587fb366f900bf9ae315d3e1ec259ad05387830f954a39184d0532d0685247c734a1351aadd6f8a29623
theorem b594:Impossible (0x200000100101000000000000000000000,0x8228aebae8000000000000000000000):=k 9 6 10 0xa97eaa55f129b24e98364e959d92a207a364eae724f4a37099638a619e4088f4a7953a270f6005a57230a21ae73ae3999aa302a4856b5a32311a13
theorem b595:Impossible (0x200000110003000000000000000000000,0x822826bbe8000000000000000000000):=k 9 5 10 0x4e5051f0806ad3fbe1335c006d9ceb61e2f11d516f94adef
theorem b596:Impossible (0x200000100003000000000000000000000,0x822827bbe8000000000000000000000):=k 9 7 10 0x152b5fc944a793e00b408951917c923d0696095a20fbf32a3f015d2b921c2a55448d09966c487200d309362915439dab451234532c06090aca6c25f954b4d1304a3e3e942b1adeb
theorem b597:Impossible (0x200000180011000000000000000000000,0x822826bbea000000000000000000000):=k 9 6 9 0x56825680e160a8d4b420af129e8411865c52e091400619b4adf05a930484d5188e2c3354d2b
theorem b598:Impossible (0x200000180001000000000000000000000,0x822826bbfa000000000000000000000):=k 9 7 11 0x2cde61c84350f71f293149f1df2a44ac16cf4db4731a4d0bf06a37d3a9332cd28a64a4f0ba1ad49b5400cea46694e48aa422908de6a29d6a400a4844180dd38299597f477d5117e949b254b99f619686034ad8b
theorem b599:Impossible (0x200000100001000000000000000000000,0x82282ebbea000000000000000000000):=k 9 7 10 0x2491e39ea4ac133e0a4608488cf6d95e40ff5834ad8b54b240e830f6591f09561e459e958d6294a34b9d49c414d788d968be945df8213814ba56e341ba3824196d4213ac80ac46c5a13
theorem b600:Impossible (0x200001100480200000000000000000000,0x8228249249000000000000000000000):=k 9 5 7 0x4a950822c3facd712e223205c8c1682e0d245c9619d2f172743
theorem b601:Impossible (0x200001100080600000000000000000000,0x8228249649000000000000000000000):=k 9 6 9 0x5904ad1b345a6304a0f92a5c0f66272d68723b57aa3f9ea92bf4a82d321825a6e55d6522ae4f1cd8ccb
theorem b602:Impossible (0x200001104080200000000000000000000,0x8228249649400000000000000000000):=k 9 5 6 0x373e0f6b034902af068e01e19293c52943
theorem b603:Impossible (0x200001100080200000000000000000000,0x822824d649400000000000000000000):=k 9 7 11 0x69b0459b1e66ef82fac69183c5988d29a4c3199221c160d517f9fa82cd363566a9a0c3c920c8e707e0c788f0c5176076c16436c54d7483352badd280c63b60bfacb2a5e9304f5d01ad6b
theorem b604:Impossible (0x200041100080008000000000000000000,0x8228249249200000000000000000000):=k 9 6 9 0x317688858a90aa0f4e32da0a530adaf1faed507a95a045231af538719a4c3648ca9eb1fbd7690018b08998fd46f0e093
theorem b605:Impossible (0x1200001100080008000000000000000000,0x8268249249200000000000000000000):=k 9 5 9 0xea3cd4d3756751730cf5f24036254c3e39063adb5411ab5932eb
theorem b606:Impossible (0x200001100080008001000000000000000,0x1008268249249200000000000000000000):=k 9 6 9 0x18fd45705b6159b2d33ad6a348173051e0d4ad6628d2e7d5e8da660993c33608bf50ae29e2c28b3566d59a9149d09418b
theorem b607:Impossible (0x200001100080008200000000000000000,0x1008268249249200001000000000000000):=k 9 6 10 0x10a4356beb0ce023c585cd88321932a18511e53416d522b39c28532228c321541ebcb01b2db201e164b04e962c8593f0480adab
theorem b608:Impossible (0x200001100080008000008000000000000,0x1008268249249200201000000000000000):=k 9 6 10 0xb36abb6e2e0e9361d70694a1c822c87e457487263049578c06691e35644d96b9e9c7a12213
theorem b609:Impossible (0x200001100080008000000000000000000,0x1008268249249200201008000000000000):=k 9 6 11 0x4bf4ac05ab5faa10b9a8da0c5d66863608980c7691108d5cadda3c8d36bb9d5111011a439245a1305a88994d5ac69354d6ac18019a911a912132e66a85d8bf51bfc211ab18de33
theorem b610:Impossible (0x201001100080400200000000000000000,0x8228249249208000000000000000000):=k 9 5 8 0x1b96bfc6ad5d7e3568b86389a344549b8dd2c36d0c06a73d5099572586d2a61a563
theorem b611:Impossible (0x200081100080400200000000000000000,0x9228249249208000000000000000000):=k 9 6 12 0x448a7c96498b44e959980d219b375aca934aa986d52691776aa67046b528d40ad2b1946d46c9f8be7426958ccb60ab5e2e2e57290a0a663
theorem b612:Impossible (0x200001100080400200000000000000000,0x92a8249249208000000000000000000):=k 9 6 11 0x54bd291c68579f4814a3e35e284dd608d9e298fcbdcc9f74eb8b966c82c16d8fc6a53a82b7c6635af1697c909a2b56209ebc54e75786c78f4936b8e8643
theorem b613:Impossible (0x200001100084000200000000000000000,0x8228249249608000000000000000000):=k 9 6 9 0x2db009215d8951a0f307b933c89cac9e39d2d09ee4cf5278ba477cadd3fc293854241c411723
theorem b614:Impossible (0x200001100090000200000000000000000,0x822824924d608000000000000000000):=k 9 5 8 0x2247f0fa0cfd70567098a749715b47845d67ebe0b5d278553
theorem b615:Impossible (0x200001100080010200000000000000000,0x822824925d608000000000000000000):=k 9 6 11 0x1175308c82174e0b46e8c691f6382f552796acf132fe23c627ca6362c06e2624ea4cb9a0d0541a75759882625a659638f2e8f56cc76f97b922d6b
theorem b616:Impossible (0x200001100080000200000000000000000,0x822824925d618000000000000000000):=k 9 6 10 0x14930b78ad864fe149b82e709d316e9447bad623543324e64b45ccb2ac2e526e8b58b322d15bc338b832e6c443
theorem b617:Impossible (0x200001120080000008000000000000000,0x8228249249208200000000000000000):=k 9 5 9 0x108d14d5a561df67820e64b6744d38cc1975c17d66b678241ab43cfa32dab
theorem b618:Impossible (0x200003100080000008000000000000000,0x8228269249208200000000000000000):=k 9 6 7 0x54e8d3778e5cb6bfae94bbb110eb25b429829d6e2b354c3980d33e43926d511df488729d3d879603
theorem b619:Impossible (0x200001100082000008000000000000000,0x822a269249208200000000000000000):=k 9 5 9 0x2da29823add22cd26e900f14294b1ce327cc68637c1572b5c783a4d2c733e0901bad2deb
theorem b620:Impossible (0x200001102080000008000000000000000,0x822a26924b208200000000000000000):=k 9 4 5 0x11b2289f7dcd93829970a69f1e92d603
theorem b621:Impossible (0x200001100080000008000000000000000,0x822a26b24b208200000000000000000):=k 9 6 10 0x293f9106349b497229207e371a006b74b133494d1afa75d26ae47b961837ae1dafe4c9ebfcb97e689e0c69fe4d21ddebe122ab
theorem b622:Impossible (0x200001100080002040000000000000000,0x8228249249208208000000000000000):=k 9 5 9 0x214b26cf170ef46331bf7b51970915a2c3162a835b548cc6fde35ebace1429893
theorem b623:Impossible (0x200001100080020040000008000000000,0x822824924920a208000000000000000):=k 9 5 7 0x38da0b7ae417eb936fad89a8d52500e68ddf42c41093
theorem b624:Impossible (0x200001100080020040000000000000000,0x822824924920a208000008000000000):=k 9 7 12 0x316f97da3a669aad32e116625c72e40b449a13e1a6184851838e38499e2c6260a3c1a31730efd0438d104973b03412744e97495254a90ae58a01686c4f7204b239ea10982cd7920cdb1bcd6849853
theorem b625:Impossible (0x200001100080000060000000000000000,0x822824924922a208000000000000000):=k 9 6 11 0x32d0ee23e8cf091ad88248ca131da671da35c25898d049093389089d2bd311c884c29824f94481870489c6509bf3
theorem b626:Impossible (0x200001100080000040000000000000000,0x822824924922a228000000000000000):=k 9 7 11 0x56892f68503b80fa226cb7eb6b15a590a2de072272a3cca0afeb42b80f6b51965ce15b423714480ce89f932121130a623cdb4422064462b7b84471a81a619dbe816489a103ba8d71a652289b30b245e82916b01acd2250913350988eab
theorem b627:Impossible (0x200001100080000000008000000000000,0x8228249249208248000000000000000):=k 9 7 16 0xa6f2985ac334de8b4f1da6324f8ea96711be2efdcbd18d6b6499d6ac4161cc56dd1c699c79bd2de192105fd7898fa62c93407864607284c8f54a10865cc14789c0cd37ea62d2fc067af62426d5f27c8883b6b383904335f242603
theorem b628:Impossible (0x200001100080000000200000000000000,0x8228249249208248008000000000000):=k 9 6 11 0xbe7fc9071a11c6b9e546a15bd18c48197a1cbd18c7284d56893066ab4d6b572b7a8cec5b1304977a4d36a67801b5393c52a7a93ec71210ee41c70b77f189392347a750198e0b
theorem b629:Impossible (0x200041100080000000000008000000000,0x8228249249208248208000000000000):=k 9 5 8 0x152f44735225ac14399e4d539c8c32a47a319a91093
theorem b630:Impossible (0x200001100080000000000008000000000,0x8268249249208248208000000000000):=k 9 7 15 0x1af035aae122e5682d55588de1910a51680c8631b04b9d9847aa55ab445956d1691c16a215594daae19152b135000efeab5b33d489408624fa72b412e76610eabf2b445956ea36bb4848d3d52a47a31d2a1355a24c19d2fd177c416f574c32cd59e6a8898b62609222eeea4745b235a019e64ed5b93
theorem b631:Impossible (0x200001100080000000000000000000000,0x8228249249208248208008000000000):=k 9 7 12 0x23e1c7df094da1dc6845638a7ab43bfd553444e44ebb97a31c107315f2fad6b11be09234aa31a118b3c824865b68190f0c1165cdc6d50c80a3ce27ea9cd8b9e5c7c9a2ff531213f0d5acd9163cfc9f231ca7cfaa426a3481575c90444dc603
theorem b632:Impossible (0x200001900800200000000000000000000,0x82282492c9000000000000000000000):=k 9 5 7 0x34c9f6931a5079898bbc788996f5b24c2df23
theorem b633:Impossible (0x200081100800200000000000000000000,0x8228a492c9000000000000000000000):=k 9 6 9 0x327a8bbad1de6b416d8fab39c3692e66b50b92e56c9133d4e9f545688b73ae390d4ed645ea75341c5ae0b
theorem b634:Impossible (0x200001100800200000000000000000000,0x82a8a492c9000000000000000000000):=k 9 6 10 0xb9dcc8751505e93221f4932072696bfad5316078432266b028739d27249232465aac9fa4e4a1c39c92dbec708f7b19dc56ade87c97157592adf341c82deb
theorem b635:Impossible (0x200001120802000000000000000000000,0x82282492c9200000000000000000000):=k 9 6 11 0x421cfaa49d20a68eb8c81fb7c2c92d5f32b14e9853c7e8eb6cd4d3a3f374cd31045c2e3316599532814e9b8d0b
theorem b636:Impossible (0x200001100802000000000000000000000,0x82282692c9200000000000000000000):=k 9 7 11 0x11902a4a17b93afd66bc9c012cd160714b55a3c3adf9fe508ebc79903d4b78159b6489403d4b6b22ecc5704996f46ee6eb2668d3a685f66ef09a635acebfae13b784deaba821661922f46fdf05cb359264e3cc2a2a61733af156baf24296a3
theorem b637:Impossible (0x200001100820000000000000000000000,0x82282492cb200000000000000000000):=k 9 6 10 0xcd1a2e7e74a8f223258d5468f6aac0cb9c1293058aee3542b387241a35a74b5baec7d61c7acf36bc06bb5e04be34a1161c2563fb245fd723
theorem b638:Impossible (0x200001100800100000000000000000000,0x82282492eb200000000000000000000):=k 9 6 12 0x176ddec505eb635aeccd6a755b105e38ca0b1c360948a592a130542116acd46a908f56e8166bf7e5526a5fd7ca63b235f4f44992ec64b05913
theorem b639:Impossible (0x200001100800800000000000000000000,0x82282492eb300000000000000000000):=k 9 6 10 0x166a121dbcb8340ccf24a84c86ed6c31dae38117a8336b853a42745ccd7282da553afc6b93bc9786b93bd46bf3dadb27445fd64a7b508f4e1690bfa21a35913
theorem b640:Impossible (0x200001100810008000000000000000000,0x82282492ebb00000000000000000000):=k 9 5 8 0x1097bc294f84d8a79670bdac86f0dd541178a13
theorem b641:Impossible (0x200001100810000000000000000000000,0x82282492ebb08000000000000000000):=k 9 7 11 0x26ca50991196b8c5509e584d8af4c566e58495d62b05a978aa7b9e1953cf9d2a9f05f92926b51a445238f20cedee14bfaf19556fe14416eaa4f878bb942775417b84d02027d90271dad91c12908b
theorem b642:Impossible (0x200001100800000000000000000000000,0x82282492fbb00000000000000000000):=k 9 6 10 0x6b4e97504336c17026dd2d6a309b7504ace1b3d178f94159e736ca1674a3df14d46d26c6b591319a19066ab6c5170d9e48940542644c8b
theorem b643:Impossible (0x200801120000000000000000000000000,0x8228249ac9000000000000000000000):=k 9 5 6 0x18b902b12819407aa8723bd62ce52aa0445a52aa510c6b
theorem b644:Impossible (0x280001120000000000000000000000000,0x8a28249ac9000000000000000000000):=k 9 7 13 0x8b482d3d01d46bf743c1ea3ae93f5340588e92a54942cebf56275c7990d01f655486f5b26c495d7e4c1002d58a4e3d5fc8aad6c452f970eacc46358aa1e44d92190d018b3ec816e7a80f21bd72d81e1908dab
theorem b645:Impossible (0x200001120000800000000000000000000,0x88a28249ac9000000000000000000000):=k 9 6 13 0x3258e548993720264964ab22cd2bc2a18b3f8949882c09ca4150b3da6039d16882620bf0646ce120069aa4172c6b05c8a982ed274b196d1e78a1732dab
theorem b646:Impossible (0xa00001120000000000000000000000000,0x88a28249ac9800000000000000000000):=k 9 4 4 0xe51ae694ac522c0083
theorem b647:Impossible (0x200001120000000000000000000000000,0x888a28249ac9800000000000000000000):=k 9 7 11 0x12b5a9144862cfd406590e52728388592cd7a90225ea4800659b01dc66b668ac685801a74ab7a01a3280f94c2df3400862ced26a85259f3b2e5e10a8f3046ba8c18d62a001478fdc08840443dca570900595ac78836adeb
theorem b648:Impossible (0x200001900020000000000000000000000,0x8228269ac9000000000000000000000):=k 9 6 11 0x1f97bf6ad3010177650e6d7e346eb1e12c9200e515d424e8890177b5221600cc78305b75b942f12ac6c2201b5196ab5192019b7a5a9404c52ea85c0d1691723
theorem b649:Impossible (0x240001180020000000000000000000000,0x8228a69ac9000000000000000000000):=k 9 5 9 0x429a7ebdbe15a9c6034785cb06992cc1d669a6c6992cd6486bbae148210b3
theorem b650:Impossible (0x2200001180020000000000000000000000,0x48228a69ac9000000000000000000000):=k 9 5 10 0x59a1b4c352d305a4c3271b24184292e5950b26332026642da005923
theorem b651:Impossible (0x200001180020000000000000000000000,0x2048228a69ac9000000000000000000000):=k 9 6 11 0xd240c765c6aa2cf32434b94d5fd52f4dc0a4c9b03da7b4c62a65aa5cb211cc0b89ac2cbe24f98308064a8e440c8c415b3cc99ee4400b026335ab0954eb98c18265e240f059b3
theorem b652:Impossible (0x200081104020000000000000000000000,0x8228ae9ac9000000000000000000000):=k 9 5 7 0x3aa1cc6a170984d53d2d5558808b84c9381d68993a992167403
theorem b653:Impossible (0x2200081100020000000000000000000000,0x8228aedac9000000000000000000000):=k 9 6 9 0x1d5cf535d71bff1c72ce720b5c6e582d5e0ef751a42c66b71cba970bea034ad478b900333
theorem b654:Impossible (0x200081100020020000000000000000000,0x2008228aedac9000000000000000000000):=k 9 5 8 0x1514a0e5bdbf5e8e5e245ff899a7d9408cf833399a144ac4e53cdae3e9f650254d3e0a3
theorem b655:Impossible (0x200081100020000000000000000000000,0x2008228aedac9020000000000000000000):=k 9 6 9 0x5718cae1cb157228c668cdc64b359accd56c142a16d4a3c528e59ad9230033662b5ce2b59983c0828d55a9074a95813
theorem b656:Impossible (0x200001100020000000000000000000000,0x82a8ae9ac9000000000000000000000):=k 9 4 8 0x5ce043b1dd274472bdc80f4023
theorem b657:Impossible (0x240001102000800000000000000000000,0x8228269ae9000000000000000000000):=k 9 6 13 0x22729579a709ca6c9da41990d4950c2259b3ef24ab4c1f772e14ebb902d31c168a265d8f03c3ac2b657a322255b960dd77263dc9832e96991cb5267b6298213
theorem b658:Impossible (0x100200001102000800000000000000000000,0x48228269ae9000000000000000000000):=k 9 6 10 0x16d4209b9c4ad292961b8d3a06789960a529875c192f12c5aed0bde9fb98f066b4c75133c6334c3a80e0b
theorem b659:Impossible (0x8000200001102000800000000000000000000,0x100048228269ae9000000000000000000000):=k 9 5 9 0xa341ba53033f13631c9f08e0cc1da50297c067f184dccd46b218dca0b
theorem b660:Impossible (0x200001106000800000000000000000000,0x8100048228269ae9000000000000000000000):=k 9 5 13 0x1f9c52907c530f18013ae463347975e0a9ba8e7066335a4c5498ccb35a946181cb
theorem b661:Impossible (0x200001102000800000000000000000000,0x810004822826dae9000000000000000000000):=k 9 6 11 0x169908434dd6734bc16e81982995d30cb329b1831598c1b24ea0bc729522ed52393f34608c984d1e45605d4d02548578aa4dc95267822ac8b
theorem b662:Impossible (0x200001102002000000000000000000000,0x8228269ae9800000000000000000000):=k 9 6 10 0x1cd6ce9eb4c1fbfc01e45b657bb2a96e7aa280b3e6081f85a8e4ebb568eafdc8f41c6d02439f7753201ebccf6956a30ad36eaad29cf9a6dd2d568fc2deb
theorem b663:Impossible (0x200001102000100000000000000000000,0x8228269aeb800000000000000000000):=k 9 5 10 0x152e527650ae9384f5a9213aa560f7aa4d9016949a97c1c6a9e45ae50603
theorem b664:Impossible (0x200001102000408000000000000000000,0x8228269aeb900000000000000000000):=k 9 6 9 0x3ae1412152ad009aa5295894d551e35af9284c202f156bcd28d51b1633528738301b0417f8c8b
theorem b665:Impossible (0x200001102000420000000000000000000,0x8228269aeb908000000000000000000):=k 9 5 9 0x116a9d4f427dacdd425709c095e198437078a2605c9f13446610df0b5a93
theorem b666:Impossible (0x200001102000400000000000000000000,0x8228269aeb928000000000000000000):=k 9 6 9 0x2a81eb7a9771af58ed4da05f0d36cabd6b9818956785ad49a96b9d4c03a6e358483a61196e72e34dbed3804a8494c5b335daf48a9360bb466a16ac4a91b8d36012c985b92d6a3
theorem b667:Impossible (0x200001102010000000000000000000000,0x8228269aebd00000000000000000000):=k 9 6 10 0x1cd5a49c2826bd1cd3ae3cea9186709587352b5261a8ce6a1ea7e10a56a4f555257b052612d3d4f7394d955f2e16845251a0dd50e17b2fd784a2c98c1c8f550e8494a4c8b
theorem b668:Impossible (0x200001102000000000000000000000000,0x8228269afbd00000000000000000000):=k 9 6 9 0x1ea04f34094727e563e93d72aa4955238d4a92b79d1474b675a418655549a56ca17aa52a46458b3
theorem b669:Impossible (0x200001900000000000000000000000000,0x822826bae9000000000000000000000):=k 9 7 13 0x327334702153360304634bc53c7e5c0a952c460a235a562ccf39965aaed347e1aed33e1c53146de46a588d97c0f214dbe0d5628780792267548f0995970126463c1180319165cc5327e07993a966962433598c189d298b
theorem b670:Impossible (0x200001180400000000000000000000000,0x8228a6bae9000000000000000000000):=k 9 6 10 0x3938742294a99e8308126c2a20c26ad968f8403e1c22b4020f8e84d4ad62b8a2d4b11827969861192ceb1ce668603dce0c4eb9b286e4d541927ccc9cd998d2d2b
theorem b671:Impossible (0x200001180100000000000000000000000,0x8228a6bee9000000000000000000000):=k 9 7 10 0x9a2b390da25ac2681ea4ac01eaeaa16ac3a93b27aa8b0b6af955bf1d08090d468b5ad4b11b4db062afc38a50806170f546f009370eb5a9683066819aa669444e80a949ae8b056f31b6741c275b5643
theorem b672:Impossible (0x200001180000000000000000000000000,0x8228a6bfe9000000000000000000000):=k 9 6 9 0x64f642b0a565c60293a95a01a9e8411a28aac97a4e3aa04d3175866829e93d9a1f96034ae93192ac20a643
theorem b673:Impossible (0x200003100000000000000000000000000,0x8228aebae9000000000000000000000):=k 9 7 12 0x52c9d2ad209b35498c79ea2901a275c8c474a17b654f23f542538149d2b464ec78e4d9811b32722db32760042a718651c1856232e7191ae952f61a904cf2a183615614c086803123118b3
theorem b674:Impossible (0x200001104000000000000000000000000,0x822aaebae9000000000000000000000):=k 9 5 10 0x295d6ef6315a584f00170950834203c26488dfc3a589a152a0c8b
theorem b675:Impossible (0x200001100000000000000000000000000,0x822aaefae9000000000000000000000):=k 9 6 10 0x40f528ce150418283c6ca2306e9039574688b159a31847592b1106a4a31553a5659a61d700a741aa382d0a80dab46694ed475966984c6bd460418334a7066a86958b3
theorem b676:Impossible (0x200040980080200000000000000000000,0x8229249249000000000000000000000):=k 9 5 9 0x129b6f24b7e2d6dac4e6bc9aa5e780eb3f5c2606bc6815530d9243206073
theorem b677:Impossible (0x200040900080200000000000000000000,0x82292c9249000000000000000000000):=k 9 6 11 0x31b3787015afa8ad1d0ac11a0542d2672ae6bfa0e70ce69e646440902f2c7342eb8736c95505ac6b848cd92e20e6699ac735434962d6237cea5c84894d8b
theorem b678:Impossible (0x200040904000200000000000000000000,0x82292492c9000000000000000000000):=k 9 5 7 0x59b19da92d95e9298edfae5227e2ed264652aee4f5a506b
theorem b679:Impossible (0x200040900800200000000000000000000,0x822924d2c9000000000000000000000):=k 9 5 7 0x426ca2c56fa242f6f44ade8901b6787238613600deb
theorem b680:Impossible (0x200040900020200000000000000000000,0x822924dac9000000000000000000000):=k 9 5 9 0x5a7d263f2f4c0253522ab59537ae269b3d2851c362d3d6e44523
theorem b681:Impossible (0x200040900100200000000000000000000,0x822924dae9000000000000000000000):=k 9 5 9 0xe5307b4a8ca54e1e8e33c10fe5c5ea649b9a9d1f25cac91cd85301923
theorem b682:Impossible (0x200040900000200000000000000000000,0x822924dbe9000000000000000000000):=k 9 6 10 0xcb37ca4c90b6c957571d1e211fa56f19ac4deb426ac76cb076a8c096f4003d1ac46ca85ae96948be241a2db639e6452e58283301ce2ed3898e874b4f80c2ae616b7ac6b
theorem b683:Impossible (0x200040120000a00000000000000000000,0x8229a49249000000000000000000000):=k 9 5 10 0x14c15eca64fd33564b7b30724cfadcb85efb1c4d5a2d7034d66893
theorem b684:Impossible (0x200040120800200000000000000000000,0x8229a49249800000000000000000000):=k 9 5 8 0x176edeab95b7993059502c86b3456adf400e8301b1ca2fca11b332749726930deb
theorem b685:Impossible (0x200040120000200000000000000000000,0x8229a49a49800000000000000000000):=k 9 6 10 0x4a9ab54cd6cad335cbdc7b5d0eb3948009f6991001f6b65d4b8f8f15326d6aac0c8e2141e972a6440e4dab0da54e7d48139de9da58634deb
theorem b686:Impossible (0x200040182000200000000000000000000,0x8229a69249000000000000000000000):=k 9 6 11 0xf69a997966550b645ab5ee3a1c2d414194ab5182412858cd62f54dbc8e96830c9a01262b4ca94c846e534679374fb5e95669a22064c8f29d56b9649b3b268b44881c8f9a26dc19ca60623
theorem b687:Impossible (0x20200040180000200000000000000000000,0x8229a6b249000000000000000000000):=k 9 6 13 0x1f9f2054a3d10191aa1d21b1c846c5a3c7d672806e040d70b6528423e4931b885c786dabd6b3648d803069e4dca590f80c93d389429a0296a70eb91827447326804093
theorem b688:Impossible (0x200040180000200080000000000000000,0x20008229a6b249000000000000000000000):=k 9 6 12 0x1f2278cb0a1e58660ea3fcca6830f2e1118968bc79f784806e196852f53209b9968725d4af17558255f31031a72bc78d1ab
theorem b689:Impossible (0x2000000200040180000a00000000000000000000,0x20008229a6b249000080000000000000000):=k 9 5 6 0x21716e057bad932442950a7c5aa9e429c90eb
theorem b690:Impossible (0x2000000200040180000200000000000000000000,0x20008229a6b249800080000000000000000):=k 9 7 12 0x36b909f593651330098ba6817e7d9ca40bcb12da9f299018d6c3b483138e4935e99a418c3adb6c03b324634d33e95af42e449c99edb3e49b975e36dc08dbe656b6dadb40b91c4d4536664db6a0ca6cd5b04b01893
theorem b691:Impossible (0x800000000200040180000200000000000000000000,0x2000020008229a6b249000080000000000000000):=k 9 6 9 0x3e4098f2a2b446c5b54642bddf2aa3c847161354fe5400635da5988b5e9b0b591928504634cd56fc4c253439335906440033db75893
theorem b692:Impossible (0x200040180000200000200000000000000,0x802000020008229a6b249000080000000000000000):=k 9 6 9 0xcc897ccb01a64332c7a0540912be603350631e871619323d2808d122acd6f93c61b931ca0949508ed2c311a64eeb
theorem b693:Impossible (0x200040180000200000000000000000000,0x802000020008229a6b249000080200000000000000):=k 9 6 11 0x35d025c68d374266a9b9304890974c8d301b2e2c3325d61b588f941a845668f9961882a12c72e434cf6e17bdd943e09311a2341a1950978de528e4ef225c5b0df223c5dcb3
theorem b694:Impossible (0x200040100020200000000000000000000,0x8229ae9249000000000000000000000):=k 9 6 11 0x364439e55c940e040932888cb8c4939b2b8121511b97ea340b34fd519f2d5e40c4333855a70214723070e0b65ea031291893
theorem b695:Impossible (0x2000c0100800200000000000000000000,0x8229ae9269000000000000000000000):=k 9 6 12 0x356e75450855aa719bae74ca9bf12a5530a8e6c42f6bc50fea6e45651d61378e404859c2250e567422f532494d489756091222b1fa896a6c9c5603
theorem b696:Impossible (0x202040100800200000000000000000000,0x82a9ae9269000000000000000000000):=k 9 6 10 0xd57bad0c8c013c1b9cae3459589702ad33791222c46ca2c0480cf69176325864aeb4c9170d8bae7b72bdad8b
theorem b697:Impossible (0x200040100800200000000000000000000,0xa2a9ae9269000000000000000000000):=k 9 6 10 0xb495390249b2cc127460d8cc9ae7820ed369222adb264dc84b3db61867356baf1111ede4166f1c409743
theorem b698:Impossible (0x200840100080200000000000000000000,0x8229ae9a69000000000000000000000):=k 9 6 10 0x3f2e7da848b15bb4c5fe5693690e5bfe4592cfcf935a0530c9270bdac86fd0d071c7c3fc85715165560b7ab6023
theorem b699:Impossible (0x200040100080200000000000000000000,0x8a29ae9a69000000000000000000000):=k 9 6 10 0x5b27990a857c265bf1c0939b94a614430d7247882af060b14078d7063b678616b34464523
theorem b700:Impossible (0x2000c0100000200000000000000000000,0x8229ae9ae9000000000000000000000):=k 9 6 10 0x36830d9879cd5e01e45aedc251bcdc2e9b518a14baa6c917854304aad1ceba3394d0da1d575340f72a045830472b178246bccd1ec70136e1365c50d46d643
theorem b701:Impossible (0x200040100000200000000000000000000,0x82a9ae9ae9000000000000000000000):=k 9 7 12 0xe5c0caca64ed5cb11a4dc203cf3c9225ef84cc02df99a70881a70806c021bd33503ce68d66962d79ad309a2c206ab554393a635f248614b7f6110168a34d921e5673786e319a75cc1942d72c4743
theorem b702:Impossible (0x200040120900040000000000000000000,0x8229249249200000000000000000000):=k 9 5 8 0x1344498a767b4e0322700bd40a29d962a03
theorem b703:Impossible (0x200040120800440000000000000000000,0x8229249349200000000000000000000):=k 9 5 9 0x29489c36d41bb7e022e89aa4dbd95d3f5f250e09361b6f264fd29cc1bd3962a145bceb
theorem b704:Impossible (0x200040120800040000000000000000000,0x8229249349600000000000000000000):=k 9 6 11 0x19b2569d1ad4397951b9c5753676b48f691763ac8cd63816b47ae1c3bd72ad1974e0a907a92ecb24edef494c55526422ec6231dba7aa48b3a72073
theorem b705:Impossible (0x200040120000040000000000000000000,0x8229249a49200000000000000000000):=k 9 7 11 0xd963824481cb2dac5e69974b7ac56c3d40a1b65cf47001b541a5eb652afd36537b653986dd2dcb11ed7aae1ef84d8e211c2506d582e4c066b17d27ac698269001b5cf65a0a18234618b3
theorem b706:Impossible (0x200040900010040000000000000000000,0x8229269249200000000000000000000):=k 9 5 8 0x86a9ca0010d7b553b50336b35a5b58b87346d5e08b
theorem b707:Impossible (0x200040900000040000000000000000000,0x8229269259200000000000000000000):=k 9 6 13 0x212d7ede00d2837926dd85171619e4bd6b5daa2d91b9057d6c4c768ed7291ca42bd2e53070af18d38480166796efb7fa5eb901c1642d922367ea0cd87801893
theorem b708:Impossible (0x200040180010040000000000000000000,0x8229a69249200000000000000000000):=k 9 5 6 0xa553c48f909a031a709aa0ae430c8d70ca8f6b
theorem b709:Impossible (0x200040180020040000000000000000000,0x8229a69259200000000000000000000):=k 9 6 10 0xf4b9e4b234584ad684a0678bc268a94e24e6c4fd27459b5400143a91826ddb8e5e966bc34f14b1a90230060100fb2b5893
theorem b710:Impossible (0x200040180000040000000000000000000,0x8229a69279200000000000000000000):=k 9 6 10 0x8cb6d51c7018adaa1d55ec9d3ca6e9ec5fd7a094b6e8c4990f330289ab669c5574a25f4807191210f6b01ac4351511a8dadab
theorem b711:Impossible (0x200040100820040000000000000000000,0x8229ae9249200000000000000000000):=k 9 5 8 0xf4edf2b633ca1c2b35025af0a54fccf2836183a5c047b12d2cd9e67523
theorem b712:Impossible (0x200040100020040000000000000000000,0x8229ae9a49200000000000000000000):=k 9 6 10 0x3285f8a232da2c8dbc5ea5ab8fd00389c6de3c956b624e61b42b76b3314b0d0e5e96cacc513c05ae58d723
theorem b713:Impossible (0x202040100802040000000000000000000,0x8229ae9269200000000000000000000):=k 9 5 9 0x1476c2e5cbe33ca2a4203612ba35db8c84d8032a1d183f3
theorem b714:Impossible (0x202040100800040000000000000000000,0x8229ae926b200000000000000000000):=k 9 6 10 0x25bbdcd9e7600e2c0481c58e06b0cb07004db507c38c8d437b9fb8890036c950deb421b203419173354380556ed9061100ce994238c9520f6b
theorem b715:Impossible (0x200040100800040000000000000000000,0xa229ae9269200000000000000000000):=k 9 7 11 0x5a5c11e8b6010af872bd454d390f32835c1904e428bd0caa4a3dac36952cbd6c68a64cf6b0f0fc219ed207b419d16d785f6492344a1ccd784cd0222c07a3acf0529e7a816ace546f167a80d4723
theorem b716:Impossible (0x200040102000840000000000000000000,0x8229ae9a69200000000000000000000):=k 9 6 11 0x316d69b9b3aa8655e9e201c4e964e74b29ae969647292ac1b8de690d64a51bd07e6092aa268139ea5cb929c0648f4b
theorem b717:Impossible (0x200040102000040000000000000000000,0x8229ae9a69a00000000000000000000):=k 9 6 9 0xd5e6e142b5f808b7c801a667238509ad594dabca6b564304e1116091b8df3f78b066d1cebe1481ac028e164391511f850a014683
theorem b718:Impossible (0x200040100000040000000000000000000,0x8229aeba69200000000000000000000):=k 9 3 7 0xa70053b8155422
theorem b719:Impossible (0x200040100800401000000000000000000,0x8229249249240000000000000000000):=k 9 6 11 0x166ea5463b4830f53c5e520c363d6096e7a92af06d91afe50d367be28862596d363716a111c565113ada4c5ad1a64386cea5d098b5e3
theorem b720:Impossible (0x200040100800101000000000000000000,0x8229249249640000000000000000000):=k 9 5 9 0x32dca3651457e5f0acb2c86d9fbc318ed625ac93a3
theorem b721:Impossible (0x200040100820001000000000000000000,0x8229249249740000000000000000000):=k 9 3 4 0xed54ade818b
theorem b722:Impossible (0x200040100800001000000000000000000,0x8229249269740000000000000000000):=k 9 6 13 0x836c9956b928aadbc344f01670a67c59fc3ccd1119b5de449532322c76c852fd32567acd7a9263b56b2262324a64f6c9713a9b844e8bc08db25344bbcd16a343d6c9d3c56b443
theorem b723:Impossible (0x200040120000801000000000000000000,0x8229249a49240000000000000000000):=k 9 6 10 0x3180d94e6cbe936e64f5836464d93678edfac0397b5c2f7b81a77920e78589d6d013583e312cb6e1e032f1761ab
theorem b724:Impossible (0x200040120000001000000000000000000,0x8229249a49a40000000000000000000):=k 9 7 10 0x35402ddaa8e6a346183472a722da9ce2816b9ef26535926f8c4ef261bb1e0d84d9e02739af005897394137a7273a5b281f6b3500c4706a026b12c55410150187069be6f9435b9e0d366e43da3470834b6adeb
theorem b725:Impossible (0x200040180080001000000000000000000,0x8229269a49240000000000000000000):=k 9 6 10 0x1697232b2c5c86c05be78e8e27394e6c4e56b28a7cf8634aa5271b8d11c7cca83efca6cc69a9767cf106c89b432198d968e21811e6b
theorem b726:Impossible (0x200040180020001000000000000000000,0x8229269ac9240000000000000000000):=k 9 6 11 0x62c28b0286af4a8a5d4e0d851566dc7ca470e38d4fdf87a26a627c4d13f7d135287daa0837306273e56a23830520c6e615a5d0d2a3661fd26c063574463
theorem b727:Impossible (0x200040180000001000000000000000000,0x8229269ae9240000000000000000000):=k 9 6 10 0xcc85517fbc56e879bc3c50608d43574a80066b4406da1e910f94a6fd765c3f5e4db559c3a552da98b
theorem b728:Impossible (0x200040900000001000000000000000000,0x82292e9a49240000000000000000000):=k 9 6 12 0x232d79e4cbcfa288b48007d9f203fb22385f21cfeb8625acdfa842f01a6587166b5848c69c2740b362
theorem b729:Impossible (0x200040100020001000000000000000000,0x8229ae9a49240000000000000000000):=k 9 6 11 0x94baa835a2701180df0830ae5214b90bc1589cb612940543395625e0ed658498a72dc44dc063d244a64cbea99a6dce32bcd32434c8b34e71374f5ca736a120acc6b88ce518d4723
theorem b730:Impossible (0x200040102000801000000000000000000,0x8229ae9a69240000000000000000000):=k 9 6 12 0x949091098f1657ccd4d862cbc756bb53bb8a6df786dfbe4b41ab5f46384d9674d16ad0ad21bad1301bae574b80d7c683
theorem b731:Impossible (0x200040102000001000000000000000000,0x8229ae9a69a40000000000000000000):=k 9 6 8 0x196942fa5faa190d369102a8c26d0c29ab45aa7400339a636abba1e6ebd5117f4634c7823d06004b
theorem b732:Impossible (0x202040100080001000000000000000000,0x8229aeba69240000000000000000000):=k 9 6 14 0x17239e1fab73c710136362e054092a9677cca87941d6683a91e152c4655600719622af0c3
theorem b733:Impossible (0x200040100080001000000000000000000,0xa229aeba69240000000000000000000):=k 9 6 10 0x2d2475201156a47a1a45d8c10af2aa59108d8ad280cff93541b071f8e1be58f11c232a7909cf0d399a82c5401045cd7437aacf0013c3248ad520188cc723
theorem b734:Impossible (0x200040100000001000000000000000000,0x8229aebae9240000000000000000000):=k 9 2 3 0x95b3c0
theorem b735:Impossible (0x240040180000008000000000000000000,0x8229249249241000000000000000000):=k 9 5 8 0x84edf4971c54bb58d624b9aa7dfa791086cb5ab
theorem b736:Impossible (0x240040100000008000000000000000000,0x82292c9249241000000000000000000):=k 9 6 13 0x428b7e38246fe1ea55e0c689922c20516701183126395ae44395185e3790d9a1bec450b321a178de2cfa1a64086ad4d0b073f585e23dae56809052558a62b1488c8982d13b531293
theorem b737:Impossible (0x8200040180000008000000000000000000,0x48229249249241000000000000000000):=k 9 4 5 0x9953e33b5822780d6ac89b2d5a0a44643
theorem b738:Impossible (0x8200040100000008000000000000000000,0x482292c9249241000000000000000000):=k 9 7 12 0x46612c58e7d647ea430625fa8de990bc8a122cdc08918d3a5460158c4ab1047e1c4988dc51a6a4d526b529a3001673749e9951ad4a7a90c188f6b356aca11b159a90d4a4de03eb6b11913
theorem b739:Impossible (0x200040120000008008000000000000000,0x8048229249249241000000000000000000):=k 9 5 9 0x2a58f40490962189a126257b01275714258a5eb
theorem b740:Impossible (0x200040100000008008000000000000000,0x8048229269249241000000000000000000):=k 9 7 13 0x7912e235ebe4a8221638db21f14615522f822c062b66ff144e48b08b11ed7093eea7dbe76a83da24f86174bb7bd5563b70f85e5897c9fa71eac5a4d0be46129f16abd1b58a7455287ac488699dbc482bc369498d3
theorem b741:Impossible (0x200040180000008000000200000000000,0x8048229249249241008000000000000000):=k 9 5 10 0x16681df2a7aa76b1ac46d8d3618702a1cfe88989603793a140d64301a45dab
theorem b742:Impossible (0x200040100000808000000200000000000,0x80482292c9249241008000000000000000):=k 9 4 7 0x256a917217f9feb6b122cd12113
theorem b743:Impossible (0x20004010000000a000000200000000000,0x80482292c9249a41008000000000000000):=k 9 5 10 0x56d5639c7383902782d0a938d395bb5cad5264346f160700093
theorem b744:Impossible (0x200040100000008000000200000000000,0x80482292c9249a43008000000000000000):=k 9 7 11 0x2946f1af8368484465bb434045824c46c57952b768f6e1f0849a92123c48a4a18d6e3448c5e53c51ae44520a8934670a47f646fc1a244f2263465bea37e560c49ae7e8682c0501a648b0610d7b5a90ab
theorem b745:Impossible (0x200040180000008000040000000000000,0x8048229249249241008000200000000000):=k 9 6 8 0x36d22fb40707894f54ed63588d51d9aaf2c5691312df2e4d222ed5c25ab46a805a6a22624b354643
theorem b746:Impossible (0x200040120000008000040000000000000,0x80482292c9249241008000200000000000):=k 9 4 11 0x109da160d0850122332846c57ebb423
theorem b747:Impossible (0x200040100800008000040000000000000,0x80482292e9249241008000200000000000):=k 9 5 10 0x2657225b782d1bf288fc19569905c191e349a64346f16070023359aa41bc38a9b6e03e188
theorem b748:Impossible (0x200040100000008000040000000000000,0x80482292e9a49241008000200000000000):=k 9 6 11 0x8cb17a78f621611425ab4056a069faf951c6f627a42e1cab850a38a3f0c4ba50da25ae66b85699e1ce588f225957392211ed6193c880ac587911b5b1293
theorem b749:Impossible (0x200040100000008000000000000000000,0x8048229249249241008040200000000000):=k 9 7 13 0xae8aafa621cc81cd023c6fc1f012f96884c857271a72b42f11b5fe46b4fe0f2259cd51c28b00701183126791ae2484a8dad498a89e29a1821c127942362b1044e121c59a0359b0950a58d6089fefd0a08843358491312cc6fd1176adeb
theorem b750:Impossible (0x200040100800000000000000000000000,0x8229249249249000000000000000000):=k 9 6 12 0x2942fa5dac3214dc628b359a2c71c3851dba7125135a6540b3855ac87091c698ac81bd7375c68258a890b322f565843644d05322226510d1662329bd7bd69c5617ad59a822073
theorem b751:Impossible (0x200040120000000000000000000000000,0x8229249a49249000000000000000000):=k 9 5 7 0xa584808a0212e115fac6b8a873044b7ad32d423
theorem b752:Impossible (0x200040900000000000000000000000000,0x8229269a49249000000000000000000):=k 9 6 13 0x43569d40689e02af5fd78a04d5c3c72499d29c4b4236bdd406797afac4b1dae435dd26521d56b019a78ed5ed7196a62c1138b3
theorem b753:Impossible (0x200040182000000000000000000000000,0x8229a69a49249000000000000000000):=k 9 5 9 0x9b543264e74325afbc6982568060c2cd29cf9ce68643
theorem b754:Impossible (0x200040180080000000000000000000000,0x8229a6ba49249000000000000000000):=k 9 5 7 0x25444de35ab7414e3eb8c989a2394d9a5ae1668c79603
theorem b755:Impossible (0x200040180000000000000000000000000,0x8229a6bac9249000000000000000000):=k 9 6 10 0x2953b90d31b803a2d52b039be689880a73878a89c7f58d7a4b921234c431749e20e364e8b4030ca9c0f799014ff344b62b1c6238ccd6af73d5a2ba72056f30a10c6b
theorem b756:Impossible (0x200040102000000000000000000000000,0x8229ae9a49249000000000000000000):=k 9 7 11 0x66af71bceb991009ab5d40de1356ba86aef2b403a501a07c05a643a19ab8e9536d06c916d951b5609226ca8c069b6533c025190d16e07daa31a7231cad7850293a8cc68de1791769ea6bfe888050c4b
theorem b757:Impossible (0x200040100020000000000000000000000,0x8229aeba49249000000000000000000):=k 9 6 10 0x8cc073c1138560b4ce558a88124ef6a0a7366739228021268df0380812c2b07d68b4f28835a8e13611093162c0d320711b9723
theorem b758:Impossible (0x200040100000000000000000000000000,0x8229aeba69249000000000000000000):=k 9 7 13 0x35688c7d23c82f0166b421f2d5d66c9686b3c94661f59248b05adab5e423846b01c677814aa365925b546358ad1180f146f621129fa78ae4200645c8f15ca5237d0fd4ab1cfab17c0a9c2810644603852a61e0c4b
theorem b759:Impossible (0x201000904000040000000000000000000,0x8269249249000000000000000000000):=k 9 5 7 0x6e7425f4a448129abe4d9f245a11b4d6ef6595891e603
theorem b760:Impossible (0x201000104000040000000000000000000,0x8269a49249000000000000000000000):=k 9 6 10 0x5b42b73859ed95c1a8406b448802bdae56984b5b975b9028e9d29c4a6a00deb0414aed44996d2ee02cb6ba188d1015b9acdb5d5114ebd48f0d6f8c0723
theorem b761:Impossible (0x201080100020040000000000000000000,0x826924d249000000000000000000000):=k 9 6 12 0x10d64b2706c3c00c7681c16ad1158e998ed52e0029c8d35a8f7f10d98204d2b15c8e901ad65b42a06635aba5117a3
theorem b762:Impossible (0x201000900020040000000000000000000,0x82e924d249000000000000000000000):=k 9 6 10 0x18b736fc5eb1e63b575aa5ea4bbae9252d72925a65cab94813736cb652b6a3d7558eda3d692beb25b6df7345b2ad645ea05f0f46b35e876a5fea24f06143ca4933c603
theorem b763:Impossible (0x201000100020040000000000000000000,0x82e9a4d249000000000000000000000):=k 9 6 11 0x6510c314899ed1e58c3cd7811e747b586d76ab5df8c007831260fdfa7b5a2c1cafcabdb64c9a281354d8618933c816df5993c29d534ec4c14adeb
theorem b764:Impossible (0x201000100004040000000000000000000,0x826924d269000000000000000000000):=k 9 6 14 0x28dc678dce511a529371a2cd934474a1b6181d2ab74364fb29cc860143cf73c4e2b5341b9cad8e9982ab3048f31854d48f72a4f352ec347b582d97d09d04aa0a1913
theorem b765:Impossible (0x201000120100040000000000000000000,0x826924d26d000000000000000000000):=k 9 5 8 0x76da76f93e0055950dd282734ddeb0a6163
theorem b766:Impossible (0x201000900100040000000000000000000,0x826926d26d000000000000000000000):=k 9 4 5 0x2a6726c2678e0da6e3ce6a8b
theorem b767:Impossible (0x201000100100040000000000000000000,0x8269a6d26d000000000000000000000):=k 9 7 12 0xe58167c295c2050af6b59b65430535a4cb007c60f180939182c51584b683137d2495801cadd6937a8d4ec893a66799adeb09a3cda7a64dd08c46887a93c783b76847d74cf1542b04fb9126f40cfd40827c1d244e95a13
theorem b768:Impossible (0x201000100400440000000000000000000,0x826924d36d000000000000000000000):=k 9 4 7 0x119fbd0be24cb123ac88b63d74293e3
theorem b769:Impossible (0x201000100400040000000000000000000,0x826924d36d400000000000000000000):=k 9 6 12 0x50d92dbc2a86d1f60c68f24b3a72453d4d67c79b7e9055f1c8acc168bc4d769403c59ac31593e568077b66d614e47af46cb6d2c28fb5b2a13e1bf43932300e086e6e47aeeb
theorem b770:Impossible (0x201000102000440000000000000000000,0x826924d76d000000000000000000000):=k 9 6 13 0x1c69cd03c0b929b3a1003397dad0aa6436dbc3126fb5f943338198a4e4117a9c49863a7263c51b6a24f2b549d3eb5188d50a922d06f37ef5023
theorem b771:Impossible (0x201000102000040000000000000000000,0x826924d76d400000000000000000000):=k 9 7 12 0xd682ab31da05d78a43268ee854dba06195a774e9db98f37247c0a2b187309b65876d0a672b4196d06184f5a0d188d0aa17590eaba4c3a62dcb1c57c6c878dcbcd47f7204f7345d8e99ee6c2b3f4fd5d623
theorem b772:Impossible (0x201000100800640000000000000000000,0x826924f76d000000000000000000000):=k 9 5 8 0xe35ef3daa4c4d9e0c16d92354c822d932781d0
theorem b773:Impossible (0x201000100800460000000000000000000,0x826924f76d200000000000000000000):=k 9 4 7 0x311e61cb68f2dbc90e6814f32bd1d2499e3
theorem b774:Impossible (0x201000100800440000000000000000000,0x826924f76d220000000000000000000):=k 9 7 14 0xb84135eb01b259b5498d509b75109ead21e566b24ea36e35e946c8521afd653d71cf0ad9c67caf6e322c0f2d9f0e55e6d53464302661de3903a22c964c3678ba8850e109aa4864b6ce1c0dd48f8543
theorem b775:Impossible (0x201000100800040000000000000000000,0x826924f76d400000000000000000000):=k 9 7 13 0xc795fb82913f16cfaa661368a6bdcde773c33ac73a5de7ea134db2b7a92c268f352c37a727a3f4fd492f87461759e4f283f4b0f2b4e6b5ea03734e3cf7327d8c3982917f16c567d5d08c76e9cb6d53453ad4844e34e9a7bad2b
theorem b776:Impossible (0x201000100000040000000000000000000,0x826924ff6d000000000000000000000):=k 9 3 4 0x18a84a1aa01eb
theorem b777:Impossible (0x1201000104000200000000000000000000,0x8269249249040000000000000000000):=k 9 5 9 0x8dc039a63d70cd59e3c44afccbd625a23c126d4a4cd6c04ca91a8c743
theorem b778:Impossible (0x1201000100000200000000000000000000,0x826924d249040000000000000000000):=k 9 7 11 0xc8668749d009019d046c9e829119c5609522295f404b450480ce824f86999bc58190cd0c0795a255b9779a3a3508e92934880cc06349a54395ad3275e8d53e374bc56accbbc36584d2592c9809daec8125ced4698900deb
theorem b779:Impossible (0x200201000180000200000000000000000000,0x1008269249249040000000000000000000):=k 9 6 11 0x1799bf4530c42c5a666fa618d125a6469641373980f9657cc1325cad9301ce4c9204b882230dad33a79a4c80e186cb00c5a93
theorem b780:Impossible (0x200201000100000200000000000000000000,0x10082692c9249040000000000000000000):=k 9 6 10 0x3960a3700961b4792464220e70624e56ce2046c0e46cb41be41e484b9143e5aa04940ab55a8460913e944940a806c5a93
theorem b781:Impossible (0x201000104000200200000000000000000,0x201008269249249040000000000000000000):=k 9 5 7 0x9ad63ed6f7d2409a5a74c80e863b74e99003ce1002798c1604c2ac1a93
theorem b782:Impossible (0x201000100000a00200000000000000000,0x20100826924d249040000000000000000000):=k 9 4 6 0x21ae344935d24b9b8d6ac868b3
theorem b783:Impossible (0x201000100000200200000000000000000,0x20100826924d249840000000000000000000):=k 9 7 11 0x12b64e245204d42609009910302d141690124d6740c8d013072a12c07958244f4c95ea4f72c0e824f8639c1b42789046b091d8d1d05dc6824ab58095d72b680938eb25ddb234c122580c1ace501e53e53589643449a93952ee8b54e03dadeb
theorem b784:Impossible (0x201000104000200001000000000000000,0x201008269249249040200000000000000000):=k 9 5 7 0x1b913f7224f0525eb1da2467a1c265ed3a3310d51a879a93
theorem b785:Impossible (0x201400100000200001000000000000000,0x20100826924d249040200000000000000000):=k 9 4 8 0x1cd3bf48884f1210d0ee5c6adac3225378b3
theorem b786:Impossible (0x201000100000200001000000000000000,0x20100866924d249040200000000000000000):=k 9 7 10 0x51b8e9c4f12657abb93a77922356b3459745cd968a4b884cab4c97088ab647c4c46a344824e9220904a868b2381eab51d046890d1ab4715a2a29d72b6cbbc4c4c951b2e775c28a25ea893526ab74eab6eb5618dadeb
theorem b787:Impossible (0x40000000000000201000100000200000009000000000000,0x201008269249249040201000000000000000):=k 9 6 12 0x11588a69d2c02b161ce9244b7d52485cfd6e94935fad5148d5dab14ad1237355af7f0b0c449b4cb1112d6f35c8f3b20c890d0e6c01279580ca6cd59c40b3
theorem b788:Impossible (0x40000000000000201000100000200000008000000000000,0x201008269249249040201001000000000000):=k 9 7 11 0x861faf2972d4a4d73953445eae55d62974b1754c76f5029c37b82c931cd813c158b3a656034ce5ee98ac458166134cbe0bf78d05954ca6c90b994d22520b26b71bc710d582446cad81e57c0a6970e899cadeb59a348025630194d71b3587016a995b1649b
theorem b789:Impossible (0x1000000000201000100000200000009000000000000,0x40000000000201008269249249040201000000000000000):=k 9 6 10 0x1da27ade1dd8916e96faa490b988d23d4935b8d6af545988d12357aed48a46236869348949b8d42603
theorem b790:Impossible (0x1000000000201000100000200000008001000000000,0x40000000000201008269249249040201001000000000000):=k 9 6 12 0x1e74e74b01dca6e9feb29a44a49ac58e378e21ab04d855a3412b6593d6095270c060b66a568900f2b71b37873298b
theorem b791:Impossible (0x1000000000201000100000200000008000000000000,0x40000000000201008269249249040201001001000000000):=k 9 7 12 0x22fde1c45dbc8ae8b99acd67910d5fe7298b751dac5659e5ebebbc8d01303b0c4f5c379bed4649301ba446ad8c59fe7e96b29d2c5ede2933e89a6222f55abf394c5a93750ef3595758ede079fade6c934c9d18b2b01ba44581663db
theorem b792:Impossible (0x201000100000200000008000000000000,0x40001000000201008269249249040201000000000000000):=k 9 7 13 0x3d7009f4048441cd013f86091203a8d9ae997515a668f2207799a3a35170463942fb5804f9591d8d153234026e1568d0480699bacf6d5e341229355a098003dadeb54a4dd381eeb69ebb5a1de4ce3b70306e6a4d8b
theorem b793:Impossible (0x201000100000200000000000000008000,0x201008269249249040201008000000000000):=k 9 7 11 0x12aa912c158b6f9501e1c4988d9502f2b87ad9f256311a23812359a8912e450e56b1595df0b62a4b05900d7317c6707b5bd63b44f3ccde39220189305ef8a1a62c95b642c9a11c65ab4514d96db72806c5a93
theorem b794:Impossible (0x201000104000200000000000000000000,0x201008269249249040201008000000008000):=k 9 4 5 0x768a6860d9e676e293
theorem b795:Impossible (0x201000100000200000000000000000000,0x20100826924d249040201008000000008000):=k 9 7 13 0x84787474e8ec23257474b1a3eba4e85becb71b65c082251778a4c884b9ad33413335e823c164a2b6b2e649d0505acdb8d6e7bcc780af5c3eb1db41c6e8a024dc6ed6197a1a795dabd5960351b940981888a066ac62cd1221ab
theorem b796:Impossible (0x201000104000000000000000000000000,0x8269249249240000000000000000000):=k 9 6 11 0xedabc3e3a89697841b4c80d8c798789321a741c00035148b21ca896ebb785111d0d39182278928608902437ac1100c852e0d5a93
theorem b797:Impossible (0x201000180002000000000000000000000,0x826924d249240000000000000000000):=k 9 5 10 0x1b962552c189a0139ba16054de004b06cbda
theorem b798:Impossible (0x201000180000000000000000000000000,0x826924d24b240000000000000000000):=k 9 6 9 0x2b4bbc3f4ac167c9dad52a9167a9a502e817371a75e5a311a636b019e548884ae422f40b9b2d366d61cce6d0ba4202a29d6e40aba0e74b4ae4c2d0b80c4b
theorem b799:Impossible (0x201400100800000000000000000000000,0x82692cd249240000000000000000000):=k 9 5 10 0x1cd2e7aab79a118d31a3c084889581cca6857d7aa2cce6e0125491603
theorem b800:Impossible (0x201400100000000000000000000000000,0x82692cda49240000000000000000000):=k 9 6 13 0x18b97c9311c11e578d1824d339a89313d20bf6b952e6d0d04a4673489409e84c36e9fb4c79559a2c224e68901a75ea917aa2cd06facd72595625913
theorem b801:Impossible (0x201000100000800000000000000000000,0x86692cd249240000000000000000000):=k 9 6 9 0x2ad05aa4f15af0c851734268dd2a581733a28de245517b58d166aa6889407d684c4988dda42113
theorem b802:Impossible (0x201000100000000000000000000000000,0x86692cd249a40000000000000000000):=k 9 6 11 0x16a2896092183b796d6be8f804bfc97152ac0189314d1c48a42af878dd177fa1628df5c18975481fc04bed6c912c06094248da21a8d79ba484226d5a2a979034e2b
theorem b803:Impossible (0x200000900800000000000000000000000,0x9269249249000000000000000000000):=k 9 5 9 0xedcc9f10bfbef2945af72c7c53d0963946e7ce1de4cbaac9775f8
theorem b804:Impossible (0x200000900000000000000000000000000,0x9269249a49000000000000000000000):=k 9 6 12 0x6aca50ba4d01e31673593c4f7a175596c4d5c6782e7aa2b080b8cb96a92ad1474743bcbd625aa5e9a90869e66cfebc421238347020a18b3
theorem b805:Impossible (0x200800100080000000000000000000000,0x9269a49249000000000000000000000):=k 9 6 11 0xcc8576a42e9dc64527c2f02a7ad38ed218334b5c8d3d68baf68a6cd2b38e0a94c0632b651ac40b3
theorem b806:Impossible (0x200800180000000000000000000000000,0x9269a492c9000000000000000000000):=k 9 5 7 0x42a3765aad944844d49554a14a9618680866b27e9033
theorem b807:Impossible (0x200800100000000000000000000000000,0x9269ac92c9000000000000000000000):=k 9 6 15 0x7340f05052a1573c43da68b14101ace69002f838ea6950e804cd5eb811699ab0c2684d0a6a353f4858b046796511c3073910c36b9521893445b9d5d11c55680461b5913
theorem b808:Impossible (0x200000180000000000000000000000000,0x9a69a49249000000000000000000000):=k 9 7 11 0x8d11a3935ac31e7b788d1a1a356970b65759d3653a5910bbd09aab51ad95e58e895604ef97931a59d6294251a1c629728a256ad2c46b930c53bcc468f3daec61366f63a810d549ea56683035c644b1a10d6a42b2f8b
theorem b809:Impossible (0x200000100800000000000000000000000,0x9a69ac9249000000000000000000000):=k 9 6 9 0x99220b722855885b592edfe33a5a62fb49566c32ebc84911e480b38ced674d56f82df6ac783
theorem b810:Impossible (0x200000100000000000000000000000000,0x9a69ac9a49000000000000000000000):=k 9 7 11 0x12af9b5b19d0460a0a4405b6751b0d5499c7a2c2c7e047b59ed13e0ce6af088790224b83aba858a9afc36b6251b0df3b44b4bb5b86188d0982f859ae78a81787c28130c42133dae46a55e0c4b
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 87 (s 107 (s 109 (s 126 b0 (s 122 b1 (s 120 b2 (s 116 b3 b4)))) (s 73 (s 133 b5 (s 115 (s 77 b6 (s 69 b7 (s 125 b8 b9))) (s 120 b10 (s 95 b11 (s 125 b12 b13))))) (s 89 (s 103 b14 b15) (s 81 (s 103 b16 (s 91 b17 b18)) (s 77 (s 91 b19 (s 115 b20 b21)) (s 69 (s 103 b22 (s 91 b23 b24)) b25)))))) (s 119 (s 91 (s 73 (s 65 b26 (s 77 b27 (s 71 b28 (s 47 b29 (s 29 b30 b31))))) (s 88 b32 (s 98 b33 (s 68 (s 133 b34 (s 143 b35 b36)) (s 118 (s 43 b37 b38) b39))))) (s 101 (s 133 b40 (s 127 b41 (s 97 b42 (s 85 (s 163 b43 b44) b45)))) (s 97 (s 131 b46 (s 61 (s 83 b47 (s 59 b48 b49)) (s 81 b50 (s 71 (s 85 b51 b52) b53)))) (s 95 (s 81 b54 (s 85 b55 (s 77 b56 b57))) (s 81 b58 (s 77 b59 (s 85 (s 61 b60 b61) (s 73 b62 b63)))))))) (s 115 (s 77 (s 81 (s 88 b64 (s 91 b65 (s 76 b66 b67))) (s 91 (s 133 b68 (s 73 b69 (s 173 b70 b71))) (s 141 (s 90 b72 (s 144 b73 (s 72 b74 b75))) (s 71 b76 (s 151 (s 106 b77 b78) (s 61 (s 116 b79 (s 136 b80 b81)) (s 161 b82 (s 51 b83 b84)))))))) (s 89 (s 133 (s 81 b85 (s 71 b86 (s 161 b87 b88))) (s 98 (s 71 b89 (s 61 b90 (s 69 b91 b92))) (s 84 b93 (s 112 b94 (s 147 b95 (s 140 b96 b97)))))) (s 125 (s 98 (s 65 b98 b99) (s 103 b100 (s 118 b101 (s 138 b102 b103)))) (s 65 (s 81 (s 133 b104 (s 91 b105 b106)) (s 69 (s 103 b107 (s 133 b108 b109)) (s 85 (s 91 b110 b111) (s 133 b112 (s 61 b113 (s 141 b114 b115)))))) (s 83 (s 69 b116 (s 109 b117 (s 81 b118 (s 73 b119 b120)))) (s 71 (s 149 (s 73 b121 (s 85 b122 b123)) (s 161 (s 109 b124 b125) (s 131 b126 (s 155 (s 73 b127 b128) b129)))) (s 95 (s 81 b130 (s 69 b131 b132)) (s 131 (s 53 (s 98 b133 b134) (s 41 b135 b136)) (s 47 b137 (s 98 b138 (s 147 b139 b140))))))))))) (s 103 (s 114 (s 85 (s 131 b141 b142) (s 101 (s 130 b143 (s 137 b144 (s 81 b145 (s 74 b146 b147)))) (s 133 b148 (s 69 b149 (s 61 b150 b151))))) (s 120 (s 109 b152 (s 110 b153 (s 106 b154 b155))) (s 118 (s 125 (s 91 b156 (s 131 b157 b158)) (s 131 b159 (s 89 b160 (s 101 b161 (s 83 b162 b163))))) (s 109 (s 125 b164 b165) (s 110 (s 125 b166 (s 122 b167 (s 124 b168 b169))) (s 125 (s 131 b170 b171) (s 126 b172 b173))))))) (s 109 (s 135 (s 143 b174 (s 133 b175 (s 118 b176 b177))) (s 127 (s 86 b178 (s 142 b179 (s 100 b180 b181))) (s 147 (s 86 b182 (s 100 b183 (s 142 b184 (s 72 b185 b186)))) (s 143 (s 91 b187 (s 83 b188 (s 139 b189 (s 155 b190 b191)))) (s 95 (s 155 b192 b193) (s 139 (s 125 b194 (s 137 b195 (s 101 b196 b197))) b198)))))) (s 95 (s 125 b199 (s 101 (s 114 b200 (s 116 b201 (s 118 b202 b203))) b204)) (s 101 (s 118 (s 91 (s 120 b205 (s 130 b206 b207)) (s 131 b208 (s 139 b209 (s 127 b210 (s 147 (s 85 b211 b212) b213))))) (s 116 (s 78 b214 b215) (s 120 b216 (s 114 (s 91 b217 (s 133 b218 b219)) (s 110 (s 127 b220 b221) (s 78 b222 b223)))))) (s 127 b224 (s 110 b225 (s 116 b226 (s 120 b227 (s 114 b228 b229)))))))))))) (s 90 (s 107 (s 89 (s 133 b230 (s 115 b231 (s 103 (s 121 b232 b233) (s 121 b234 b235)))) (s 81 (s 103 (s 61 b236 (s 109 b237 (s 69 b238 (s 141 b239 (s 149 b240 (s 53 b241 b242)))))) (s 109 b243 (s 115 (s 83 b244 (s 88 b245 b246)) (s 121 (s 91 b247 b248) (s 91 b249 b250))))) (s 77 (s 91 (s 39 b251 (s 45 b252 b253)) (s 61 (s 63 b254 b255) (s 71 (s 67 b256 b257) (s 141 b258 (s 121 b259 (s 161 b260 b261)))))) (s 95 b262 (s 91 (s 69 (s 82 b263 (s 86 b264 (s 84 b265 b266))) b267) (s 83 (s 109 b268 b269) b270)))))) (s 109 (s 95 (s 121 b271 (s 135 b272 (s 142 b273 (s 72 b274 b275)))) (s 83 (s 127 (s 75 b276 b277) (s 143 b278 (s 103 b279 (s 151 b280 b281)))) (s 91 (s 77 b282 (s 143 b283 (s 125 b284 (s 137 b285 b286)))) (s 103 (s 75 b287 b288) b289)))) (s 101 (s 119 (s 127 b290 (s 133 b291 (s 91 b292 (s 121 b293 (s 103 b294 b295))))) (s 116 (s 127 b296 (s 95 b297 b298)) (s 114 (s 91 b299 (s 95 b300 (s 83 b301 b302))) (s 106 b303 (s 110 (s 88 b304 b305) (s 121 b306 b307)))))) (s 95 (s 121 (s 127 b308 (s 77 b309 (s 92 b310 (s 122 b311 (s 132 b312 b313))))) (s 115 (s 81 b314 (s 77 b315 b316)) (s 125 b317 (s 119 (s 81 b318 (s 77 b319 b320)) (s 114 b321 b322))))) (s 89 (s 103 (s 81 b323 (s 67 b324 (s 137 b325 (s 130 b326 (s 151 b327 b328))))) (s 133 b329 (s 98 b330 (s 83 b331 (s 108 b332 (s 138 b333 (s 128 b334 b335))))))) (s 103 (s 81 (s 137 b336 (s 112 b337 (s 82 b338 (s 122 b339 b340)))) (s 85 (s 71 (s 75 b341 (s 45 b342 b343)) (s 91 b344 (s 131 b345 (s 61 b346 (s 106 b347 (s 86 b348 b349)))))) (s 73 (s 125 b350 (s 69 b351 (s 53 b352 (s 61 b353 (s 141 b354 (s 149 b355 b356)))))) (s 69 (s 91 b357 (s 75 b358 b359)) b360)))) (s 91 (s 121 (s 77 b361 (s 65 b362 (s 81 b363 (s 85 b364 b365)))) (s 115 (s 77 b366 (s 81 b367 (s 73 b368 (s 85 b369 b370)))) (s 81 b371 (s 73 (s 75 b372 b373) (s 77 b374 (s 85 b375 b376)))))) (s 71 (s 77 b377 (s 127 b378 (s 67 b379 b380))) (s 83 b381 (s 59 b382 (s 75 b383 (s 67 b384 b385)))))))))))) (s 96 (s 103 (s 81 (s 122 b386 (s 132 b387 (s 137 b388 (s 107 (s 124 b389 (s 121 b390 b391)) (s 97 b392 (s 82 (s 157 b393 b394) b395)))))) (s 85 (s 109 b396 (s 114 b397 (s 115 b398 (s 120 b399 (s 119 b400 (s 108 b401 b402)))))) (s 91 (s 109 b403 b404) (s 83 (s 101 b405 (s 69 b406 b407)) (s 86 b408 (s 84 (s 73 b409 b410) (s 80 b411 (s 82 (s 73 b412 (s 97 b413 b414)) b415)))))))) (s 107 (s 83 (s 115 b416 (s 94 b417 b418)) (s 81 (s 73 b419 (s 78 b420 (s 98 b421 b422))) (s 89 b423 (s 91 (s 73 b424 (s 77 b425 b426)) (s 95 b427 (s 77 b428 b429)))))) (s 115 (s 97 (s 83 b430 (s 119 b431 (s 91 b432 (s 84 b433 b434)))) (s 83 (s 82 b435 b436) (s 89 (s 92 b437 (s 127 b438 b439)) (s 91 (s 73 b440 b441) (s 95 (s 81 b442 (s 69 b443 (s 73 b444 (s 65 b445 b446)))) (s 85 (s 71 b447 (s 59 b448 b449)) b450)))))) (s 109 (s 91 (s 143 b451 (s 133 b452 (s 153 b453 (s 163 b454 b455)))) (s 95 (s 82 (s 133 b456 b457) b458) b459)) (s 95 (s 121 (s 73 b460 (s 91 b461 (s 82 b462 b463))) (s 101 b464 (s 125 b465 b466))) (s 101 (s 119 b467 (s 127 b468 b469)) (s 119 (s 97 (s 83 b470 (s 78 b471 (s 68 b472 b473))) (s 127 b474 (s 137 b475 (s 132 b476 b477)))) (s 121 (s 91 (s 127 b478 b479) b480) (s 127 (s 91 b481 b482) b483))))))))) (s 84 (s 95 (s 118 (s 127 b484 (s 122 b485 (s 92 b486 (s 82 b487 (s 97 b488 b489))))) (s 110 (s 82 b490 b491) (s 82 (s 114 b492 (s 116 b493 (s 119 b494 (s 115 b495 b496)))) (s 70 (s 122 b497 (s 114 b498 b499)) (s 78 (s 100 b500 b501) (s 114 (s 88 b502 (s 100 b503 b504)) (s 122 b505 (s 74 b506 b507)))))))) (s 101 (s 83 b508 (s 75 (s 103 b509 b510) (s 91 (s 63 b511 (s 69 b512 (s 71 b513 b514))) (s 71 b515 (s 103 (s 81 b516 b517) b518))))) (s 91 (s 109 (s 83 b519 (s 71 b520 (s 107 b521 (s 65 b522 b523)))) (s 103 (s 121 b524 (s 120 b525 (s 125 b526 (s 118 b527 (s 119 b528 b529))))) (s 121 (s 85 b530 (s 133 b531 (s 141 b532 (s 69 b533 b534)))) (s 107 (s 125 b535 (s 69 b536 b537)) (s 119 (s 85 b538 (s 81 b539 (s 97 b540 (s 73 b541 b542)))) (s 115 (s 71 b543 (s 127 b544 (s 135 b545 (s 151 b546 b547)))) b548)))))) (s 89 (s 107 (s 115 b549 (s 121 b550 (s 120 b551 b552))) (s 103 (s 81 b553 (s 67 b554 (s 88 b555 (s 60 b556 (s 53 b557 (s 137 b558 b559)))))) (s 115 (s 127 b560 (s 71 b561 (s 135 b562 (s 55 b563 b564)))) b565))) (s 97 (s 75 (s 131 b566 (s 83 b567 (s 107 b568 b569))) (s 83 (s 63 b570 (s 57 b571 (s 81 b572 (s 51 b573 b574)))) (s 103 (s 85 b575 (s 69 b576 (s 81 b577 (s 67 b578 b579)))) (s 127 b580 (s 107 (s 63 b581 (s 55 b582 b583)) (s 115 (s 63 b584 b585) (s 63 b586 (s 67 (s 131 b587 b588) b589)))))))) (s 92 (s 107 b590 (s 103 (s 85 b591 (s 75 b592 b593)) b594)) (s 85 (s 100 b595 b596) (s 103 (s 88 b597 b598) b599)))))))) (s 108 (s 91 (s 81 (s 94 b600 (s 82 b601 (s 98 b602 b603))) (s 75 (s 114 b604 (s 132 b605 (s 60 b606 (s 69 b607 (s 51 b608 b609))))) (s 69 (s 82 (s 120 b610 (s 115 b611 b612)) (s 86 b613 (s 88 b614 (s 76 b615 b616)))) (s 63 (s 101 b617 (s 109 b618 (s 85 b619 (s 97 b620 b621)))) (s 66 (s 73 b622 (s 77 (s 39 b623 b624) (s 65 b625 b626))) (s 51 b627 (s 57 b628 (s 39 (s 114 b629 b630) b631)))))))) (s 95 (s 81 (s 107 b632 (s 115 b633 b634)) (s 85 (s 101 b635 b636) (s 89 b637 (s 80 b638 (s 83 b639 (s 88 (s 75 b640 b641) b642)))))) (s 101 (s 119 b643 (s 127 b644 (s 83 b645 (s 131 b646 b647)))) (s 89 (s 107 b648 (s 103 (s 126 b649 (s 133 b650 b651)) (s 115 (s 98 b652 (s 133 b653 (s 77 b654 b655))) b656))) (s 97 (s 83 (s 126 b657 (s 140 b658 (s 147 b659 (s 98 b660 b661)))) (s 85 b662 (s 80 b663 (s 82 (s 75 b664 (s 77 b665 b666)) (s 88 b667 b668))))) (s 107 b669 (s 103 (s 94 b670 (s 92 b671 b672)) (s 109 b673 (s 98 b674 b675))))))))) (s 114 (s 81 (s 107 (s 91 (s 103 b676 b677) (s 98 b678 (s 95 b679 (s 89 b680 (s 92 b681 b682))))) (s 101 (s 83 b683 (s 95 b684 b685)) (s 103 (s 97 b686 (s 137 b687 (s 67 b688 (s 157 (s 83 b689 b690) (s 167 b691 (s 57 b692 b693)))))) (s 89 b694 (s 95 (s 115 b695 (s 121 b696 b697)) (s 91 (s 119 b698 b699) (s 115 b700 b701))))))) (s 78 (s 101 (s 95 (s 92 b702 (s 82 b703 b704)) b705) (s 107 (s 88 b706 b707) (s 103 (s 88 b708 (s 89 b709 b710)) (s 89 (s 95 b711 b712) (s 95 (s 121 (s 85 b713 b714) b715) (s 97 (s 83 b716 b717) b718)))))) (s 72 (s 95 (s 82 b719 (s 80 b720 (s 89 b721 b722))) (s 101 (s 83 b723 b724) (s 103 (s 91 b725 (s 89 b726 b727)) (s 107 b728 (s 89 b729 (s 97 (s 83 b730 b731) (s 91 (s 121 b732 b733) b734))))))) (s 75 (s 126 (s 103 b735 b736) (s 135 (s 103 b737 b738) (s 63 (s 101 b739 b740) (s 45 (s 103 b741 (s 83 b742 (s 73 b743 b744))) (s 54 (s 103 b745 (s 101 b746 (s 95 b747 b748))) b749))))) (s 95 b750 (s 101 b751 (s 107 b752 (s 103 (s 97 b753 (s 91 b754 b755)) (s 97 b756 (s 89 b757 b758)))))))))) (s 120 (s 78 (s 98 (s 107 b759 b760) (s 89 (s 115 b761 (s 107 b762 b763)) (s 86 b764 (s 92 (s 101 b765 (s 107 b766 b767)) (s 94 (s 82 b768 b769) (s 97 (s 82 b770 b771) (s 95 (s 82 (s 81 b772 (s 77 b773 b774)) b775) b776))))))) (s 81 (s 132 (s 98 b777 b778) (s 141 (s 103 b779 b780) (s 69 (s 98 b781 (s 83 b782 b783)) (s 60 (s 98 b784 (s 118 b785 b786)) (s 51 (s 186 (s 48 b787 b788) (s 168 (s 48 b789 (s 36 b790 b791)) b792)) (s 15 b793 (s 98 b794 b795))))))) (s 98 b796 (s 103 (s 85 b797 b798) (s 118 (s 95 b799 b800) (s 83 b801 b802)))))) (s 107 (s 95 b803 b804) (s 119 (s 91 b805 (s 103 b806 b807)) (s 103 b808 (s 95 b809 b810)))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9.H4 :=
  OMA.AP216.finish OMA.AP216.closed_root
