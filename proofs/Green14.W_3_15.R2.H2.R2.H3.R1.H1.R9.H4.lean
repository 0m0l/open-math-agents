import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9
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




def initR : Nat := 0x40800000000000000000000000000
def initB : Nat := 0x1029141000000000000000000000000
def palCh0 : Nat := 0xb4a126202c35242ab0a82eae28aa749b9faca47030a6a23b9d3441373d90385c36953aa0549c97324048983e396a80889a3c7c9362434f4a778650633f8e949e994c9684428a7a6553444d8c57458f9252736e5a475675594667698d8b6d615e83895f5b8249874e7b7e7d917f7681515d4b5585
def palNc0 : Nat := 0xb6202aae9f9da8372824aaac703b742eb0959b41a2a63d39a430345c36543a3293979a3fa0984d4f998843779c404a4538903e8f487550868d843c578e62596a639e7c5380447a6e47498b429689694c8a929487915a658c5273615f6756467b837e6d5b7f5e7d814e51764b82855d55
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

private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H4 := by
  intro c h102 h113 h104 h111 h107 h120 h108 h96 h114 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hb
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 114 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl
    · exact h107
    · exact h114
  · intro x hx hb
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 108 ∨ i.val = 96 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hb) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h108
    · exact h96
theorem b0:Impossible (0x400140800450000000000000000000000,0x1029141000000000000000000000000):=k 9 4 7 0x12b6ea0f0dae33e02cdca806968937c2b
theorem b1:Impossible (0x400140800050000400000000000000000,0x1029141400000000000000000000000):=k 9 4 6 0x854c917f4023300abbc807c95643
theorem b2:Impossible (0x400140800050040000000000000000000,0x1029141400000400000000000000000):=k 9 4 7 0x99ab365859b95b744db3e13266a33
theorem b3:Impossible (0x400140800050000000000000000000000,0x1029141400040400000000000000000):=k 9 7 10 0x1724c96225cc7689e28a80696eb74be92c85b2c69ba59d60b7149b65cc89c24c466cdfe4b1a9a5e297326fcd6236d24cfee4d8336302339afd51bc1697d259b35a93875913f488d267a5e5c73
theorem b4:Impossible (0x2000140a00050000000000000000000000,0x401029141000000000000000000000000):=k 9 4 8 0xb491779ab4c86970a8b53901a5ed63441be3
theorem b5:Impossible (0x2000140802050000000000000000000000,0x401029341000000000000000000000000):=k 9 5 8 0x4a30869ad9315bad071c4dbb400836ebd2c76c26ef81e162ab4cabbceb
theorem b6:Impossible (0x2000140800050000000000000000000000,0x401029343000000000000000000000000):=k 9 6 11 0x45a34ca24ad3b0d5398562654cd78849a35cb80a41ba580e8f0a80ea46e0722b199c29338cd852365c9a337cad3286999227a5c25a888b4048d341ad4e595dd623
theorem b7:Impossible (0x80140800050000000000000000000000,0x2401029141000000000000000000000000):=k 9 6 10 0x6ab1388132ba3666c086d910f81b6a918708f29975babe6ea0681999577995a54cce28a4018adf55bd99d1dc12556ad3acb979535be70ef98a6a422623
theorem b8:Impossible (0x142800050000000000000000000000,0x2481029141000000000000000000000000):=k 9 6 9 0xf6f92f0f6b57d96bd69b8d5a351138c913c9160634f148b8d066d5649aa04e935703cae33e435dc6bd2a8898cd19a2181935a7e3
theorem b9:Impossible (0x140800050000000000000000000000,0x248102b141000000000000000000000000):=k 9 7 11 0x9682d5be0eccd734c5608d7215a40331b740a44cc0005f2549eadd40cabe4b163e3523e5af22f03c1a2b5e4b59854c7680e8e635499559bbe0655d578b1b702de54666c056ef5cb8a66b7bd3008eb2a401813
theorem b10:Impossible (0x2400140802010000000000000000000000,0x1029141040000000000000000000000):=k 9 5 8 0x5290d8201742319b74028ba5a100c849727748331b036aaea073b479973
theorem b11:Impossible (0x600140802010000000000000000000000,0x2001029141040000000000000000000000):=k 9 6 14 0x46d660f276d2ec174a60f2e9b374ccd86d102b2e74579a6f191e774b966683acdd05f5941b0e068f2d96389035077423
theorem b12:Impossible (0x400140802010000000000000000000000,0x2201029141040000000000000000000000):=k 9 6 10 0x24c65dbfd62196d0d63884064e2bc5ebf71c98dd634647e73b629cba2cedba597f5da6cf82665d08d193c26bde9c5ad86a4de6f2dd186f37ebac88e32edcf814cc1e763
theorem b13:Impossible (0x144802010000000000000000000000,0x401029141040000000000000000000000):=k 9 7 11 0x15cae5f86421f5f4accba81d291741b03526235c91faf848f7b1836169034183097a23ea5caabd529b75ad38182a4c1438f2c6392cc97095a10fab2e6836cacea48cd8ea9dab4e06c3
theorem b14:Impossible (0x140a02010000000000000000000000,0x40102d141040000000000000000000000):=k 9 5 10 0x45aa5a0d36866a972224d570324dbe6aafd54e5e13270721f66483690fab
theorem b15:Impossible (0x140802810000000000000000000000,0x40102d341040000000000000000000000):=k 9 5 7 0x3cb320f611660175983a2cc02e29c647b82d1ee05d67a969a20683
theorem b16:Impossible (0x140802012000000000000000000000,0x40102d341840000000000000000000000):=k 9 5 8 0xa0b2582d002e2b82a045b25a0db12405856ccc686d116fd065c2182a93
theorem b17:Impossible (0x140802010000000000000000000000,0x40102d341842000000000000000000000):=k 9 7 12 0xea3c4da6a25d90cfacccb9d28edb025b32e986ebf5d2d927d47172cc6a6e41fcb05f844e97ab2808398a8f1f903436d169774438a332866bf48c11ba5dd1add3330aeb245c38b7dd0168f3ace50f702e0681fb525825aaceb481cd683
theorem b18:Impossible (0x140a00010800000000000000000000,0x1029143040000000000000000000000):=k 9 5 8 0x54d2fd6394598c5c940eaf736453848872a6433f5108183
theorem b19:Impossible (0x140800010800000000000000000000,0x1029343040000000000000000000000):=k 9 7 11 0x1e4ab8a6490714ace81272aa4d02b4a9ca89496c34c9ad97d9d182544da4762c062ba19983a049ca8a4a985c53a1acd95b84c34491c1b2ec20c042004b92780920112a66a4dc068feb
theorem b20:Impossible (0x140a00010010000000000000000000,0x1029143040800000000000000000000):=k 9 6 10 0x286d2a33b20952b9c4a49884cc0118333f2f8621cab0059493e9a834a9e0f96008fab15b0019640286d3049acd6bd1224e3c1da5591dd52e4c4643
theorem b21:Impossible (0x140800210010000000000000000000,0x1029343040800000000000000000000):=k 9 6 11 0x256dd1578e11cd2fcdd6c7049c9da45263b3e1a6c3939acd4806d467441df86c12861b699a50412d156b9acd5b039c732660a900759c01c226e609430da25b891a8239b0da389381a663
theorem b22:Impossible (0x140808010010000000000000000000,0x1029343240800000000000000000000):=k 9 5 7 0xf36983c95a0c95a80996595354a0620ad1ba85e8b4c5852603
theorem b23:Impossible (0x140800010010000000000000000000,0x102934b240800000000000000000000):=k 9 7 13 0x17254b22cd0be28a401b66282466679ccb8cf345ee62993019a24c41451461cad2af0ac4cf2e78d23b82d23b164b68b9534c85ee3066cc1250ca691d8f8e1510e5c59ac4c66d9681270b976cbb35230c769001c936dae412302a4ad92783
theorem b24:Impossible (0x4000001400140800010000000000000000000000,0x1029143040810000000000000000000):=k 9 5 7 0x392ae3c04a2649e024bf046439cc904116081d280a3ed225c722b
theorem b25:Impossible (0x1400140800010000000000000000000000,0x4000000001029143040810000000000000000000):=k 9 7 13 0x2e08a22fa9c8de8916f34c9f585679fbc9be031a27e663b6486b1da3c92c581bd7890e958332d223326258e5f8b58c970078635c6dd321e264dc739b20600660d72ad3f07823323cdaeedc7610e87834c80d7132dcee9873
theorem b26:Impossible (0x1000140a00010000000000000000000000,0x401029143040810000000000000000000):=k 9 2 3 0x31c047
theorem b27:Impossible (0x9000140800010000000000000000000000,0x401029343040810000000000000000000):=k 9 5 9 0x111bee80dfe6a9079d7f79981f9a38c82d906b2a725595c80c1888306bc08992643
theorem b28:Impossible (0x1000140800810000000000000000000000,0x8401029343040810000000000000000000):=k 9 6 9 0x1e6e2b5af0790fd08b188d003caad06d824db2ab81ee4c84c1be11aa1ade7b46fc01cc5758b58169953
theorem b29:Impossible (0x1000140800012000000000000000000000,0x8401029343840810000000000000000000):=k 9 6 8 0x13325395cd0e49f91190ec04d41a3ccd3f555a931b1c0d9c8d62086dcf324c92429574143358ae6b742188fe96b
theorem b30:Impossible (0x1000140800010000000000000000000000,0x8401029343842810000000000000000000):=k 9 6 10 0x855658fa921ede636dde77df06d360b73a1e646bacb08ce5153acd0fe82b24b1d02ed1bdce242309b24f96c151c1a88e87f42341bf2ad0df82c08f16c30ed9933
theorem b31:Impossible (0x80000140800010200000000000000000000,0x1001029143040810000000000000000000):=k 9 5 8 0xa42f8a2cc93c1390bd491403c2d4ef44f46b7288b64cd886b
theorem b32:Impossible (0x80000140808010000000000000000000000,0x1001029143040a10000000000000000000):=k 9 5 8 0xd76898b4c52b4ce54e96981780c96d912d004ceae2b
theorem b33:Impossible (0x80000140a00010000000000000000000000,0x100102914b040a10000000000000000000):=k 9 5 7 0x436c96680c93d445cedba0adea191f22503218ad2a783
theorem b34:Impossible (0x80000140800010000000000000000000000,0x100102934b040a10000000000000000000):=k 9 6 10 0x14897624e5998df6b1466ec414b1e24e874ba04bacd62724e54481b6ef5cd0e127646c9778a091c8cce7365c0c8b81a5dc13242a6b9221a8aec59e7499855d88152493046b2212603
theorem b35:Impossible (0x4000000140a00010000000001000000000000,0x81001029143040810000000000000000000):=k 9 3 3 0x1b24707ab
theorem b36:Impossible (0x4000200140800010000000001000000000000,0x81001029343040810000000000000000000):=k 9 5 9 0x191d23d8b788963e8edcdf6b1209ac124cc5289a18560923f52d30b
theorem b37:Impossible (0x4000000140800010000000001000000000000,0x81201029343040810000000000000000000):=k 9 6 11 0x262b8f1c82992ee02668c83cd0629faf57166b11e289114fb11b64d911f6419dd3448822d068ad12434321822366605836111af07d36446a4d06bd1092eac92418b2b
theorem b38:Impossible (0x4000000140800010000000000020000000000,0x81001029143040810000001000000000000):=k 9 7 12 0x5666ab359a185609a50ff4b59264a6b2668a3cb0a49224c910085e17086038cc51020d61891d7a818188e11245287091ec4932e6168b8d8d06d81e02d5c89324c53d18add3d811c0c8b65a646211e2b
theorem b39:Impossible (0x4000000140800010000000000000000000000,0x81001029143040810000001020000000000):=k 9 6 12 0x46a0b29581951441f40cc920c24d0f0333accd42d0ccdb39a2668360fd4058588db6c25c920821e2a4e36dd5066603f9a2703cd6b9d7221980c8a6242e40c8b062b
theorem b40:Impossible (0x200000000140800010000000001000000000000,0x4081001029143040810000000000000000000):=k 9 6 11 0x124833013f415ce7ebd43995d53788c99ce46fa1ca43c75e23c2c5229116322cd4f2cceae7324a0208603c563fc4910ebe2b
theorem b41:Impossible (0x200000000140800010000000000000000000000,0x4081001029143040810000001000000000000):=k 9 6 10 0x1a700a9162923e29e291173d5127f4836c1aed2d7346a45c2ad086dfd58588d66ae488452b8a1c53852e2e4472421cad9c917419980fd7afc7010e2b
theorem b42:Impossible (0x140808010000000000000000000000,0x204081001029143040810000000000000000000):=k 9 4 7 0x22df0c44931d805bb5a38a
theorem b43:Impossible (0x8000140800010000000000000000000000,0x20408100102914b040810000000000000000000):=k 9 5 7 0x22516c80b6280cc6bc00e040249262ae7a261d68422b
theorem b44:Impossible (0x140800010000000000000000000000,0x20408900102914b040810000000000000000000):=k 9 7 12 0x41bb798a5ea24cefcf288663549c648157f1d83519a279210c0b44b3001a64883449a91742298cd303b6b9b90463cc6691fa960cf4b56b98a1a4d5a18b045e081924abad116f82a10e2b
theorem b45:Impossible (0x10000044800010011000000000000000000,0x1129141000000000000000000000000):=k 9 5 9 0xaca920bf6d826502bacc732beb367ac8f3baa182a9772028f1998d759610dcd6029209853
theorem b46:Impossible (0x10000044800010010000000000000000000,0x1129141000001000000000000000000):=k 9 6 10 0x324482ac32da832c8b361ac7122920fa70ff31db00a8014f402496633411e707f0d362f60f3480f189076335ba8407d58730c8012300ca0f2b
theorem b47:Impossible (0x10010044800010000000000000000000000,0x1129141000010000000000000000000):=k 9 6 10 0x1f913b08448c0335423bac12450740248a1561db3acdd5320e8229858f1ba126003
theorem b48:Impossible (0x10010000044800010000000000000000000000,0x11129141000010000000000000000000):=k 9 6 9 0x11487e4b2a5a055a74c3b1b278a56abc6eb6489f06f952e261ed7ca2740c388c6395e7e5cb31aa5865062464b0f2b
theorem b49:Impossible (0x1000010000044800010000000000000000000000,0x10000011129141000010000000000000000000):=k 9 6 11 0xe51e51f47bd1f5e979556cc890355a630cf129326ebc17961ed6334078c930103262b6163
theorem b50:Impossible (0x10000044800010000100000000000000000,0x1010000011129141000010000000000000000000):=k 9 6 11 0x26d124db759779da620ec35c88d72832bcd67303a6e3b6c126c40d864fd116b60654bad4b15a1095715c59668bbd405c88f06c1f3223bcda6445de25a4eab
theorem b51:Impossible (0x10000044800010000001000000000000000,0x1010000011129141000010100000000000000000):=k 9 6 11 0xca01da57b0ea6d5712f1ca2b5cb92e789ae4ab119668bae44759a6ec156dd70352c13ce05210a9d758adb305057915d8c7244f49acd8a61c4e409bbcab04ddea5cf3
theorem b52:Impossible (0x10000044800010000000000000000000000,0x1010000011129141000010101000000000000000):=k 9 6 10 0xc4488054af1da57dd6245cd48869d09d36895d20c481961a6d8ab380352bdca99b004dd65ccb6af166b962b746a259772ad4a59cf3
theorem b53:Impossible (0x10200040a00014000000000000000000000,0x112d141000000000000000000000000):=k 9 5 12 0x109f105e972f87e211311888513e505e9cbb1a5016913
theorem b54:Impossible (0x10080040a00014000000000000000000000,0x20112d141000000000000000000000000):=k 9 6 9 0x8b54af135ef6b416680cab8c911496cc64baac722df52d5b960b40e3c84af32034ef6b9e87d284f8e0b
theorem b55:Impossible (0x10000040a00014000000000000000000000,0x28112d141000000000000000000000000):=k 9 6 9 0x119ef194e7a50982d56924049623401531a6ab4c844f4b549663f4957f1c4d7a01fea7bb97a78868d7a5133f598ce6e9271a889a93
theorem b56:Impossible (0x10400040800214000000000000000000000,0x112d341000000000000000000000000):=k 9 5 7 0x7916371a6d576b45ba8fc6cb20b4cc956d164f36a0d3
theorem b57:Impossible (0x10000040800a14000000000000000000000,0x40112d341000000000000000000000000):=k 9 5 7 0x21847375bf386eb49d9fae5752e606e4cd64bef5e3939254c2b
theorem b58:Impossible (0x10000040800214000000000000000000000,0x40112d341800000000000000000000000):=k 9 7 11 0x1ac22de0949e67f36302819902b00aa4c076cd72a782ccfa40b81d4540ae122c6e11c2806eaab7ab808e564cd6b35be941aad35ae593335a039ace6e911729b63b48b70261b4bf1adaac69a95894c15200ccb
theorem b59:Impossible (0x10000040800014200000000000000000000,0x112d341200000000000000000000000):=k 9 6 7 0x769ad72c76801a708b149c5b0d1da2cff3a02b00558678a482f24a93fac5589012933e4a801853
theorem b60:Impossible (0x10000040808014000000000000000000000,0x112d341200200000000000000000000):=k 9 7 12 0xed955e3d7d5e3e6af079baa916b3530a492ed55954438b5699dad46710325a900654dd7948e6b906c4e5ebf2ac0100f8b46eb4dc7680c36a92c63b6d83b56b9accb93164306679e3d5974c7ae4c663481e6094980cab
theorem b61:Impossible (0x10000040800014008000000000000000000,0x112d349200200000000000000000000):=k 9 6 12 0xbc95725bc4a2e04b00cf4264c7fd96e10d331c16fa4a4c2807c90bd99c264f03c2d83f8b46cc1aef364b37440667698e00c29a2741508b
theorem b62:Impossible (0x10000040800014000000000000000000000,0x112d349200208000000000000000000):=k 9 6 12 0x84ae54995e0c44be4ab0aca696e1e6815667640c2a196495646dc1dd5918d80ccfd2a019950c66b408a6d3019bac0b2c57465422cf24148c7d654857fe6486b2202ca9590aa2603
theorem b63:Impossible (0x14400040800010000000000000000000000,0x112d141004000000000000000000000):=k 9 6 11 0xab79568a80474803c9e6198a522cf6d9ae6780eb79b253c79b75b6a7cb02b7a3ce2857075cd39acdd3cf88ce211a5cba6180ab6ae669720b
theorem b64:Impossible (0x14000040a00010000000000000000000000,0x40112d141004000000000000000000000):=k 9 6 10 0x18683328cc22152bd4696f996266298b3b3a5d164952ec9eaecc0658d877983be4184563c1f8
theorem b65:Impossible (0x14000040800810000000000000000000000,0x40112d341004000000000000000000000):=k 9 6 11 0x1cd5274d51559731c9864785487485975d1056b354916b95d6ea3c2a53366649a6eb483c51400a6194cdd714c54a983
theorem b66:Impossible (0x140000c0800010000000000000000000000,0x40112d341804000000000000000000000):=k 9 6 11 0x45980c151e30c6f148f200535cb37d174838f0ab0479f4ca03e33ce560b62904ccfd3940cd9315dab3305a33f4e9623
theorem b67:Impossible (0x14000040800012000000000000000000000,0x4011ad341804000000000000000000000):=k 9 7 14 0x361491445a3caab0a465a3c5e10f4b24a24874fb665d1568d6574b492bcee6d623580f149f864850415656b59cd860b10143cd10b139baf82a4536e7ca37831b6b5348ab2da42c66b4b487b59526b
theorem b68:Impossible (0x2014000040800050000000000000000000000,0x4011ad341806000000000000000000000):=k 9 5 8 0x1f923e5fe01549d2d9e1734fb4e9782ee6c53b5ad4ba35703
theorem b69:Impossible (0x14000040800050000000000000000000000,0x20004011ad341806000000000000000000000):=k 9 6 10 0x7e6e83cac81f6346195e10c1445d24b69b549e572065b67bbe6589cf11678c01bfc202a4164344e548a6dcf120291005aad1a3a0c90d2e07ca436b2a0af8e6b
theorem b70:Impossible (0x14000040800010000000000000000000000,0x4011ad341846000000000000000000000):=k 9 6 9 0x7a880a16d83dc86bf4c0076bb0558a95fe9f4ed6a3c0672b11fd16d83dc941a60e55a0d6b
theorem b71:Impossible (0x10004040800410000000000000000000000,0x400112d141004000000000000000000000):=k 9 6 10 0x44bba224d11afc45483b4a96229bda54fb29cbaade8301c2b7e8d154847095775da4996ded695702b6351e44f75a2440f35ac320c62e0b
theorem b72:Impossible (0x410004040800010000000000000000000000,0x400112d141404000000000000000000000):=k 9 6 8 0x7e48ff91e654d55279abcd272aa53cff20782db98a6e8bc952bd783cf52fc5e10ed9ea5f8745e6207a9d8ed216cfd23cd6b
theorem b73:Impossible (0x4000000000010004040800010000400000000000000000,0x40400112d141404000000000000000000000):=k 9 5 8 0x33e9d3fa8996cc88924922c29095665e0d5eefc35a278a4f2b98ed9ee3cd6b
theorem b74:Impossible (0x10004040800010000400000000000000000,0x400000000040400112d141404000000000000000000000):=k 9 7 10 0x32416c906991e1168b77da46bc12900ff2a43cc4688308ec7a97d6e3476ad645f91e1970bd7a629b1655a2c39255c8b0506153eb351e19fc9d3d05b305a0078b59ac1e346e623d4a2b15336db0483066a629a59577db
theorem b75:Impossible (0x10004040800010000000000000000000000,0x40400112d141404000400000000000000000):=k 9 5 9 0x45031154afd62372ec2a22e16e0531cefa5722ccf98514b
theorem b76:Impossible (0x40010000040804010000000000000000000000,0x400512d141004000000000000000000000):=k 9 6 11 0x6a706b940f7205f850ea69f541d8e1303da82f94a80fa7ed554ef4db381a7355af50116ae05c3b5966ce03c6a229bcd6db25c6dbaba7824c97030c817eaa3d2df6977a7ed73dbdab
theorem b77:Impossible (0x410000040804010000000000000000000000,0x4000400512d141004000000000000000000000):=k 9 6 13 0x126c41c87864b04a0ed01d707690fac78b5fe480654b4fbe53e661101659527f98ab1db38cdadb4cd4dc857c6c58edf4817c98a4158fc373
theorem b78:Impossible (0x10000440804010000000000000000000000,0x4040400512d141004000000000000000000000):=k 9 6 12 0x3aa1db6a066f6443925c9568b24a514e5e4ad6c48301ced525aaa02858b00890feb45458b9261f2f5728d3e572ba10e2b856b6f6a0f3
theorem b79:Impossible (0x10000040804410000000000000000000000,0x4040400552d141004000000000000000000000):=k 9 6 10 0x5a50f142e5de2a4cda0e788abab3cb709834f4872dc1a69173a668c57ead2848d3a2c56da6cf24d9d0769626cc8ae0b
theorem b80:Impossible (0x400000010000040804010000000000000000000000,0x4040400552d141404000000000000000000000):=k 9 6 11 0xab7d32de09aad6e62b4cf0a588d83faa8f52fe1adae66b76bb5305a5cc2b35ba45cb4972099add29613315f004a5c73
theorem b81:Impossible (0x10000040804010000000000000000000000,0x40004040400552d141404000000000000000000000):=k 9 6 9 0x1a973fd7d3d5e9573464f2109f0f563d4a938034f93045cfb68e7abd286bbc16292059b1a9200d32e7f3
theorem b82:Impossible (0x4011000040800010100000000000000000000,0x400512d145004000000000000000000000):=k 9 4 6 0x6aa91368e2244ff44415bed1641f43
theorem b83:Impossible (0x4010000040800010100000000000000000000,0x500512d145004000000000000000000000):=k 9 6 10 0x12d016ea90778e28062a862cd921de38a259ee518a58343bc7311a15bed16571f6873fa50d4417c3689f6966862ccd412e4e38bc748917283ae6137eb9a74b7d874fab
theorem b84:Impossible (0x4010000040800010004000000000000000000,0x400512d145004100000000000000000000):=k 9 6 11 0x357ea0bc7046c1146db58f6da45873f48776daa36e61903a0c2ea22bea80eae0a6b8da0c8e09393f5a08a0571b5b6816a49a8e7242b15f107c50681cd4b
theorem b85:Impossible (0x4010100040800010000000000000000000000,0x400512d145004104000000000000000000):=k 9 5 9 0x7ad9bd462a05bcd47359b4339b0b60bc5ab8a057e9d22964ba416fd4c34f914da88b
theorem b86:Impossible (0x4010000040800010000000000000000000000,0x410512d145004104000000000000000000):=k 9 6 12 0x12f661992d17e91650fb2937e859c7311a2367988d6ae0bf51442b9873abac8b79a7d03905d669f11351abc4abe8886985759226be28fb7d9b6d6a609828a0739660d52470283834d4b
theorem b87:Impossible (0x10100040800410000000000000000000000,0x400400512d145004000000000000000000000):=k 9 6 11 0x6b609b68ad82ff982deab4d37ba02512927395bbe8a29b533cc3099a4a47952bac094505a4cf2c9d2cd695ea14ad6eb26d973
theorem b88:Impossible (0x10100440800010000000000000000000000,0x400400512d145404000000000000000000000):=k 9 7 12 0x314074f96a4d516f9ae55092d4e59a4cb345d0516934ba5b3b404d7d5acd9beb905fe7f35cd8a76807e73cd26a303304fb3f79569699214fbc5667e13382288b4e7692e051d5a68b46453
theorem b89:Impossible (0x40010100040800010000000000000000000000,0x400400552d145404000000000000000000000):=k 9 6 10 0x18e0c62ba71b9da4469d68c8e156db46f35ad48e97f5e0e2c13e13208c35ab8b73a4e6d40b538151cd2df3843ef14d4b21b2c35ad55ce96cb3f9bed2cc5ce0b
theorem b90:Impossible (0x10100040800010000000040000000000000,0x4400400552d145404000000000000000000000):=k 9 5 7 0x52d2e7f0524072734c4162315b078d63b62a5699ccd2e41655d53
theorem b91:Impossible (0x10100040800010000000000000000000000,0x4400400552d145404000000040000000000000):=k 9 6 12 0x3728c11a5504ef2f922cb92669713b9bfc82c46db4b8f92e2f3fcb9188b955916bb58fa797e8a03101d7ad821732aed3819a9a42e5f652c2b
theorem b92:Impossible (0x100010000040800010100000000000000000000,0x400410512d145004000000000000000000000):=k 9 7 11 0x1f68726a84d75ee2374ba82fc7ea39d0aacd698c035438bb4cdec35181ce829769f25504ff51c45e91a3faf1eaeba18d3dca90d7459aeae72814b0511164901d5158ed3e5d50c08a3
theorem b93:Impossible (0x4000000010000040800010100000000000000000000,0x10400410512d145004000000000000000000000):=k 9 6 11 0xb51a751ad82b4f82a09f1ba61e3eb4c91634c2b07d68f6f56702ea9acb247fa7a9e6a9e34c46a3f54ef3cd282ea1daf5a4cd6fd335be20ff6743
theorem b94:Impossible (0x10000040800010100000000000000000000,0x400010400410512d145004000000000000000000000):=k 9 6 11 0x7ada2460d7e216e8b768bc519c1769462969b407d727894839c73e4c55a7c7d64415ae754060451f274835f85b0dd60426dc220d62bfe743
theorem b95:Impossible (0x100000010000040800010004000000000000000000,0x400410512d145004100000000000000000000):=k 9 6 9 0x38df552d931cdc6ae40f80a587311a8b735c8052f14c6a3b51aee982d462dd2964aa445ae4abf52203cc58fac2b
theorem b96:Impossible (0x10000040800010004000000000000000000,0x10000400410512d145004100000000000000000000):=k 9 6 11 0x46d2ac19343215b73154b3154cf3e4ed2c94e77357bbd51e34c0c32a405c53fcf5735d6d35a55f136d52c39faa77d21da3b4bf619b3de01a7d4a3
theorem b97:Impossible (0x10000440800010000000000000000000000,0x400410512d145004104000000000000000000):=k 9 4 8 0x9368a87802a5b6c31f50b24455428bab
theorem b98:Impossible (0x10000040800010000000000000000000000,0x400410552d145004104000000000000000000):=k 9 7 13 0x186eb2d469c422fae27530558563b4afa21062abc73fdb05f46bd0b35cd302b2cd9f59b4d951a65c31d0c76b1e57f10734c8011146b02d95ba48c557c46bd40460ab9ac46eb239e45cd32866a61b6817358714b
theorem b99:Impossible (0x100040c00410000000000000000000000,0x10001129141000000000000000000000000):=k 9 7 13 0x72678744e00d938d389cbd68f6ed370b453a5cd2f59c0d59a59b823e373acc30ce1d2da68d28b860b8275983f8816b524663b4b91034d71933f523f263883c6940d9bda4467b598a421a780d4b
theorem b100:Impossible (0x100040c00010040000000000000000000,0x10001129141400000000000000000000000):=k 9 6 11 0x86b502d4e357fa1d170b379b5548be89998967a999a4dbd5fa96e4cf39634f98b3d5665654b44913309b79b5198d382
theorem b101:Impossible (0x100440c00010000000000000000000000,0x10001129141400040000000000000000000):=k 9 6 9 0x454a422fc661168943a3a0498ad76ea461c93050660d16b355bf0cfe522c93552300a423
theorem b102:Impossible (0x100040c00010000000040000000000000,0x10001529141400040000000000000000000):=k 9 6 10 0xc5849711a34f7305f26087b6aab36498822de7036455028d3b4b3389c10b3f498e06eaef3e4c13edba47c920b305a9c31be5a8a5913
theorem b103:Impossible (0x100040c00010000000000400000000000,0x10001529141400040000040000000000000):=k 9 5 9 0x74c06eeb35cbaab48b04ff523e25da5c52d76ed789a34a2f5bdf62e0b206e2b3069a71b9913
theorem b104:Impossible (0x100040c00010000000000000000000000,0x10001529141400040000040400000000000):=k 9 6 12 0xe3446b0aace6b96f913fd48d16669fc3459a9708b7d2822e08d405c16433e49364499db82c9267cd2a2e7221017119acd161d6734b874943e0ae96a5913
theorem b105:Impossible (0x4001000040c00010000000000000000000000,0x10101129141000000000000000000000000):=k 9 6 11 0x1615182333d894b16045fc8e048cf11a8c924f3a123d504e47ccb91bc85b241660b4fba9703
theorem b106:Impossible (0x5000040c00010000000000000000000000,0x4010101129141000000000000000000000000):=k 9 6 11 0x18d8a333036d4533c02288d9982d33f0654ff374d163c5a1b3dd96b1ccb11fd48d56068d2defc6a32f148b818ace601f315d2d4b
theorem b107:Impossible (0x100001000040c00010000000000000000000000,0x4014101129141000000000000000000000000):=k 9 5 8 0x16ae764989250d56c2a9f1f8ccc06312cc68833c5324458052c0a3
theorem b108:Impossible (0x1000040c00010000000000000000000000,0x104014101129141000000000000000000000000):=k 9 6 8 0x4addcc7ac919e99327aa0394c73cc4b21bbddb82c316b6b74dd203c6a9a123fe699ba490299e27c8f59c93
theorem b109:Impossible (0x1000000040c00110000000000000000000000,0x11101129141000000000000000000000000):=k 9 5 8 0x38daa457ef9c2005c2455427b1de4d5b9af2a949a25837066897175463
theorem b110:Impossible (0x1000000040c00010000000000000000000000,0x11101129141100000000000000000000000):=k 9 6 11 0xab576b24eb64973822cdfa412a20f72cf9de5421ef207a85200c88726312ed6ea984e6d58c168cc9612f781649fbd0037d0cc251ef8761d8eb6af772aa5209b05f8d933df58d431933
theorem b111:Impossible (0x10000400040c00010000000000000000000000,0x1011101129141000000000000000000000000):=k 9 5 8 0x1a766a928f6a92241fc4992e3091d9633556c8d496bc41647c4a583
theorem b112:Impossible (0x10000000040c00010000000000000000000000,0x1011501129141000000000000000000000000):=k 9 7 13 0x40da3cf26a4e0503592e5c0c1798c5814805004f9e3ab538571a25c91cb7af16122d4996e5014cbbdafcb2c47f5034411412f1c9b6e0ce3737c9714b818a59914d5527e6c92181739051260c6be949913
theorem b113:Impossible (0x50c00010000000000000000000000,0x11011101129141000000000000000000000000):=k 9 7 10 0xc9622007e242a98a46c9b2664ac8fc76b55649c0ed6c1233960f12d56e964343b93612926637db25dc9ebb5af364882f18ac60a93c565afcee0f29798c3c5b3d7988e46fb44f2483ef689e46bc81913
theorem b114:Impossible (0x40c00010000000000000000000000,0x11011101139141000000000000000000000000):=k 9 5 11 0xb37ce2b4ea3935e4889741eb55a1cecc0a40e7d9227cbc7d5481063
theorem b115:Impossible (0x1800440800010000000000000000000000,0x10001129541000000000000000000000000):=k 9 7 11 0x634314015706490e4c69333209359916637eb4f8d052c922b6e980db9ea4c8bc65b25fcda124c03cccb71b75cc9cafcc396b6869ca8f4d8b05fad3c0d22a14bf580c4683354d9f444932c93600133a0249cbf08988d6b
theorem b116:Impossible (0x1880040800010000000000000000000000,0x10001529541000000000000000000000000):=k 9 7 12 0xdb40ecc33fb9112835546498d30c149bd093fd68955b2d12e41dfc84899fe426ad664c92b465aa68623b4a3028e48b7126e7c72c297db1c89649723a192abcb8cd511385b3ddcb1061930e78b30188b64905e345d0e2b
theorem b117:Impossible (0x1810040800010000000000000000000000,0x10081529541000000000000000000000000):=k 9 6 11 0xbb4522932e43154e718a8a4cbc57814a0b5b116d4a4575ccd214a1889603c56f8a4591fd603406c2df6f79d2daa3a7cb827097387286e62f62f2c99c93
theorem b118:Impossible (0x401800040800010000000000000000000000,0x10091529541000000000000000000000000):=k 9 4 7 0x28fab7e9cb6cab0fad1c8c1254cb69306b
theorem b119:Impossible (0x81800040800010000000000000000000000,0x410091529541000000000000000000000000):=k 9 6 12 0x23b7b8dcae16b5368992471eae08afadbea7a0079f595c92a9c0d33e2bcbcc897ca591efb5a324e868abc2a113
theorem b120:Impossible (0x2001800040800010000000000000000000000,0x490091529541000000000000000000000000):=k 9 6 10 0x2b942376b32638d1ecc94381a4424c928665c240ff43cdbf398cd13bf093742602e8ed24c1183066d93818247b80dac6b
theorem b121:Impossible (0x1800040800010000000000000000000000,0x2490091529541000000000000000000000000):=k 9 6 11 0xa4cbfcd6ae3cce82a47a918d91a2d62f39f992921d7fcc549397034412dba22a3daf311ac79bd196ecf175254e28b325c871b8910cb2db836f62e468c695739bd3
theorem b122:Impossible (0x810440800010000000000000000000000,0x11001129541000000000000000000000000):=k 9 6 11 0x46813f012240188d55a1cae0530ad56bf72662b44ff42422d1579246588d4ef035a8bcd6aa9f81c91c0d76e5b439b16b922a1f913b0b180076f72fac16146740e8f924e6b
theorem b123:Impossible (0x830040808010000000000000000000000,0x11001529541000000000000000000000000):=k 9 4 7 0xb303417c9cb0a620b243c5cfb3ad2f3
theorem b124:Impossible (0x830040800010000000000000000000000,0x11001529549000000000000000000000000):=k 9 7 11 0x216c020d52b1c60abc0180dbdae5ad072aac6230da8de734cf00979f4788b15ae786c602870caaf1800ec053359bcf6b9053c7b87b66a0747bc4493790d14e8d4b1ac7011421cb959ad79c93
theorem b125:Impossible (0x80810040800010000000000000000000000,0x11021529541000000000000000000000000):=k 9 6 14 0x46adfd95e627a3ed0e15a65e7871c9e94bb11a9dd6bba51f68fab5dd26bb9ea335af38af1fa11b37c564374ad4539e1c6a2ad924d703
theorem b126:Impossible (0x200000810040800010000000000000000000000,0x91021529541000000000000000000000000):=k 9 6 10 0x2a22122732da6d5e44cb73ce8fc8ad52edcb200439603708e9aa5a9ad7595480ddbb518b2cd9f1927f4026b
theorem b127:Impossible (0x4000810040800010000000000000000000000,0x200091021529541000000000000000000000000):=k 9 7 10 0xe5123005921188d048924bba116646bf423419b09ae1115dc1aee278ca51a825f5a73464963ea6b5ac5353dea0d6173b4cb01b5dd6b9a818ad2e9a5af3f6abfa7404a7381bf402c4d643a5e9d745216139cd51ee2b
theorem b128:Impossible (0x810040800010000000000000000000000,0x204091021529541000000000000000000000000):=k 9 6 10 0x9531a275ae068881e31598d5bc872ab54ba008958addba2224bade6a64d891d14a438afae6bac80fab592fe594230e76bb
theorem b129:Impossible (0x900040800051000000000000000000000,0x11011129541000000000000000000000000):=k 9 4 7 0x337852241d9e73101430500a3
theorem b130:Impossible (0x900040800050000000000000000000000,0x11011129541001000000000000000000000):=k 9 7 12 0x4376b970e87c853ac52a7149b70532e9999e5c30c012ff3153b53050bf39ed34e709a2f6a23813cb1a6142731670b412edc818509cf4b7db37b95e7ec6e55177e4011b4c588973049d325aeffc25ce69ce0b
theorem b131:Impossible (0x900440800010000000000000000000000,0x11011129541040000000000000000000000):=k 9 6 10 0x272c1b680e734b938fcb1ac741c93dc81c4bae5068c53a1c2c7e9cc6990a9916895bd32632224bf0800d8bebfcb9f550362937c963c11b0366b5e23f7bf31e2d623
theorem b132:Impossible (0xd00040800010010000000000000000000,0x11011529541040000000000000000000000):=k 9 4 6 0xecf66f373c6cd06e609abd39825c1d3
theorem b133:Impossible (0x40000900040800010010000000000000000000,0x11411529541040000000000000000000000):=k 9 5 8 0x2130356b760d08d5e3b711b5c92271b990d110824b9970ade3c6ef63
theorem b134:Impossible (0x900040800010010000000000000000000,0x40011411529541040000000000000000000000):=k 9 6 10 0x3da744e3725606b73f2cb2c5f7ca966a99379271ccb20cba13fd3a649b8c9242c45ff92e39f89d332d8a867b5d3413985669aeeedc129cf0b
theorem b135:Impossible (0x80900040800010000000000000000000000,0x11011529541040010000000000000000000):=k 9 6 11 0x924923c6b0492068a071268e08acd436d17aae4a676b75e0450177a77d2a5b14e4845b11da80462bfad130648c56c3
theorem b136:Impossible (0x4000900040800010000000000000000000000,0x91011529541040010000000000000000000):=k 9 6 9 0x1d31479aa3a749e7059d8d7133687e5349cfb31ca0e249d8d8a65b62a142a6939967e85980d9a0a714229a3a249f13
theorem b137:Impossible (0x900040800010000000000000000000000,0x4091011529541040010000000000000000000):=k 9 6 9 0x373a496e0366859a23c63ca95c8a64905f9bd49315abfd70a9f49cd144c5196590af24fa2188db1af3
theorem b138:Impossible (0x1000800040800050000000000000000000000,0x11111129541000000000000000000000000):=k 9 6 10 0xada2f9911d8d3209b959811a443ef2ced459cf3ccd03efa5d2d0e137d2354661404e57534c07089c162b6859c126e243291a73
theorem b139:Impossible (0x1000c00040800010010000000000000000000,0x11111129541040000000000000000000000):=k 9 4 5 0xa904b8129270344113
theorem b140:Impossible (0x10008000c0800010010000000000000000000,0x11511129541040000000000000000000000):=k 9 5 8 0x40d0a00d9205309c72068d05089c30492ee3cc8524943
theorem b141:Impossible (0x1000800040800010010000000000000000000,0x115111a9541040000000000000000000000):=k 9 6 11 0x95a89fad859c6681396806c68315a14921a91e6b018ad419404b5ce4280d8faeb22b6e7e80488623c59943918a4698b04e0124823e72324cc66b2da1ce858e2b
theorem b142:Impossible (0x5000800040800010000000000000000000000,0x11111129541040010000000000000000000):=k 9 5 9 0x1f97a11ea7b55f648e05b8d2cb779e664322cd0ff3a5db935d8cf6e0164f32b
theorem b143:Impossible (0x1080800040800010000000000000000000000,0x4011111129541040010000000000000000000):=k 9 6 11 0x153845b44b76e17a4cb68272b26182fe9f1192425e385e96a9f2fe4923309398280266145603055f123825eb918a4008b1c93
theorem b144:Impossible (0x1000820040800110000000000000000000000,0x4091111129541040010000000000000000000):=k 9 5 11 0x4e6867709b84e09b8ad12659a1b2d624d64379ac4b3c993542c6235868ff3890ccb
theorem b145:Impossible (0x1000820040800010000000000000000000000,0x4091111129541140010000000000000000000):=k 9 6 9 0xb689610ad0ae25848cd270b4112f324407cbadddaa33c70bd2f727c23df24744c58c466a63ebdcd0e79ce4668911c56d8c46334488b54937127d763429a73
theorem b146:Impossible (0x1000800040800010000000000000000000000,0x4091131129541040010000000000000000000):=k 9 6 10 0x2cd03ee25453dc56cf72c9f3166d94e659b381024cf4498e8600218cd31953927d90223e70a6d004e14d3ca32d18a2cf13b1af3
theorem b147:Impossible (0xc00050800010000000000000000000000,0x1011111129541000000000000000000000000):=k 9 5 6 0x3d2c9512279f6d8246e249cc154f54eac791c93
theorem b148:Impossible (0x40800050800010000000000000000000000,0x1011511129541000000000000000000000000):=k 9 4 6 0x206d6d5e6098117d56d3648e5a8
theorem b149:Impossible (0x4800050800010000000000000000000000,0x1051511129541000000000000000000000000):=k 9 5 8 0xdb766c16635cb4992af08ffa1a9e70d1377dcb53482ce49c0d83cb6c8d7903
theorem b150:Impossible (0x800050800010000000000000000000000,0x1055511129541000000000000000000000000):=k 9 6 11 0xe6c16ab169311b3ce72dc0391484e714dc9f1193cb9a2c828a39795aad519982f4a29b982fa3e08dcac968a0899e94f311a8dd5499aa8534e689131454039b1dcb2e4d89848e49873
theorem b151:Impossible (0x800040800010000000000000000000000,0x1011111139541000000000000000000000000):=k 9 6 11 0x7b42981f82955b2cec6e58e73424e7b5b998d9ac028deb7496579635044c7259c127b1c2dc01400a30e699c4a9559ed45f9e051a64fbbb22b03f24663
theorem b152:Impossible (0x10200000040800014000000000000000000000,0x10801129541000000000000000000000000):=k 9 7 11 0x3a649c949d902cb2e7c0f16067c8e13e4d484b52866455a8ae5c0c698ed6c81720e9e20740398034d611619606590de2c0e523d4908155226bfc91c4e8186179594d60cc2be06e14160bc58d1d343f765d39231b824663
theorem b153:Impossible (0x10200004040800010010000000000000000000,0x10801129541004000000000000000000000):=k 9 5 7 0x16d04c82b550e68971ba53323a1c30d0f0b
theorem b154:Impossible (0x10200000040800010010000000000000000000,0x10805129541004000000000000000000000):=k 9 6 12 0x12a409a134c7968cf268d70498c3924f92090e614c1a00931e16aa6b2287d41cc5f220703469b962342835a348342e491b31ddc4b314c0e16db04c28c296150f6b
theorem b155:Impossible (0x10200000040800090000000000000000000000,0x10801129541004010000000000000000000):=k 9 7 11 0xc75274b18d3b26523550eeaa34f2e78aa1ddcb0a4920703708c6c9ea5ae11932cc881e2bc90d93a2af894a6bdad32a7b021a23c2ee990a4e3355bc8a4190561c6da226b64ed4813b0c2f2b
theorem b156:Impossible (0x10200000040800010200000000000000000000,0x10801129541084010000000000000000000):=k 9 6 10 0x364af52306a63a9b664fe56346b46d6626b84d9c6860c9b8d5a9a906206d9b5926e4658e74190edb18e6c42e13b3ce157f55342839a9aa4d614f2b
theorem b157:Impossible (0x14200000040800010000000000000000000000,0x10801129541084210000000000000000000):=k 9 5 8 0x7534ed6d9918ed913cc327911ade19c2e465664e99103
theorem b158:Impossible (0x10200000040800010000000000000000000000,0x4010801129541084210000000000000000000):=k 9 7 13 0x19320d4ab7547091c2da6d98675962f6b303b628d46da836b9236dc2e4743b569a57ed76364735aa9832d56a302924ec86647b5c0eb203432429aa917f5f91a1aa9720461b4e8873da4338e3054bfa2af2b
theorem b159:Impossible (0x201400040800014000000000000000000000,0x10010801129541000000000000000000000000):=k 9 5 6 0x71a65f5bd8d2bc2b639da60bf2d3325ab438c9cf3
theorem b160:Impossible (0x201000440800014000000000000000000000,0x10010c01129541000000000000000000000000):=k 9 4 5 0x3126e035a94355a65e29303265b1193
theorem b161:Impossible (0x201000040800014000000000000000000000,0x10010c01529541000000000000000000000000):=k 9 7 12 0x317103e343560d3b32ce02aedccd2b5a251265ca9fcd81ca9edd662c266564315aedf2f81558ad03dad6a50e086aa956d1ee368b3de134332d26aa8d50d35332373b1c24c88b12934581da7cf91e73
theorem b162:Impossible (0x201004040800010000000000000000000000,0x10010801129541004000000000000000000000):=k 9 6 8 0xf6d05bc12f4bcc57a60976665ca9ed5bf46035e8cb55af4b48a5482e87559edf26489feaa9fa68643
theorem b163:Impossible (0x201000040800090000000000000000000000,0x10010805129541004000000000000000000000):=k 9 7 12 0x59b3a924182c98553194ed7cb2cdd3552a117459a983271981a14f2cb374cb6b331c8d1170355ae40a22281964f2f18a9194d33a018222ae992b85210ccc8899ea4a9e791330cb
theorem b164:Impossible (0x201000040800010200000000000000000000,0x10010805129541084000000000000000000000):=k 9 7 13 0xe373be801b6392155a8d61342bdd3cb268b34b921814c2d8cc6539e789a5c7090e6590a79767d1b94015e488a2351933353064c72dcb61a48bb51c96b90620753541a59b9133586ec4578ed303588d3fcb723c89c6899da476f9724ccb
theorem b165:Impossible (0x201000040800010010000000000000000000,0x10010805129541084200000000000000000000):=k 9 7 12 0x958ab0a4906116dac933c8579223279d166a60c9c0df3f68888ae5c0ed5567b85301adc82e14dae564996d9239743c74f46493cf7232e12737d95973f6a09d0d1201991cc2a15245a2351933
theorem b166:Impossible (0x201000040800010100040000000000000000,0x10010805129541084210000000000000000000):=k 9 4 4 0x1ab0348a2b457b8ed3a623
theorem b167:Impossible (0x201000040800010000040000000000000000,0x10010805129541084310000000000000000000):=k 9 7 12 0x1a992b745b43aace184496f14561900e311b4c536068c224a86aaf664d5d59266597eed5a8443e6d42c93a1a8703a2c561414e1996d92714502419a246b55a4455f2ee855aa9676b32116c584d95d658c80aa2d814fb5acc9cb
theorem b168:Impossible (0x201000040800010000000000000000000000,0x10010805129541084210040000000000000000):=k 9 7 15 0x12aa49019b198848770a14b8d413355a4ce5b088705c0a8a55371a9cf6b1db24f96a70299aa9243974334a245950cd7266665a291e65a781a14d2ba1121dc1565b599dadac87262b5196b634b52c4703
theorem b169:Impossible (0x1001200000040800010000000000000000000000,0x10011801129541000000000000000000000000):=k 9 5 11 0x4552e04470546d7099e09e392252a5ddadd673b678b5b7094cbb1ba64609dbc8863
theorem b170:Impossible (0x1200000040800110000000000000000000000,0x1010011801129541000000000000000000000000):=k 9 6 10 0x7498718aaae38a553261d138c90b3a936a452ec141967d5dadd6460ed18e8b35753161b99af17aa07d8da2adc6cd59f69cb90831cb96772167040b91b4e952623
theorem b171:Impossible (0x1200004040800010010000000000000000000,0x1010011801129541100000000000000000000000):=k 9 4 6 0x54c2a1cab09b236888233db43
theorem b172:Impossible (0x1200000040800010010000000000000000000,0x1010011805129541100000000000000000000000):=k 9 6 12 0x8a64214bdad2da2525824cae9ba4c9f64c9cbb1f2857123dac7db1cb02d172bd14f026d9c999aad50cca4663b26432b4d16208980d9e5e696e5cae0ada1a4f6b
theorem b173:Impossible (0x1200000040800010000100000000000000000,0x1010011801129541100010000000000000000000):=k 9 6 11 0x10b4af43d1056a908c33637eb1a0a13e0cc850a483a25ad0fed5d9a9072633988d876b218e5b584551340aa2312cd4c15e8b6abb1aa41cd80a723552aa02b429a8e8b
theorem b174:Impossible (0x100001200000040800010000000000000000000000,0x1010011801129541100010100000000000000000):=k 9 6 12 0x849158dca2ae805033f5a22c52c76e70470955e2725241d1333844c11b0c1314bfccd1315a8cca11e0f152e47b2eb72c6604b2db8148602690f320a3304c0972ce8b
theorem b175:Impossible (0x1200000040800010000000000000000000000,0x101010011801129541100010100000000000000000):=k 9 7 12 0x2da7c7243e64465b73257b92841e642bd13b55143b32a4f382361dad1715a23c1826cf94604bb1b6720635429b5e55162b73214e86650f4415a23618adc1e290ce5166aa422651012c86ed1132886d16eaa4ca221012e59e93
theorem b176:Impossible (0x200104040800010010000000000000000000,0x11011801129541000000000000000000000000):=k 9 3 5 0x15b47c2729a
theorem b177:Impossible (0x200100040800410010000000000000000000,0x11011805129541000000000000000000000000):=k 9 5 8 0xb3e7e97dae59870a59b27d996649a738a366ef3c83366173
theorem b178:Impossible (0x200100040800010110000000000000000000,0x11011805129541400000000000000000000000):=k 9 4 9 0x5674acbb3469aad154cc473c20a01aa3
theorem b179:Impossible (0x200100040800010010040000000000000000,0x11011805129541400100000000000000000000):=k 9 5 7 0xece57b59268c71ae48ae34a9cd63504e13125fcbeca734b
theorem b180:Impossible (0x200100040800010010000000000000000000,0x11011805129541400100040000000000000000):=k 9 6 11 0x1b6a727873586cde9ce299cec6c57c0df4ed6e933cb6609c31c470b9bed7124db3e7dae127369be46279b64c19321b03639cd72cdb24701b9dc06e9334973922d75503
theorem b181:Impossible (0x200100440800010000040000000000000000,0x11011801129541000010000000000000000000):=k 9 4 6 0x1d901b2cd86e53c85996d8a62374b
theorem b182:Impossible (0x200100040800010000040000000000000000,0x11011801529541000010000000000000000000):=k 9 7 11 0x11314018a2bc2d0b2e8e8e49a24045e22ce41799ae705b83633924ec6a73b1b14dcbc5b5119e4291401a22304565930c3aaf166fd55af1a3d560366a858ed3424980c7239501698ac8e699be381542c6638b
theorem b183:Impossible (0x200100040800090000000000000000000000,0x11011801129541000010040000000000000000):=k 9 6 11 0x4da2b5eb15a233cc0c5214839325995a4cf2a7b84da5ccd4c0b36c95f2259cf321af9119e58719b1b0326297195581b8d398a9771571c936491ef25563aa21ae339d8dcad4453
theorem b184:Impossible (0x200100040800010200000000000000000000,0x11011801129541080010040000000000000000):=k 9 7 14 0xc914982bcb6a8e599a95ea595e79dc773967e5627a28e0698f44246b5572512cc3367305b547a329cd709b3caa8e0698cc99a56faa819e5cf3591daf176aa5ccd926928c99b2db0e4a5c4c9aaf2b
theorem b185:Impossible (0x200100040800011000000000000000000000,0x11011801129541080210040000000000000000):=k 9 5 9 0x2911378a76bb93150f162abd4b89cb2bc613a381a8
theorem b186:Impossible (0x200100040800010000000000000000000000,0x11011801129541081210040000000000000000):=k 9 7 10 0x159ca0a12937ca805b498790a657a4c59c2ed72e42ed7c21f2599a981673cc950ff4214b4b649379ee5bd2a29082dbf5cd6235c6d259a543b49d55e414f81a732db0b438585f2f28444ce0493
theorem b187:Impossible (0x100200000040800010000000000000000000000,0x11011901129541000000000000000000000000):=k 9 7 10 0xeb070effb6289c8004f5866ea88b6dd16da2f49aae973cdcc53caff2a5e0485044f543315b4dc2cb357c0c940b1cc8def15b3c9a5cd0c32bc5142460419d18029e405030e6eaa089c93
theorem b188:Impossible (0x1000200000040800010000000000000000000000,0x111011901129541000000000000000000000000):=k 9 5 7 0x117b9215439db7429d92004e5f93d6a94679e63
theorem b189:Impossible (0x100000200000040800010000000000000000000000,0x1111011901129541000000000000000000000000):=k 9 6 10 0x1923d864b9747dc0b527adee568bdc1a818ed2187371b348a93fc85f3595ead6eaa7728ffd9f2d7923226035dbad602bd6689e8c22416a44340bca4663
theorem b190:Impossible (0x200000040800010000000000000000000000,0x101111011901129541000000000000000000000000):=k 9 6 9 0x2a4568b22ef4e4a933bd5a6d56018b591553444e0b2522f14ed369a2e084912e5e5e3b4c9cf84e56f5a2cdf27c5819ea4fd2dc9103d4fa66bcac89e93
theorem b191:Impossible (0x1000000000240800090000000000000000000000,0x210801129541000000000000000000000000):=k 9 6 11 0x765ebaf253ae63804353b5a6d01a94f6869f67c88e741a6ded5da8720f7474b5efccb243aa2264360b73678932561c93
theorem b192:Impossible (0x1000004200040800090000000000000000000000,0x210801329541000000000000000000000000):=k 9 3 4 0x361543998
theorem b193:Impossible (0x1000000300040800090000000000000000000000,0x214801329541000000000000000000000000):=k 9 5 8 0x35289f27fc35a0c3a7a71d0d662a91754c72414bcb9a
theorem b194:Impossible (0x1000000200040800090000000000000000000000,0x214901329541000000000000000000000000):=k 9 6 12 0x135e8d519c64c071e868d4c26b8fcc8ebc688cfcb64b57a37ca68b21cc26937460d32c877f26adcb55ebcc0d04f1425b25805301a2435d548839c2891f2c331c93
theorem b195:Impossible (0x1000002000040800090000000000000000000000,0x210a01329541000000000000000000000000):=k 9 6 10 0xab14527eee95ab56af524dc491834ea7ab7ed7d931d588eb344acd9345eab2c49dac8b16ad5a2469ed427b3b5c2933eae2b
theorem b196:Impossible (0x1000000020040800090000000000000000000000,0x212a01329541000000000000000000000000):=k 9 6 11 0xa55e1a87735b29aaacd5a9eb648d3a55e11311e23364964db2440a492cb1265fdb39370a6a5b34fb1cc13255e5d3926c3ecf5e620698fcd8c398e66a98758444c693b6e939b66bc7ae2b
theorem b197:Impossible (0x1000000000040800090000000000000000000000,0x212a21329541000000000000000000000000):=k 9 6 11 0x318a32fb78d08863f387916df55d0d5aa650d63c6699d2ec72d952d44649764b4cc4ba9c5f3b5788b499e424b58cdba623b1bcd13a93
theorem b198:Impossible (0x4000200040800090000000000000000000000,0x1000210801129541000000000000000000000000):=k 9 7 16 0x2a648ab513d4ee6cf398dcb190d03444f29f68306839aad0e65296d7834c81af5830668d7b5d64422e8d14860348ae9630e63745bc6b1a6795bdb69708b05af7996634c6f9f55c8d54410ba457736cf249afab
theorem b199:Impossible (0x4000000040800290000000000000000000000,0x1000210a01129541000000000000000000000000):=k 9 5 7 0xcdcace666435669dafb327abcb2b53443eacd67b99153d7996ab958d3
theorem b200:Impossible (0x4000000040a00090000000000000000000000,0x1000210a01129541200000000000000000000000):=k 9 6 8 0x545ad9a32eaeafa6464a644dea8cb564305af79d3a9d8db6b50d1abe1767abe4f5353d723
theorem b201:Impossible (0x4000000040800090000000000000000000000,0x1000210a01129741200000000000000000000000):=k 9 6 13 0x536a2dca7ae8a2857f2769aa280cf43160f5efcd93142bec964bcccb8528a317235592fa7126e9acb1657e8d4c5246c3
theorem b202:Impossible (0x80000000040800290000000000000000000000,0x1004210801129541000000000000000000000000):=k 9 7 10 0x3934b05b5d2e176aa4c92266b70bbaca6dd46d2c8befcbb590d7aaf5704e96e9ba56babf2d7c8f29a3335ce6e7493c82dac7322c756436ebe51a9b4999163cb1a64ccd6467155ab55eae8699e34c4b
theorem b203:Impossible (0x80000000040800090000000000000000000000,0x1004210801129541200000000000000000000000):=k 9 7 12 0x4ed2199a2f74caf79a4019a2dd1b1f2155574624e54afd04fdfcd171491b0cd690bdb4bf64c17532163b56bda9f901b35f57397e1d31a48e2b55253a49782ea6a319081b75c8856f96240b72b1a6db5f8f5b5953
theorem b204:Impossible (0x20010000000040800090000000000000000000000,0x1084210801129541000000000000000000000000):=k 9 7 12 0x327b0c9301dda984d3a1654a086998f2f53a92154f54c0739af29261360ef414ed428b322055389b358e4c797b5a653247b0a5990295326efb208e46c991072a11795c66aacf193aebc9a1390cc6c118e6689329ebc2d55c41c73278aed6006d9188c4b
theorem b205:Impossible (0x20000001000040800090000000000000000000000,0x1094210801129541000000000000000000000000):=k 9 6 9 0x3a58889562aa76134c8b55cf5718a12c1caed9aad32167cb0729966e9910949306430811563
theorem b206:Impossible (0x20001000000040800090000000000000000000000,0x1094211801129541000000000000000000000000):=k 9 5 8 0x199555a7aaaeac72a36b45913dd57ab824cc8926634daa4bc2a09376d4e35b5cc4643
theorem b207:Impossible (0x20000000100040800090000000000000000000000,0x1095211801129541000000000000000000000000):=k 9 5 8 0x35a62f6ad6fc45ee405e3f2ab159237268c9966cf0b24deb
theorem b208:Impossible (0x20000000000040800090000000000000000000000,0x1095211901129541000000000000000000000000):=k 9 6 11 0x81a67b9b14ca7ac555327b1bdf9439a3c9913deb5125cc6d4c97cbf220c9ad3b72db3cc26ce561ceafb027960c8a9b6794f5966cf6a5df72c392735d4d7e4d1a8735ac7181d56d4fab
theorem b209:Impossible (0x1200040800090000000000000000000000,0x21084210801129541000000000000000000000000):=k 9 5 7 0x156ed02dda267966953c9995aad9e09763552b7bf0cb0e113
theorem b210:Impossible (0x210040800090000000000000000000000,0x21084211801129541000000000000000000000000):=k 9 5 8 0x16b14578ad323115c582dcada320720b95b6357daaac06b5f35835eb0e2ad9ab655723
theorem b211:Impossible (0x200040800090000000000000000000000,0x21084211811129541000000000000000000000000):=k 9 6 11 0xe6b70c117b5a1cde9578b55b81455c12cd3a3e3514bd58a9e7935154882987354cf77ac725419bcd906b52c8a4656d5ca9019b07c85ae681326f4f97a1aaaf6b
theorem b212:Impossible (0x20040800090000000000000000000000,0x21084210a01129541000000000000000000000000):=k 9 7 11 0xb2bc05b8454ea62c680d53152ec26cd04d5e6b4390562ce9a28d3a2c7325f6bb36c5e75634ecc0d9e794d5bd74ae373942bec964e4ca9036cbd909395a2492fd96ae2b7e63373839dac7691ea9e9ab31a43b355f568afc1a623
theorem b213:Impossible (0x2000040800090000000000000000000000,0x21084210a21129541000000000000000000000000):=k 9 6 10 0x16a3344ea4e498b24ab2b6ae0699016e5634fb31463c684975e7220c9e57568b3459ec953122f289c4d9aa2ff33514ed568ebcd08f6b
theorem b214:Impossible (0x840800090000000000000000000000,0x21084212a21129541000000000000000000000000):=k 9 3 4 0x14185479a23
theorem b215:Impossible (0x240800090000000000000000000000,0x21084212a21929541000000000000000000000000):=k 9 6 9 0x22699cd375e0a06a8d8f55b6c9acaaafab54e81a54b53caaa621a60b6b3a06bc10d185af6b
theorem b216:Impossible (0x40800090000000000000000000000,0x21084212a21b29541000000000000000000000000):=k 9 6 12 0x14b9761f911c56235eb31911ed6b5d2f7a80a57f5f9574d69b6edfd5f5325f0899d7dd38ae72c2972f2d819ba6d4ebe7345f9345c51eb6bd1b16f362f6c9975efb7e568eab
theorem b217:Impossible (0x4001200040800014000000000000000000000,0x210801129541080000000000000000000000):=k 9 5 9 0xac8833c8a41ac566a3415a290d5b18b334bb7b3933
theorem b218:Impossible (0x4001000040800014000000000000000000000,0x210a01129541080000000000000000000000):=k 9 6 13 0x2562b52234c9adf595e7195bc470bd0322f4488c56adff5c2c590ee963d511f9b610c46adf25a2c9197d5caa1fe8408d8a2382f560b9ceaf78a032e46aa234582349990f2b
theorem b219:Impossible (0x4000210040800014000000000000000000000,0x211801129541080000000000000000000000):=k 9 5 8 0x22ddeb9418646828c3700c9304ca450920d11173
theorem b220:Impossible (0x4000010040800014000000000000000000000,0x211a01129541080000000000000000000000):=k 9 7 11 0x452dab7d8cca168533029737a8fce476344f4a27a5d82fd277d5ee6b5e3f4fca10f5391acd0bdd8fcc2cca4b6c81e5ddc90350709503116cef46200feb89b9991fe56b9a1190c36da6ec9d313a281cabeb74b0eab
theorem b221:Impossible (0x14000000040800014000000000000000000000,0x211811129541080000000000000000000000):=k 9 6 11 0x7e539f95272232059cd0a819a48829f45cc2e2b54dd302c82b59a15437adb2bcaafcb0c3f1b551eb8641140f2b
theorem b222:Impossible (0x4000000040800014000000000000000000000,0x10211811129541080000000000000000000000):=k 9 7 12 0x7e6c0129e548ed97a4e11e472aa4f532762d4830984351aad57a98bd8a6b4bfed916c62518324d4c56dcda6c91d9d8f28e99ae50ed2263374996626d5491104705a7016ce04a249e73
theorem b223:Impossible (0x1000001000040800014100000000000000000000,0x4210801129541080000000000000000000000):=k 9 5 10 0xa6396a762c2d9c0d72016fb24a15352481db20c0323abaafae3363
theorem b224:Impossible (0x1000001400040800014000000000000000000000,0x4210801129541080100000000000000000000):=k 9 4 5 0x2df3cc699f01a9d1f5d927ad4f3
theorem b225:Impossible (0x11000001000040800014000000000000000000000,0x4210c01129541080100000000000000000000):=k 9 3 3 0x8cc67f9ba60113
theorem b226:Impossible (0x1000001000040800014000000000000000000000,0x10004210c01129541080100000000000000000000):=k 9 7 11 0x55ae464a9a1cd68f8afe932a4b06b1791193a102f3a7c92111a865c267c091c131da0a914609b1f2902a197536fb40f54cbab902cef3a0b6c197d66abd561d2a36a69933e011335ea61f53cc2b
theorem b227:Impossible (0x1000000010040800014000000000000000000000,0x4211801129541080000000000000000000000):=k 9 6 11 0x395570aeb1c9001ea9976a4972c8ec6d42b4029046a441491ea5468344c16daacd4af0a48ec68d0538b50c355b6b4ce4cce6e39da4c9a93ea99355559aaadd4c6d4feb
theorem b228:Impossible (0x1001000000040800014000000000000000000000,0x4211811129541080000000000000000000000):=k 9 6 9 0x39928bc0a76932468b152086599044f72ab6cb7036b845cd5a9f532cd9c08a84279d05526663
theorem b229:Impossible (0x1000000000040800014000000000000000000000,0x5211811129541080000000000000000000000):=k 9 6 9 0x39558adf8671daa78290b7bed052af8a0a4bc629f6b0eabce60bf5a48cc0329a926593ac8b88d6125c54ebae18dab
theorem b230:Impossible (0x80000010040800014000000000000000000000,0x1004210801129541080000000000000000000000):=k 9 6 11 0x91a0c1a921172c803e844a9831070b738e325b4cbce8f9407ca0cfeb556c9f3ce7d0e46b05b270a6c31cf24c9b5072bc92c169d26a4623
theorem b231:Impossible (0x80001000040800014000000000000000000000,0x1004210811129541080000000000000000000000):=k 9 7 15 0x13265e45a997927cb5442c1518a4191915499f96e9aa74d0260d6640a1572daa3b121a99648226498b32b51a3215a430468c8c995331aa4e3374058bb1cf335524822639325a2a910fd10f2b
theorem b232:Impossible (0x90000000040800014000000000000000000000,0x1004211811129541080000000000000000000000):=k 9 5 8 0x274f9af582a4cc6b1491031fe40b74f67a9d922674c14c723848f232b
theorem b233:Impossible (0x80000000040800014000000000000000000000,0x1014211811129541080000000000000000000000):=k 9 6 13 0x948e0992d6951b98ed9eea331d512b1719ba58cb3d423b1497918ed0a454f72c85349966499131ce56ab600a4bb53959ef040b24e5556c8ce9c31344714c178c444e16195e73
theorem b234:Impossible (0x1000040800014000000000000000000000,0x1084210801129541080000000000000000000000):=k 9 7 12 0x5562f2b9c30637ab01cadac9720ab71afdcc865ca9d73210e32ab4cbcad58a81d56aae96a79464a9fe64c88192d9d2f44150cb2ab9ad757d323200d81820a65e56d582daa5ab5b02e9bcd661032763
theorem b235:Impossible (0x10000000040800014000000000000000000000,0x1084211801129541080000000000000000000000):=k 9 6 9 0x3a9d755ea13af3fcf5f25e2fcaafb395035511b232b022cd9ffa9635581e666bab7add32427e5327e62a41b99678b75805de0bfda59805cd81d24663
theorem b236:Impossible (0x1000000040800014000000000000000000000,0x1094211801129541080000000000000000000000):=k 9 6 11 0x4ed93f5e4b27c54ebceae4b01b3c53d295756b434c5cedca0593c908eaeab754ca22741858658b5a526a21faec88e4643a5a7439325a6d56f56099249c664bc1619c546dc9e663
theorem b237:Impossible (0x40800014000000000000000000000,0x1095211801129541080000000000000000000000):=k 9 7 11 0xe540e588c6e367bc14932b39e6748f356b2b99daa8e25e4f3b9af7f960b1f0179034c842e9fe67bbd7a95add9c648f99f290c5dad7ae6b255e5b7afd4b8c2d2af64ab5a62c544556d4fab
theorem b238:Impossible (0x4000004040800010200000000000000000000,0x210801129541084000000000000000000000):=k 9 6 10 0x150e1af5f558d21c25270148b5a868d9eaeeb3543d302fc2e2cabf4ea5ab15eae54698d72b23eb
theorem b239:Impossible (0x4000000040800010220000000000000000000,0x210805129541084000000000000000000000):=k 9 6 10 0x15a61e5eb5db740b6c68385eaf08af1cd8558065bed0620b3933c2118a8e541138ce9e89c649902c77414c5681292a988c86b
theorem b240:Impossible (0x24000000040800010200000000000000000000,0x210805129541084020000000000000000000):=k 9 5 8 0x9af44425b074dd54961ab2cc9eaaf5d57573993a92c0d3349a8d75703
theorem b241:Impossible (0x4004000000040800010200000000000000000000,0x20210805129541084020000000000000000000):=k 9 6 10 0xab0226bb78ace1376db15858a8a8b32661053eacb2ab0148582b1dc99853920d3551a164cfea556aba18b3db145240f6b
theorem b242:Impossible (0x800004000000040800010200000000000000000000,0x4020210805129541084020000000000000000000):=k 9 5 10 0x451c9d3a9a288f40a6cf542962f6b522289f459d4834e557b81669dbe97a656c1a703
theorem b243:Impossible (0x4000000040800010200000000000000000000,0x804020210805129541084020000000000000000000):=k 9 6 10 0xc4a8d58a2f9270aa099e1290e7abd9d4804c5f90e4ed329aaafb36dc16af37ac26857facaec5c8c94ebba5ab19b9cdb3d5c96695292051af1ced65b7ab81df3
theorem b244:Impossible (0x1000004000040800010200000000000000000000,0x4210801129541084000000000000000000000):=k 9 6 11 0x151db0038358af370a07155e9e8ea8f314155266966719ea45763e581d41da23151ae486b159966b74aa32464cb51f2c052fcb61af8af9863
theorem b245:Impossible (0x1000000000044800010200000000000000000000,0x4214801129541084000000000000000000000):=k 9 5 8 0xf4c9e6985b064f6b05bd41cce8197ae06ba60157c50463
theorem b246:Impossible (0x1000000000040804010200000000000000000000,0x421480112d541084000000000000000000000):=k 9 5 9 0xa9a6396342b9adac537df14c8f27e41c1a6ab848e3cd93e00d7aa9cc8c2beaf92a3
theorem b247:Impossible (0x1000000000040800110200000000000000000000,0x421480112d545084000000000000000000000):=k 9 6 11 0x165ce755799116d8f23a70af58a8130dd00b6c79c91873d5a1c09b1cdc0d361a4d83bfad26796748aa5d562b82f74f27198f53b43430a3
theorem b248:Impossible (0x1000000000040800010300000000000000000000,0x421480112d545184000000000000000000000):=k 9 6 9 0xe4d51ac8d16e8cf3b7d65ce1523acb9ccfb4c3e05634c26c770a82c46bb63bf26082be5520d7718d61346b9d2176b358ad4b
theorem b249:Impossible (0x1000000000040800010200000000000000000000,0x421480112d545184100000000000000000000):=k 9 7 12 0x1f68528ebcd6d5730a06984debe00d0c0edfa8e674a5e5a2d549c690b059a9852d43ed0a52714654961999e6eb2acf335a79514f8aed3fdc9b4d5ad533364f9635d8d520e4c8e22bfaf6b
theorem b250:Impossible (0x4040800010200000000000000000000,0x1004210801129541084000000000000000000000):=k 9 6 9 0x3932755ce6abd5aad8cf2e1886b9572da35d6b1aff245dea15eb08e9ea629b58ed22f54f4d5aab10d32ae57eb
theorem b251:Impossible (0x5000040800010200000000000000000000,0x1004210805129541084000000000000000000000):=k 9 5 7 0x1154a2ace599232e06888a5e48d542be72298b
theorem b252:Impossible (0x1000040800010200000000000000000000,0x1004214805129541084000000000000000000000):=k 9 6 10 0x15342f5069504cc94f2271afa2673cc9497f93c766aa64a4e2a49ea5a93c0be5547835aa4e1cc29bedc68a0bd3e0a056e25547b5cac830a52bb5ee503d45f24c992b6c9014fcb
theorem b253:Impossible (0x10040800010200000000000000000000,0x1004211805129541084000000000000000000000):=k 9 5 8 0x1caf358b01b27f935e0a6e9c596d51cadd0404d09a74c29c8f5317e724bed052ab
theorem b254:Impossible (0x100040800010200000000000000000000,0x1004211815129541084000000000000000000000):=k 9 6 11 0x7660a78396ac9679044b24cf8ecc72c4f4ec0ad16f6af24b0ce518baa0cbd79cc73272a29325aa1c8d639d1c5942ae29aad57a54639a2125f38cd53d53ed1416d548f29853
theorem b255:Impossible (0x40800010200000000000000000000,0x1004211915129541084000000000000000000000):=k 9 6 11 0x4a99c884af580db50e6f5e98a35349d9629e644f399649baac9355ac554f414f0a06c9c2ba9228899d3149949de6f779a5e764399d1eac63340b85b238948f30598dab
theorem b256:Impossible (0x4000210040800010000800000000000000000,0x210801129541084200000000000000000000):=k 9 5 10 0xc71c46f75cc322179c334395acca06c8ed8d92bc69c6e4eb2395bc465bbac973
theorem b257:Impossible (0x4000200040800010000800000000000000000,0x210811129541084200000000000000000000):=k 9 6 11 0x324453704afd0648381ae72da2de8614f5b24c86b6bc32c91055a0853374a0de85235ed60e2cc225bec709978952de64358d3
theorem b258:Impossible (0x4000004040800210000800000000000000000,0x210a01129541084200000000000000000000):=k 9 5 8 0x3f2d791e170b38f598d23d5757b47455520d3
theorem b259:Impossible (0x4000000040800210000800000000000000000,0x210a05129541084200000000000000000000):=k 9 7 11 0x35ba993ad6d6aa7cf0b926b76ab9b65c98e4875611d31268bd7c9d55e6ad6a584430e7e56889eaf5f2705a47dd16b05f9d7e1725d5ecd6bcdb1bcd66016b78249ba3028892375b045a9614f355a393a66923ed639eae6b
theorem b260:Impossible (0x4000000040802010000800000000000000000,0x210a01129541284200000000000000000000):=k 9 6 9 0x729055200d137e7a97e511d25cd4a898b31a65999ab1d2f64bece672be8a5d90f3321cbf166486c5a0c95490cd596d7d5c9eacafeb
theorem b261:Impossible (0x4000000040800010020800000000000000000,0x210a01129543284200000000000000000000):=k 9 6 10 0xd923d2b1013269be151391e831ed108e9b74683864f0e8c8b35a7350647d014d1742f06b
theorem b262:Impossible (0x4000000040800010000800000000000000000,0x210a01129543284220000000000000000000):=k 9 7 12 0x87ea4939fadc897921148ecb6c8adc29271b70ba88b12f4bd02624198f6c9c97acbf4ada249d880a99f272b5592eae564907f5e8c12079775235b84d9a1839c9266b48f2414d4849aae82db241aca5ace6e149792d0603
theorem b263:Impossible (0x4000004040800010000000000000000000000,0x210801129541084200800000000000000000):=k 9 6 8 0xe469a70602d0640e546874439562adb76b74c8eac6874a1a2da5ae007574b578d5a321489834ce823
theorem b264:Impossible (0x4000000040800010020000000000000000000,0x210805129541084200800000000000000000):=k 9 5 10 0xd935b8545e16e1356db6c74339ad92e7147215659c26dbd58539c8d66bd794d066346922623
theorem b265:Impossible (0x24000000040800010000000000000000000000,0x210805129541084220800000000000000000):=k 9 6 12 0x2b03428a507226890e12913ce6aa448daf4b19d3c68f6734c0c69a2fc5e450ad118ad126cb568c699785258727327b034eab172fc4120d7cdb1c0fab
theorem b266:Impossible (0x4004000000040800010000000000000000000000,0x20210805129541084220800000000000000000):=k 9 7 12 0x84699259b04f160c35a6b439a2214f8e6a1198ab10af5ea2d368ef306aa075f35a2d80dce499a7ab0b9ad1650d405335a3962dbcd6ca2f11d588d91c08e6734e6c130db1ce870a8c9996d8649b6d0e771d9e173ebf0b
theorem b267:Impossible (0x800004000000040800010000000000000000000000,0x4020210805129541084220800000000000000000):=k 9 6 13 0x291be96d98af16bc2ead12a323a248e03a917fd1a6f6ad653d06623b19ae82155f2711210d49b648e05a27431669a5ae2481c2e7578e81a703
theorem b268:Impossible (0x100000004000000040800010000000000000000000000,0x804020210805129541084220800000000000000000):=k 9 6 11 0x26ba64113fcb12ac0c3bb562981ddc558906354358819ed783646102641906d92f85c9664350e78990caab81a1ca5edb2b9c0fab74acda1c0d71a8b9a47aa9ac958b221d3
theorem b269:Impossible (0x4000000040800010000000000000000000000,0x100804020210805129541084220800000000000000000):=k 9 5 7 0x116837a3a246b85b848c2ad1247d12523eb44cb0bf3f921d9e2b25a2481c93
theorem b270:Impossible (0x4040800010000000000000000000000,0x4210801129541084200000000000000000000):=k 9 5 8 0x95b22a267450d168d16fd08ade35d88a98d6690670b45140289b13468c5a0cab
theorem b271:Impossible (0x4000040800010000000000000000000000,0x4210805129541084200000000000000000000):=k 9 6 12 0x294c81ee4ed7e6e9a2b20a7241a41c0de2fc9560c1a62cd2540cb202c5242956b79bd462067f583f43424f93a7bcd5a32db689374a978a59623
theorem b272:Impossible (0x4000000100040800010000000000000000000000,0x4214805129541084200000000000000000000):=k 9 5 9 0xd20cfa23bf7c7ea4b11afdfb8bc5aff3f5559a5fb9a68b23c518b
theorem b273:Impossible (0x100040800010000100000000000000000,0x4004214805129541084200000000000000000000):=k 9 5 10 0x15a6206e723bcd784500a90f9432552e72802bc2
theorem b274:Impossible (0x100040800010000000000000000000000,0x4004214805129541084200100000000000000000):=k 9 7 13 0x46a01ad3ba8dff403912a87fa2aff265c46c96341da74c470366f6a6ca73ae49e995e19311b5596d5234a94133a74a54c5df3e4900496d915332755c95e370e934b5d3ed11a0642558ad06e472a928747f5e53
theorem b275:Impossible (0x44800010000000000000000000000,0x4214905129541084200000000000000000000):=k 9 3 5 0x16b6dd9222439973ab
theorem b276:Impossible (0x4000000000040800010000000000000000000000,0x421490512d541084200000000000000000000):=k 9 6 9 0x2d21c11b17995879b17a93c4988c0a48c69ce453f5ce499158895ba7f93265b647d5da96d91a91ab
theorem b277:Impossible (0x40804010000000000000000000000,0x400421490512d541084200000000000000000000):=k 9 5 9 0x4a9d76a89a1ceae1fa35b1584d6abab20054d8a40d3
theorem b278:Impossible (0x40800010000000000000000000000,0x400421490512d545084200000000000000000000):=k 9 7 10 0xb6d5af76756090e4d1d335a1c308c55d709b74918d3fe6135ab7bc298db9cb3584db562eadf6a87db4311a158d32ca90e993311a35f9325da647134d439dd311b94d19cf38592e676bc72618bb28cce9da9d099eb3
theorem b279:Impossible (0x820050800100002000000000000000000,0x1029141010000000000000000000000):=k 9 6 13 0x44dd562ba3f03bb9211d272b5816db612852ccaf42c299b12551743f30e6a379a079d04bd2e8a2cbf325abcc86735cf2202a160a80e9853
theorem b280:Impossible (0xa00050800100002000000000000000000,0x21029141010000000000000000000000):=k 9 4 6 0x3cd79abce08b35596509e8
theorem b281:Impossible (0x800050a00100002000000000000000000,0x221029141010000000000000000000000):=k 9 5 9 0x5aa5f7432f0995a616e00b5d56d6f439322d5d1f9395e643
theorem b282:Impossible (0x800050800100002000000000000000000,0x221029341010000000000000000000000):=k 9 7 12 0x22b120323563ead8427236c20c958e8048b580de6baaf16b066634ceb465a95e31695ce626af16b457203d7885ca496a0e32c4fac9449ce6ab319910c969d41133ef423042012922e7682a9c39c6439d5b17a3
theorem b283:Impossible (0x800050804100000000000000000000000,0x1029141010002000000000000000000):=k 9 6 9 0x8448c44bc96e8d72c5ca83524546e24c07b956f042c21ba46c829cd16031552ca6b1106c3
theorem b284:Impossible (0x800050800100040000000000000000000,0x1029145010002000000000000000000):=k 9 7 10 0x1d58b8aa1394a1c491b63284f071594d4209136c6559a1306e96269592d55c1e8e53293add2954c6261b5098374ad49ec34d863c4d97c2605a20b0666b4c32a1a950288c959c6db2f146505aa93715166658375302aa5c832626c3
theorem b285:Impossible (0x800050800100000100000000000000000,0x1029145010042000000000000000000):=k 9 7 14 0x3d26420a03b910e84be5b5bd0cd0e4809a44da7ab4def31c84d82d448826335e89439aa9d3166ea85d83ac17e44588c179d548458201628d0bc4c551225886dcb225d120d162093257bd8663
theorem b286:Impossible (0x800050800100000000400000000000000,0x1029145010042100000000000000000):=k 9 6 10 0x7a70bead828e6db54a12c33662b687b788d910b6089b891860a95b2419a8d558bb1c55e98e0ac4f460c02e5305f574db589ba60fa0c412643
theorem b287:Impossible (0x800050800100000008000000000000000,0x1029145010042100400000000000000):=k 9 6 10 0x165096a0cf40a4a6b11860c02e5317b0054ac96b0d1907ca1e6019ed64b74f0a562b7289424618ad8a20066a306728216198c898a29eb
theorem b288:Impossible (0x800050800100000000000000000000000,0x1029145010042108400000000000000):=k 9 6 9 0x253a395051e2401ce5880cd106312254bfa15a94c3050645344c3d4e520c327083287cab5f5ca679084d2b448939a6a3
theorem b289:Impossible (0x440050800100000100000000000000000,0x801029141010000000000000000000000):=k 9 5 11 0x765d9e4a29faa0c9d3f7c92146d38c9d77269d6deaf48ebc7c831a6451b5306a81919d3
theorem b290:Impossible (0x40050800100000101000000000000000,0xc01029141010000000000000000000000):=k 9 5 10 0x1a3376a6b06e80d56d7e42b1464d5601136ac38e97a28250e6d4cb2bdeaa41d3
theorem b291:Impossible (0x40050800100000100004000000000000,0xc01029141010000001000000000000000):=k 9 5 8 0x12d85622f3462b8bfdba43a6d4165922aaf5547bb74bbb2a6bb2f8d5870e849626a723
theorem b292:Impossible (0x40050800100000100000010000000000,0xc01029141010000001004000000000000):=k 9 5 10 0x1aa593660a24039911452f30411e3561c45aece46aa451555a244a3
theorem b293:Impossible (0x40050800100000100000000000000000,0xc01029141010000001004010000000000):=k 9 7 12 0x11976ed41c9d3058f1c99644e9aa21aac4a5ddf395e6d97c4e8a460347274d969d0c8c4a1a9eb31ed96403ada619bccf49b505926053ee9414cbc44803e513c578916bcdd7abd1e45af4df2c421c8e469adb26455582c51028e6b
theorem b294:Impossible (0x40050800120000000000000000000000,0x801029141010000100000000000000000):=k 9 7 12 0x294dbd2c162b62124355aa7da9ac9992d0215be94194c4843810c15b2c6a59a80c369de47f4b9c458e2b31af4103c01b27d832603695c643025063c500908f4a278af4ab2c90664ccb
theorem b295:Impossible (0x50050800100000000000000000000000,0x801029141030000100000000000000000):=k 9 6 11 0xa8ab57cb14038b05b75dcaafb102d64b11cac9e05bcd8ccd6746a72218a906114647b797cb3a4a8135331aad266e3
theorem b296:Impossible (0x2040050800100400000000000000000000,0x811029141030000100000000000000000):=k 9 5 9 0x3369fe33729f64ebb5112e9da9304f14e901c6dbab2c957895f978d14de604b
theorem b297:Impossible (0x40050800100400000000000000000000,0x2811029141030000100000000000000000):=k 9 6 11 0x295845f57c28f32c8f2c65962c08d6a74ed53d33026a988aaaff227da0551b87a78962725fe40940cd6ae948fdae463913dad5193da2ca935703
theorem b298:Impossible (0x2040050800100008000000000000000000,0x811029141030400100000000000000000):=k 9 6 9 0x34d0e351d066cab9794c16b95f309ad4742252b974fbe525a625065494553326e5e5a2a2c84b
theorem b299:Impossible (0x40050800100008000000000000000000,0x2811029141030400100000000000000000):=k 9 7 13 0x8cb1e8b095322ac79a51ac572ae5caf9535f80f682681ca80b958a31e457b8ca6d0d01d0d2ac4619e2cd5526354b164565c96cb64f1e31126a7ac5df319ac54fb25b212e948b91ecdf26a24ed76a57d832703
theorem b300:Impossible (0x100000040050800100000000000000000000000,0x811029141030408100000000000000000):=k 9 6 10 0x1d43202c98b95be4add30da8de888b91924c9190e7030cb9f88cbb26439dab15ae047437c88b6b65a4991d851d33c4992a4c71c73
theorem b301:Impossible (0x40050800100000000000000000000000,0x100000811029141030408100000000000000000):=k 9 6 9 0x1192179f2ef2446af9547ca3cdaf9478a7da91ce6cfe232fca436f9e53c88b6b9cb051a33951812a8b72638e39f73
theorem b302:Impossible (0x4000010050800100000000000000000000000,0x841029141010000000000000000000000):=k 9 6 12 0x2a6c2e4fa60bcd4f91d3367492679f548e70c345c51d6c5726743bdb27d507375aa349914f2c143f6b71af5cd6db5a84b
theorem b303:Impossible (0x4000008050800100000000000000000000000,0x851029141010000000000000000000000):=k 9 6 11 0x6a272a46ef020663bc16254961ad6fb438a049a9caadf2407f4d1157646ac461a0e96ef7da04d46d14dec37ae1cae4cb2320918033
theorem b304:Impossible (0x4000020050800100000000000000000000000,0x859029141010000000000000000000000):=k 9 6 11 0x4bb40b542307dd09098278e7dcf123c4996edea1a90b418266b6f10a2f824d4f544e249aa4f731e02a1ebcd6b
theorem b305:Impossible (0x4000100050800100000000000000000000000,0x879029141010000000000000000000000):=k 9 6 8 0x595e6871a0366b1e767ec9907bb6d82a4b0f4619d3b07a256c5c66a9158b32cb3655469b4f90846af3cb5ad26a514ef4e534206643
theorem b306:Impossible (0x4000000050800100000000000000000000000,0x979029141010000000000000000000000):=k 9 6 9 0xad41d94243a574943c16240a1f10660991a82844ef6af078c4a3dc813abae7001266c328b9acc859c004a2a1bd763
theorem b307:Impossible (0x10050800104000000000000000000000,0x4000841029141010000000000000000000000):=k 9 6 11 0x431484c9c2038b1caabf0e8bc92ec4011c201e805d2626f918fb22701d24069d34190d5414cb40e3
theorem b308:Impossible (0x400050800104000100000000000000000,0x4000851029141010000000000000000000000):=k 9 5 7 0xa8871444b40f20a369dadeced386b9b92e6b518b9a71965a54059d3
theorem b309:Impossible (0x400050800104000000000000000000000,0x4000851029141010000100000000000000000):=k 9 6 9 0x75515b7c892c4a389ae7a221d3301ae272c146b5c640a6b92db271b24d88c4230f2d16164a34182e20534d76b9761e582a8ceb
theorem b310:Impossible (0x4000050800104000000000000000000000,0x4000c51029141010000000000000000000000):=k 9 5 9 0x54d05c3d31e0288e252b041ee4782701a9324a8e5578f5c1409d8c9303
theorem b311:Impossible (0x50800104000000000000000000000,0x4004c51029141010000000000000000000000):=k 9 6 12 0x24c9f54c48abddf2816946bb433ea51c70cb669b5659528ca0c52b5c0d96ad016eb5dd6f21a16c905af95a7cff34221c8c162955071952ec70a9065889c7a0f246059d3
theorem b312:Impossible (0x4000050c00100000000000000000000000,0x4000841029141014000000000000000000000):=k 9 6 10 0x3f923f129301b278f086d689f4c95d17823216305e63552af313f16ae96d642476a84648c8f3b2f29902cd16b5791910703
theorem b313:Impossible (0x100050c00100000000000000000000000,0x4004841029141014000000000000000000000):=k 9 6 10 0x9ca942a584da6bd72d18cc7767a9bef94d2f268a1256b0d022c1cc898a5f966ccf6c73dcc9e0a3bd53bc8300131f6a0c4943
theorem b314:Impossible (0x40000050c00100000000000000000000000,0x4004941029141014000000000000000000000):=k 9 5 8 0x26c7281b0d698bae64fe60a9703914e5818fcb0cd830d4f95c69540d48610b
theorem b315:Impossible (0x100000050c00100000000000000000000000,0x4044941029141014000000000000000000000):=k 9 5 8 0x1f2b58b51091e26421030482d9afab31082638cc0fabcb
theorem b316:Impossible (0x50c00100000000000000000000000,0x4144941029141014000000000000000000000):=k 9 6 12 0x952007dadd3e98b4c5548a4391c664bca070ca9002e1f3c4f633a6035a8ec3a6a997fe4f1a9e535f57eb7483bf67099b1d4c6c9fc5b24874b548c9f9663
theorem b317:Impossible (0x200050800180000000000000000000000,0x4000841029541014000000000000000000000):=k 9 6 10 0x2c985530e7be629f243c0699039965eb79af798d39d27ca5642331c937b2194861aae8e3263a1dbcd72ef7851576b320f3
theorem b318:Impossible (0x50800180000000000000000000000,0x4000a41029541014000000000000000000000):=k 9 7 11 0x8cbd4aa8ccff952065e8f7a2e8851e74cc14eb62f5582de65ed68af34aba54ae17468a6432eababd532003dc19a91cfa479ed644a5aa7ca138232715d8d16a2d511c6a7796dac1460bb59d60b426d521053a4d56d7d582fe449ad723
theorem b319:Impossible (0x450820100000000000000000000000,0x4000841029541094000000000000000000000):=k 9 6 10 0x229276b22557a509689803140e4606392f1b20909801176f0e111ea4b529c42d06431cf721a7ddab507209b4d6aeb40a838581d685ce436a0d869723
theorem b320:Impossible (0x20050820100000000000000000000000,0x4000841429541094000000000000000000000):=k 9 7 12 0x2ad0ee6072416ba810e67404c66b4e863b3b5fd3a7dd4da6fca835aeae50e70a63853a704fb36b5a81cc16af081d3316b535aba9ad4d96c9e3c622135ed7a5c282b80a74a27a55a71af304be569c7b5fe538b443856ad0b
theorem b321:Impossible (0x10050820100000000000000000000000,0x4000861429541094000000000000000000000):=k 9 6 12 0x5ed5e1912d81ea6976b32317f99bc872b55b7c214e13272b65900511d0ef96abf2c58e58978437a719f3da8dbc72958f0e62b43be7292a8263c8553
theorem b322:Impossible (0x200050820100000000000000000000000,0x4000871429541094000000000000000000000):=k 9 5 9 0x236e845b4ff6209a4482d784305aac7280986189dab121cab
theorem b323:Impossible (0x100050820100000000000000000000000,0x4000a71429541094000000000000000000000):=k 9 6 9 0x55e2de3c05222df6a64ccb31b07a2bf29f6554fd122debcc877b7cbc1e0a5596579c96f95e1b1088a02afb2444282d8bb5328a15b14c305a1f8f015e99062eab
theorem b324:Impossible (0x50820100000000000000000000000,0x4000b71429541094000000000000000000000):=k 9 6 8 0x1a1c4284e9925780a8007968444ed3543b648472b535b9d3eaa2a21866e81921ad3d663
theorem b325:Impossible (0x200100050800100010000000000000000000,0x4000841029561094000000000000000000000):=k 9 5 9 0x119449d2d5526b69b2cd17cff21126a07d9a2d86d11b1c81486133
theorem b326:Impossible (0x200000050800100010000000000000000000,0x4000941029561094000000000000000000000):=k 9 6 9 0xdc2eeb748d9c65c6a1160e8b23501cd54c7281643b264dd2400bcb3a76b1981f9eeac5e4d566b05468582a924465040d4113
theorem b327:Impossible (0x200000050800100000040000000000000000,0x4000841029561094010000000000000000000):=k 9 6 10 0xda77c5099f4aa04779172941ba4569b7422b34a30e543840b6b73e503c8213755e76903c292bb5c8c074903f52c0018cab
theorem b328:Impossible (0x200000050800100000000000000000000000,0x4000841029561094010040000000000000000):=k 9 6 13 0x8b1228593ae6f0cc5431491d0cca12bd92c4e078b8504ccd496d9c0ba9a34c621b78a69430ea6b51ba971ab7004cd14c216d29e4b6c593404c81da911c196c3
theorem b329:Impossible (0x1000000000050800100200000000000000000000,0x4200841029561094000000000000000000000):=k 9 6 11 0x251cb171cf737a1149fb5f2dd0950771a8b485c8d16bd3cde292c0b01a0340698e4baa3a5e66f51e4f5d8ed7f3b404e70a4d792162b503d689ca53ef2420e703
theorem b330:Impossible (0x50800100200000000000000000000,0x1004200841029561094000000000000000000000):=k 9 6 11 0xfcc9f55d7caf64c97bc9629aaf6b51cb7452659fcad779112a64bce4bba58c96cb26f05abc32d16a1133125266b9814a4b15266bdad1562f3a2e46135e6bd6842909b232aa2c0b
theorem b331:Impossible (0x50800100000000000000000000000,0x4200841029561094200000000000000000000):=k 9 7 12 0x1d962aa3ae637cf9a520116d9be468580d9ca0d2f3f0980d3671969be5b8cc66b58bf323020e70c93148c64a43118c38a34511abc92dc6bb2b8bc4e19335b5580dc0c9cbdbd535a1689521317b588d62b2e0046aa9d36241913
theorem b332:Impossible (0x100100040c00500000000000000000000000,0x1039141010000000000000000000000):=k 9 4 5 0x1e92612d8212713781afc172683
theorem b333:Impossible (0x100140040c00100000000000000000000000,0x1039141410000000000000000000000):=k 9 5 9 0xf569a645532fa9ddf4c877f2833ee787a62b77fee78aadf369fa5bdcdab
theorem b334:Impossible (0x4000100100040c00100000000000000000000000,0x41039141410000000000000000000000):=k 9 7 14 0x4e41418b606a8db8b6c6dc221a8c2d6224aaef6f8aa1cb16a35cd289321a929772910829501b7127c4c15072d52e136fa50b03ad489b7f951bb30479010f84ca68b396016eba6182a2b730500bcc16ab26dc384e8b
theorem b335:Impossible (0x100100040c00100000000000000000000000,0x4000000041039141410000000000000000000000):=k 9 7 14 0x42231567734598ad444624d1dd74b76a7a9598aad033619844a918e841252fd13dc1a0f047c94183549cef6bf3abeadf6993bbf2cb739054a6d360b8499b9729614bf4022afab78a7b9a73766a3
theorem b336:Impossible (0x140040c00100000000000000000000000,0x100001039141010000000000000000000000):=k 9 6 11 0x13b5a6887a67b419dcf0d47e6cb481938ca9132b9e4f5c80f3fc890186791ce99244627b9dedb4c2c52d2ce6b4d3a3b14b261d7e2ab15b4da6d668b3b4da4eb8252dab
theorem b337:Impossible (0x100040c00180000000000000000000000,0x100041039141010000000000000000000000):=k 9 6 10 0x146a8b2627152b1e3c01c0449d40426195bc56910f3d4c8e030e54cb4e4a95d290e0093
theorem b338:Impossible (0x2100040c00100000000000000000000000,0x100041039141090000000000000000000000):=k 9 7 13 0xbca24990109a2407129719b4d573db4351e4c5a2831f9824c84c1e70107193bd6a400856aea094b01a6311b2636a0d93f4c569852ca62b6d4985c46592d74b010704c49c256f31e3
theorem b339:Impossible (0x100840c00100000000000000000000000,0x102041039141090000000000000000000000):=k 9 6 11 0x4ad54ad575395ea156bca56231c48550e9033a543bad909315b64c301ad68a2b683d723d4c0e324c63f1030124c018f3
theorem b340:Impossible (0x8000100040c00100000000000000000000000,0x102041839141090000000000000000000000):=k 9 6 12 0xe95a74c7774c82e6aabcdf281694bb1daa9962b596ec5568cad9864e9832d58bd925f0c11d71156f9b211c30e91964c067ece94aa8fbd425a245acc8b7674948832b67093019b93
theorem b341:Impossible (0x400000100040c00100000000000000000000000,0x8102041839141090000000000000000000000):=k 9 6 10 0x27eaad13a27a427a8934039f12046c98e327cba1037c99e4520158889048826096e64b4099e8dc6079789112146a5b93
theorem b342:Impossible (0x100040c00100000000000000000000000,0x408102041839141090000000000000000000000):=k 9 6 11 0x16ad79f54c54739a196fed6958b0662a22f96ce1354f23a72a6419aafd52fd0c911ad73b50e444c5bea8ca063991f33
theorem b343:Impossible (0x100440800100110000000000000000000,0x1039541010000000000000000000000):=k 9 6 10 0x1a36e36d79a72f337dbb49a3b30572e95c885d48869811a061e5a2bb7ae0d32489f4e6158c10b
theorem b344:Impossible (0x100440800140010000000000000000000,0x1039541010100000000000000000000):=k 9 6 7 0x898dac3018b032d194d3019b2b918624c3699e89a663b4af1953159a2ab769a6331b2590d2b
theorem b345:Impossible (0x100440800100018000000000000000000,0x1039541050100000000000000000000):=k 9 6 12 0x224430d4245f2cd765b5ebf01e78f51e70827b3586cd32e6126b6542e4ba4957722772e18d12acd869d47258c3
theorem b346:Impossible (0x100440800102010000000000000000000,0x1039541050108000000000000000000):=k 9 4 7 0x146a32382295098f7638c39ca559173
theorem b347:Impossible (0x100440800100010000000000000000000,0x1039541052108000000000000000000):=k 9 7 12 0x1d34dbb88e2304ba6da5c8c61d2446894aa488ed25350b91a8d862304b90d426d35c623d4b998f89ca7e9c17044e715860aac11997399ca1321a25ecba4d1138c39488e4704e15132cca2521369a67b0c15c867a5593811d93
theorem b348:Impossible (0x100440800180000000000000000000000,0x1039541010010000000000000000000):=k 9 6 11 0x4a448c35184c24b8c590a249a7e4d11ef6a54d08991e38c92546189289fa951091d9f38f3956a420526e3cca9c5321a55e2b90d3a61925c6244e66b7c22bdec8a9bf3
theorem b349:Impossible (0x140440800100200000000000000000000,0x1039541090010000000000000000000):=k 9 5 7 0xe9e5622af9557a9d96aa3c92627cac40305a643beab
theorem b350:Impossible (0x4000100440800100200000000000000000000,0x41039541090010000000000000000000):=k 9 4 7 0x10b972deab018e10b849814d1b226453
theorem b351:Impossible (0x1000000100440800100200000000000000000000,0x4000041039541090010000000000000000000):=k 9 5 9 0xd5b19422ae16cb8596eacc86d9f492af7996d8a00e92a47245129ccd8ae3942ceb
theorem b352:Impossible (0x100440800100200000000000000000000,0x1004000041039541090010000000000000000000):=k 9 6 9 0x3b429146daeddb6cd7e31e1ed24a9339a5c0a62b4288c3a8a754c96801ec8bd1287944d1119261bcb229ed345621e29739a14d11ed0b44d021653419499af18f229e13
theorem b353:Impossible (0x100440820100000000000000000000000,0x1039541090210000000000000000000):=k 9 7 14 0x52e9e5c5229b09563b5c965e87186d73ba4585cc7324fc9398d31a13854a351ae921622c92b33083626291270b105bc2acf413359a25ed6f6bf24b4180e170acf618e209dc72415b83e5c220c925f0ceb
theorem b354:Impossible (0x100440800100000800000000000000000,0x1039561090210000000000000000000):=k 9 6 10 0x14a55c46e8e55f88007ab67ab0008d54a840f6b510a6a4be1ce64682a206da80062254ab72e1005ba58db40f43c4998f3
theorem b355:Impossible (0x100440800100000000000000000000000,0x1039561090210800000000000000000):=k 9 7 11 0x95ac5ecb5746f91186d100cf5448c40305ac5cabcaa17402401f29de23448e8c960ce163cc8a925208acb8cd4d62c88ab29b5465415717af5525d96e9121100e9fbd5d8f903c922accf7c3
theorem b356:Impossible (0x4000110040800500000000000000000000000,0x1439541010000000000000000000000):=k 9 6 10 0x2247b0aa850e137a7a9f5322f3ee5cdc1035660df3c8142fc1d3024719b6dbbf19808b
theorem b357:Impossible (0x4000110040800100040000000000000000000,0x1439541410000000000000000000000):=k 9 5 6 0x4677bea689b9ba705a6c158b953a70685e2933
theorem b358:Impossible (0x4000110040800100000000000000000000000,0x1439541410040000000000000000000):=k 9 7 11 0x3728955260b866e9d5aa60a8de8a9305cd784d66d14121e8da6d1266e922d526754c1450b9ae39ba6f8537440600485ba9d3c6ea87f93862807ed3a77099c4d7e197e5d270ba3e742867359b3
theorem b359:Impossible (0x110140800100000000000000000000000,0x4000001439541010000000000000000000000):=k 9 6 10 0x2b473a28bdc9d753709be499548e7fb5b9a93a133d498cf6bd1d3f9c65abc99b32ce298c98e36dab78254fcfcfb56a70ad59d28629c0c7e2bd674c5c526e829f664c89b6e9c478e6b
theorem b360:Impossible (0x910040800100010000000000000000000,0x4000001539541010000000000000000000000):=k 9 5 9 0x6cd5bde88ecd21bf3f3ea82b546b831c2a16ecc56f9f54aa5e1d3c562323f0802859d26b
theorem b361:Impossible (0x910040800100000000000000000000000,0x4000001539541010010000000000000000000):=k 9 6 11 0x1199a7e44dbef6be7d0f20a404d745be4050be373367534c683358274e8b427a340500480a3e6b8cd535e713626e1389a63c945e275d7954eab
theorem b362:Impossible (0x400000000110040820100000000000000000000000,0x4000801539541010000000000000000000000):=k 9 5 9 0xcd5208a8af85dd6cd7e9759a8a64ca1a2c482264d473
theorem b363:Impossible (0x110040820100000000000000000000000,0x400004000801539541010000000000000000000000):=k 9 7 10 0xdf24650a6b6db47f2c2f75b048285358ac9796a3612e39287498e743bc59be80e44796f4e0be55afcbd674aab545f2ce8d4a1b8d42323b1a9e4e54846568e842877f990dca7cf4e6ba2c16f97d49d3cb8e00d6af4d11d3a1df3
theorem b364:Impossible (0x110040800100000000000000000000000,0x4000801539561010000000000000000000000):=k 9 6 10 0x2995a01010c06c77c7099b2818ee728047b3048531cf9f34e10f8a051876dd0607972983e8a6ba16a2b5868c8cc0d1b8d33f99a21d576646f4c1dc9d3fcd56647aaa783
theorem b365:Impossible (0x500140800500000000000000000000000,0x11439541010000000000000000000000):=k 9 4 7 0x10a50981b60b3a05c9c5458edc0e3
theorem b366:Impossible (0x500040800500000000000000000000000,0x11539541010000000000000000000000):=k 9 7 12 0x4590e34a9d29aed24396509d1265894ba2ae58acb8adc62b609c9a57e959ae1c8fcd0b73744344808ac79ee41a3d098ad2e06da2dc3732cd578962092281905f8d76d141217f4893f4d6d2cd4b04e8b71eed718482a22e783
theorem b367:Impossible (0x500040800100040000000000000000000,0x11439541410000000000000000000000):=k 9 6 10 0x9cb1191518d2a152167b48411d18d4bccb99b0cc24125e55b930533c1608ab527158b472b444a2f5354bda3c12304e7bcd56f87ee9c31a9c766990621784eb6d11d79b62f8222789c1783
theorem b368:Impossible (0x4500040800100000000000000000000000,0x11439541410040000000000000000000):=k 9 6 8 0x49c61271939410893cb4ac86d371894a4c92072a8ac869d2711479f4f4fa619b93299151783
theorem b369:Impossible (0x40000500040800100000004000000000000000,0x4011439541410040000000000000000000):=k 9 6 9 0x49f18092294af36e13078a75df344e9f3834e78ba55b5bb9d72ca2d170fe319f0da211a9cda6b72f36d33a50df05ce0b
theorem b370:Impossible (0x4000000500040800100000004000000000000000,0x40004011439541410040000000000000000000):=k 9 6 10 0x18a6352fc264b658636cb14a578a4cc498cd1d18258e36d31d745f2ddc97382cc699e0a979915739c1a73
theorem b371:Impossible (0x500040800100000004000000000000000,0x4040004011439541410040000000000000000000):=k 9 6 9 0x637cf8cae7ab734c98d5af18f10b24e31ab1da8464558139dedd61d7c4df799b45acd82dd992769055cfd5fbbb1e9699b9ea719ff3
theorem b372:Impossible (0x500040800100000000000400000000000,0x4011439541410040004000000000000000):=k 9 6 11 0x3d32cc5b2c9204fceaf57a8bc532fd254a495b2436b046f042e417e9a2c168a08ebf5a8c2efe9a2f0735acd0db07a331da39e28ac0f45c3e9a2c5875de5851e9b6f345973c1d53
theorem b373:Impossible (0x500040800100000000000000000000000,0x4011439541410040004000400000000000):=k 9 6 10 0x8b134a98334b16ef226f9dd254c19a505a33b4ed73a41fe996745b4dada9c82c06d1675be71ba705380c8ea8bc5b0dd48e9f345cd64db
theorem b374:Impossible (0x180040800500000000000000000000000,0x411439541010000000000000000000000):=k 9 6 10 0x1b6a09bc990c51cb87c6898a203dfc516db4863384ca445164184ce0b29ae78bdc85942783
theorem b375:Impossible (0x2100140800500000000000000000000000,0x491439541010000000000000000000000):=k 9 4 5 0xa7ef8858b84480387c133
theorem b376:Impossible (0x2100042800500000000000000000000000,0x491539541010000000000000000000000):=k 9 4 5 0x62b1f79121973991ca573f5933
theorem b377:Impossible (0x2100040800500000000000000000000000,0x49153b541010000000000000000000000):=k 9 7 13 0xa7e8f385d78448f2e846a04ac76e0fc2280d77e5a321165b2e552aeb81560c44d91aee5782b34188d404cde9fa68b062d141781ede2d122c1704c06f89ad17c217294af04bb502b326674c56fe52b55a53a9ac99c3fcd578e4b
theorem b378:Impossible (0x80100040800500000000000000000000000,0x2491439541010000000000000000000000):=k 9 6 12 0x6452ca55b176931a3ce277962093045209c8c96890cbc5a525a84e078b232a22f174f8b2311a844ac99866490bf289301e2892294a038daade488899ce707882e2b
theorem b379:Impossible (0x100040800500000000000000000000000,0x82491439541010000000000000000000000):=k 9 7 11 0x36d958ae85e2c8e53a57515c4845ae7021712170061b7d50956bb3426e0b8ebe0a914c9996453392a3d382d32b7bf05264e328725ae4e4b6db77a07231695c274ec799201160c32fc9075c548be1fe64f5611689ca001f8ccb
theorem b380:Impossible (0x180040800100400000000000000000000,0x411439541410000000000000000000000):=k 9 6 11 0x252a5222ba91926c8ae9cc16bb139058ad2262c663b7b243a9bb99ae298f374b9774cd2945371a43f1c2aab0d0983
theorem b381:Impossible (0x1000c0800100400000000000000000000,0x491439541410000000000000000000000):=k 9 6 10 0x3d700e4e9c31cbd38e85b25ce3943c9947f97b94e4d79b49935c37670b49aa7e797bb7d68b824e4d6446e7e9a3cabee538c36511b2f841e2f02beaa29d53
theorem b382:Impossible (0x100040800100400000000000000000000,0x4914b9541410000000000000000000000):=k 9 6 8 0x1ab94b294b04acc8ca2c22818adde94b953c06338cd140558a6e306436db6991a103210859aa91749c0ab37c53019ed6e79f341b70553267a3
theorem b383:Impossible (0x4000000001000c0800100010000000000000000000,0x411439541410400000000000000000000):=k 9 6 11 0x858e170b38016f0f091c84b9c1369badf79c25cc5724538c89e4dcdd6e3a48cf09c0b91c9ac36c4de1933
theorem b384:Impossible (0x1000c0800100010000000000000000000,0x400000000411439541410400000000000000000000):=k 9 6 9 0x64d054bf3fc99b54889f04cbd7e0fb539cd6cb5cfc194b9a16d37d7c9c2596a17e3c8e345fcf8fcb953210f5f2e6b22373
theorem b385:Impossible (0x180040800100010000000000000000000,0x4114b9541410400000000000000000000):=k 9 5 8 0x38dca4202cb3dadca2cc87b5f6d53f0fb4a90735a93ed36133
theorem b386:Impossible (0x100040800100010000000000000000000,0x4914b9541410400000000000000000000):=k 9 6 9 0x2c95214980ce93e3a5d24419f656b86a9925ce445bf1354eab2af1508569f2de85a523a4e00a00ea6d4d8e7ea1b5b99b3267a3
theorem b387:Impossible (0x10000100040800100000000400000000000000,0x411439541410410000000000000000000):=k 9 6 10 0x294bc79690552066359c472f9c299f0a55a5e9b62983aa699a49b3c99aa2997e5c28f68a553069f111131560851cdcb448f634633
theorem b388:Impossible (0x10000100040800100000000000000000000000,0x411439541410410000400000000000000):=k 9 5 9 0xc490b00ae78cd4aef695232d4d93a5a170ccba4853460a43415736f83
theorem b389:Impossible (0x100040800100000000000000000000000,0x10000411439541410410000000000000000000):=k 9 5 9 0x327168f26dc258f80cf457a2acd9a2e7d179e6795473aa5e58964acc055c3
theorem b390:Impossible (0x1000000040c00300000000000000000000000,0x101039141010000000000000000000000):=k 9 7 11 0x5a9af3335a60c9f9ce40f0cd6a5f9f3de6c6658cd3190dd2dc529a767e9aa1a18ec8975685867d66b423552df245fa6ce659f305b2362319284758e50f30a535e0b64c1e7cc7267a9184a7c3
theorem b391:Impossible (0x1000008040c00100000000000000000000000,0x101039141210000000000000000000000):=k 9 6 10 0x11740a5e8f9d0fe768f179256a558656b5276a95a0aa4832b5bf30ca1de6b9317ea44e2522a31ad10ef25407401943a96446b6cc178948a8c7c3
theorem b392:Impossible (0x1000000040c00100800000000000000000000,0x109039141210000000000000000000000):=k 9 6 11 0x95304c32dc972c92bd7d8e06099a13a5d024d336465266c34c8f2526394967fa41990ec1a95683454b
theorem b393:Impossible (0x1000000040c00100000000000000000000000,0x109039141210800000000000000000000):=k 9 7 12 0x2245254425901824d13492ad0609039772629524980368b2ae24e198ad5278b0a931b977ad32a4926232b019318ad954276be0cf0164126534c74d82d08e4a91a6548321fe480d397ab1da642218c76f0dabf571ae5d582c7d8c32637aecb
theorem b394:Impossible (0x1000008040800500000000000000000000000,0x101039541010000000000000000000000):=k 9 6 11 0x2da075a2a0e2240233b6cb91ad12568ab31a24c65a83c4ae4065494c328726612e40747b469257a0ceb552a5ac87ea67bc892473906617e94db759332da03d1b2a290c2963
theorem b395:Impossible (0x1040000040800500000000000000000000000,0x109039541010000000000000000000000):=k 9 6 11 0xf533828ac412aa60ea689215f12bf9a47aaf1b948c56df74255c180d4212e76c9c849397d583230eaa63c763
theorem b396:Impossible (0x1000000040804500000000000000000000000,0x40109039541010000000000000000000000):=k 9 6 12 0x1390083cf0ad151162256e43c45c1ce48ebcf1c8e93a5ea8d5578731487c3b4c1388499f56590cc1f75e10763
theorem b397:Impossible (0x1000000040800500800000000000000000000,0x40109039545010000000000000000000000):=k 9 6 8 0x2491f02671690f07560c22432d0b869931ca7e8141d8d5339e1e065b80796179c2f413c79c3035723
theorem b398:Impossible (0x1000000040800500040000000000000000000,0x40109039545010800000000000000000000):=k 9 6 11 0xe57290556a85394123f165da954323a1dfa8adeaeab84c9782a6ca60b3630cf5664fd4b3d5fa69745f63a54ce1cd76d41e48d79eed93a5e3cb51e49f069cf261b3ce1e31ab
theorem b399:Impossible (0x1002000040800500000000400000000000000,0x40109039545010840000000000000000000):=k 9 3 5 0xb99cc9f07458c
theorem b400:Impossible (0x1002000040800500000000000000000000000,0x40109039545010840000400000000000000):=k 9 7 11 0x69b446221725a2b458fcc56b1289973a254f4da2e0bd6973260ad4a71b68859a0cb2b901d9176a0c49ca994e689b64c9f9ba4989ce8b1374dc822c8f0a834f66b965483727293bc180166b1374f9f80934c9a9b34226780d32ac4f091a0f4b
theorem b401:Impossible (0x1000000040800500000000000000000000000,0x42109039545010840000000000000000000):=k 9 5 8 0x214bcc6e0f849d33d7982cd8e14bca855d7966c7a5993
theorem b402:Impossible (0x1000010040800180000000000000000000000,0x101039541410000000000000000000000):=k 9 6 10 0x1667344099355c246093576598da2e2e72656ba72064ed499b8db24c12ec02982d961225191eb
theorem b403:Impossible (0x1000010040800100400000000000000000000,0x101039541490000000000000000000000):=k 9 7 11 0x27682e1e4480c9cacd70a1c83c174f6a7a12de9da40884500d1211a5639f3f13441b5064305aa5e19371abc02ed5c7e371a39c2f12678cc19235214fbe5ec9821957d9a4cd09df9e5b55560350f0503b5556164c5e7c3
theorem b404:Impossible (0x1000010040800102000000000000000000000,0x101039541490400000000000000000000):=k 9 6 10 0x79a8507f2d2db4596d82fc7b923812567b50ff3dd4286cc170b9a72db247c660813ab55f6d2bde6768164349ae4484565fabb3862bb223b1f0e66c162608b9e294c4b
theorem b405:Impossible (0x1000010040800100080000000000000000000,0x101039541492400000000000000000000):=k 9 6 10 0xd59c91d5429ba4abc8216fba274acae315a2b7eb2a09087396014e976ab65ea64d5449ae60899993f3c4893d619f18c65c20574acb6b0e950825ba5ce2b429c1683
theorem b406:Impossible (0x1000010040802100000000000000000000000,0x101039541492480000000000000000000):=k 9 5 10 0x14b6bc4c89d7a864649a72ed62a480ac3cd32c8b86d98a22c674a1443b1c492b
theorem b407:Impossible (0x1000010040800100000000000000000000000,0x101039543492480000000000000000000):=k 9 6 11 0x44f9d33c35513b0d2a12b455fd6c2d08c16c8d2a0b2db4a604624e2bc887a0a30dd3221bf51a8c2b1c6535290a4589739bcc1393c29970b64df69b099c17a3
theorem b408:Impossible (0x1040400040800100000000000000000000000,0x111039541410000000000000000000000):=k 9 5 11 0xcb7c32d4e1d61d2872dcf1873f59e5f2a9b8f5c2dc6b5231457cb314ce70694c4b
theorem b409:Impossible (0x11000400040800100000000000000000000000,0x40111039541410000000000000000000000):=k 9 6 11 0x1bb5e980789c7ccf039b2d1e629d49ef9cd66360f7af8a9cc8992539858a701d52e101f4603a0edbb04b5503e02a8c9d67b70b44ab05d74eb9e7c3
theorem b410:Impossible (0x1800400040800100000000000000000000000,0x10040111039541410000000000000000000000):=k 9 6 11 0x59c7d62b61ea39738e74baa6d44adf2c41e6659660f7c8150fc4b99a7505c36576581e709deec4acab0511540bb079a50968dd6fa5c783
theorem b411:Impossible (0x1000408040800100000000000000000000000,0x10840111039541410000000000000000000000):=k 9 6 12 0x1e6a7769a2287765d4a42df9a725af4a7de74a12f5124a7e60a894ad49925389445f08490b95ac276d9675c4a5c301d258090f276f0e9287d24acab
theorem b412:Impossible (0x1002400040800100000000000000000000000,0x10840119039541410000000000000000000000):=k 9 7 15 0x367123ce1e2f36ca24238acb6997e314509e3cf095c34bdcf9c790ce9fb74954ae9fb54991143bba78c7865e224943c62d1e2479c0abf55ac23a9cb93881965b59b44991270cfd4669530643208e9c783
theorem b413:Impossible (0x1000400040800100000000000000000000000,0x10842119039541410000000000000000000000):=k 9 4 6 0xed2a01fd478ddc6865e8
theorem b414:Impossible (0x10000000c0800100400000000000000000000,0x511039541410000000000000000000000):=k 9 6 9 0x35f039220e78fe3fcf9ec7495248c4649aae3c8e2f16ce397670cc986da5cfc8bd768f148235556e00b364b282d0643
theorem b415:Impossible (0x1000080040800100500000000000000000000,0x5110b9541410000000000000000000000):=k 9 4 7 0x24c65e8878c152077c678356d915c3
theorem b416:Impossible (0x1000080040800100400000000000000000000,0x5110b9541410100000000000000000000):=k 9 6 9 0x9ad5acd58a12558a1edb73a1b4565c059de4b334fd3abc3118381888a4517ea839ad97d38cf1c0c9e3c79ad4b
theorem b417:Impossible (0x1000000040800100400000000000000000000,0x5910b9541410000000000000000000000):=k 9 6 11 0xaae0569922b11a20898923bd48d12242901ca56bf4987e2646f37ca6b21f0c92942485899a0e6059568d5f8c52a4aa528860588d622398d02cc6b5789127ae47a3
theorem b418:Impossible (0x1000000042800100010000000000000000000,0x511039541410400000000000000000000):=k 9 5 7 0xad05d98cf1b24c80132c603488e2a8d405aa5afa6eb4a9aae44d2dd7c723
theorem b419:Impossible (0x14000000c0800100010000000000000000000,0x51103b541410400000000000000000000):=k 9 4 7 0x492212469bcd1ef6390f3787892487e3
theorem b420:Impossible (0x10000000c0800100010000000000000000000,0x40051103b541410400000000000000000000):=k 9 7 11 0x5b5f6c3132e385d663db858e1f72e413b9ab58d8d4b65d3e18149acb6c7099a648e990a645cb6f9e6b2db54c9367c5878fcb0cc5300659e438db99ab9ed6c73aaf35e4cb489f651245d4b827970dab
theorem b421:Impossible (0x1000000040800100010000000000000000000,0x5110bb541410400000000000000000000):=k 9 6 10 0x2964fc3ce0c15a54f102ca4284605cb2c2696d6e74596508c0998ad8ac1d8dd72ba529f4352807698ac26c809bc3dce52c9e6993b1a0cab
theorem b422:Impossible (0x1400000040800100000000010000000000000,0x511039541410410000000000000000000):=k 9 5 6 0x1962bd556f0ccb06c01633463990e7239abd783
theorem b423:Impossible (0x1400000040800100000000000000000000000,0x511039541410410000010000000000000):=k 9 6 9 0xc491c29a7c4956aa97f855bc332cd5efdcf1614c1ba4780b53d6a549ea6c78314e03202f18a4ab19c33
theorem b424:Impossible (0x1000000040800100000000000000000000000,0x400511039541410410000000000000000000):=k 9 6 8 0x56e170c491e4fc0aba5260adc19558fd7cff5c2c1f1a5c332f13553923e0c103db323d1aa78750c9636c80d226170ccbd48f35327b18335c670cdab
theorem b425:Impossible (0x100000040440800100100000000000000000000,0x1000101039141010000000000000000000000):=k 9 6 11 0x294eb0625899edb8deab1793c7954e97075374be419b024c8d59f29150ca6cd0b9aac239a5058038ca377189d663
theorem b426:Impossible (0x100000000440c00100100000000000000000000,0x1000141039141010000000000000000000000):=k 9 5 7 0x10e2873f3d8e5aaeae7283cfd48582a205c30e9eb
theorem b427:Impossible (0x100000000440800100100000000000000000000,0x1000141039541010000000000000000000000):=k 9 6 14 0x7b4283c75b1c61e021b8b04ce9f31cf698a4d6813d0d37698d2bb529ac43aa0ec3014be7e34ca6d61e0e92341e67cc369f149806b98dc063aa6eb43892ecdf88be70a60bd522c60dcb
theorem b428:Impossible (0x100000000440800100009000000000000000000,0x1000101039141010100000000000000000000):=k 9 5 10 0xf5c2eaa641e56e7e70cb6f9e08e592db23e625798ef64125280f1813
theorem b429:Impossible (0x100040000440800100001000000000000000000,0x1000101039141010108000000000000000000):=k 9 4 5 0x54f6409c9fb205c06889e63
theorem b430:Impossible (0x108000000440800100001000000000000000000,0x1040101039141010108000000000000000000):=k 9 5 9 0x1899aa0249392d121961952f14a8c74922752a469f2f0c08c52893c603
theorem b431:Impossible (0x100000000440800100001000000000000000000,0x9040101039141010108000000000000000000):=k 9 7 11 0x2726096957c561890cb0ca96091259324d801b28b196c88592d4a9aa02491b2a963b6c7001f9325a242493a244b997390201a4d124786a5aa7818e69ba4888f8fa9d3c305452bfcd97499ad5343918162f031d13
theorem b432:Impossible (0x100000000440800100200010000000000000000,0x1000101039141010101000000000000000000):=k 9 6 11 0x9308d330f4d34086b4b7e47b1ccb940b92dd98ee52638732b342cd6f5276f3376551d305f4959b9375a84526ab191e1966386fb4ea18d34c83452cc1f3
theorem b433:Impossible (0x100000000440800100000010000000000000000,0x1000101039141010301000000000000000000):=k 9 6 9 0xa5bcd97d74b2795a63220084e537477f13114b44f8aa57d970ee954e98802c92b29a04d06b995ac5d2ba4a9009d2b97a531d8976a0732e1893
theorem b434:Impossible (0x100000000440800100040000100000000000000,0x1000101039141010101010000000000000000):=k 9 6 9 0x626d47260c9a53135c8b2c8812f2af032eb76e11f2276d54310b656e430ebb6ef39618ecbd5423143
theorem b435:Impossible (0x100000000440800100000000100000000000000,0x1000101039141010141010000000000000000):=k 9 6 9 0xb5fae22da83601941c4a5e9e7358e0ba582509ba6409d54c213b2f12c5dc6cedf3a1662d64765a0c4b29b74a78cd31552b488c13ede986736cf11864d6c8c63b3492c78ca2ccc20ceb
theorem b436:Impossible (0x100000000440800100000000001000000000000,0x1000101039141010101010100000000000000):=k 9 6 11 0x14d43b131449831485809c2532e9152e1fa81d08a404f4bc4a719204e53a7c70596a8cf8780eb8448e452d3f15c88cdf285ee900b312d534b438609b2e3a93c0e3
theorem b437:Impossible (0x100000000440800100040000000000000000000,0x1000101039141010101010101000000000000):=k 9 4 6 0x14a97b9704d264597c3a55274b274c91783
theorem b438:Impossible (0x100000000440800100000100000000000000000,0x1000101039141010141010101000000000000):=k 9 6 13 0x7ced3d8a424420b194283db94fd0910f04a93e09cd5343aa1884a263b40f7952fe848fcda689011eb35b6431d1650ca80883
theorem b439:Impossible (0x100000000440800100000000000000000000000,0x1000101039141010141110101000000000000):=k 9 6 12 0x5e666c318e0c39bc701a22406596ac1dae40271927cf4c755127834678a2dc4b94c364d72e4e5bd25398369c239e282e0e1c2ac12c59c30eb
theorem b440:Impossible (0x100000000040c00300000000000000000000000,0x1000101439141010000000000000000000000):=k 9 7 11 0xc9306b4c3f3763e50ba4c373a528a643426a1291d7c354b6dc26cacb2cceb6556e848e68ab2988cdb6a3219ef3b552d4bb335a440e79216aaa5a931b937dbecdd314d54c70d29ee509c7dd2a912a9909765fadd253ceb7544952b3419f3
theorem b441:Impossible (0x100000008040c00100000000000000000000000,0x1000101439141210000000000000000000000):=k 9 6 13 0x6b6c2d767c49393542014b9401330e7d9127adc6a94d5822714f528a63a1da254d4f40c98d69498cd4531bf3b50392d016b65f53a3cf405a60abb1c3
theorem b442:Impossible (0x100040000040c00100000000000000000000000,0x1000109439141210000000000000000000000):=k 9 5 9 0x12d79250300e755275202b120222658fb38a1cf725ca1acd3e09663
theorem b443:Impossible (0x100000000040c00100000000000000000000000,0x1040109439141210000000000000000000000):=k 9 7 11 0x2c9f8077aa15ac7d16314f578c74cabf0c62922e62c7cbd5a6479c3f2d94bbb040db5050c49c931c066f08ae24747cd526722702e765b56c963a6548a907691293f41538bc9bc96e735ea3442e1604cc14c765993
theorem b444:Impossible (0x100040000040800500000000000000000000000,0x1000101439541010000000000000000000000):=k 9 6 9 0x4923e0fe247ab949f46abe039c2d127214fbd12561b4b825aaf8cc61922a3dc8b20cf1d2b922f8123068954509763
theorem b445:Impossible (0x100000000040804500000000000000000000000,0x1040101439541010000000000000000000000):=k 9 4 6 0xe4b2d33f879b4f84ceac3202c66ba3
theorem b446:Impossible (0x100000000040800500800000000000000000000,0x1040101439545010000000000000000000000):=k 9 5 8 0xc51242550e7d58a6335a63cf12c66192a1ad325e69933a1357c3
theorem b447:Impossible (0x100000000040800500000000000000000000000,0x1040101439545010800000000000000000000):=k 9 7 11 0x2d44f658a67dd962bb2893124a76bc0b99ad50315255fac57ea9595153a335a63f36a34f87a5993b56e391ad1a6592a556494a2af160480ee6bc3c5bd5af3c5a134cfc3c5bd5c10994c67ce9260b9b56e3
theorem b448:Impossible (0x100000010040804100000000000000000000000,0x1000101439541410000000000000000000000):=k 9 5 8 0x7355c3897b912d01e36ca115ee96272a1c421a00f870b83
theorem b449:Impossible (0x100000018040800100000000000000000000000,0x1000101439545410000000000000000000000):=k 9 5 8 0x21225793ad32a9d1b13f5427e70c5bc5b900e76f1d14acab
theorem b450:Impossible (0x100000010040800300000000000000000000000,0x1000109439545410000000000000000000000):=k 9 6 9 0x28962df025a384e3396c70cab656e0e70b9a3efd93097f6708c70e69930eb84e3048d78603
theorem b451:Impossible (0x100000010040800100800000000000000000000,0x1000109439545610000000000000000000000):=k 9 5 12 0x2e8b5d064aa7877a4abf2c15f6b038a0cb124b2a26407c354b96137cf3209633
theorem b452:Impossible (0x100000010040800100040000000000000000000,0x1000109439545610800000000000000000000):=k 9 5 12 0x54b9630d613032a70e76e1e2a6342722bf062e1e634654327497ce0c2d79e2933
theorem b453:Impossible (0x100000010040800100000000000000000000000,0x1000109439545610840000000000000000000):=k 9 6 10 0xd986e13782333acda9405d0c5c0fba5229b2a1e2b20c65cc4b6cc376da8ce88e852652922f88804b54b17d07455a5993
theorem b454:Impossible (0x100000400040800180000000000000000000000,0x1000111439541410000000000000000000000):=k 9 6 10 0x292fcaa8164d01c44d2eea685a7e32c0cc990d127cf16199034e398d93e13c5b0cce9c6d5aed3a0ef842bbc3a12d66930f87344f4e1f3799d38deb
theorem b455:Impossible (0x100000400040800102000000000000000000000,0x1000111439541490000000000000000000000):=k 9 5 8 0x6509bc1299304ea92e356d9127af12fc522a9570c0b
theorem b456:Impossible (0x100000400040802100000000000000000000000,0x1000111439541492000000000000000000000):=k 9 6 9 0x3abd6a539babd13825acdf3da9eb1998d03e1449eb4ade691751cf2b7a9c519b208fcb028512824b1190b4eb2e357c3
theorem b457:Impossible (0x100000400040800100000000000000000000000,0x1000111439543492000000000000000000000):=k 9 6 13 0x1960e0c6511b26aa2b05b23052a79d293225bdea95a02c412d55f192d4ac96896fcd52ece9441704f42f46ca1dc6884fcaa13b2993656accb
theorem b458:Impossible (0x1000000000c0800100400000000000000000000,0x1000511439541410000000000000000000000):=k 9 4 6 0xf5d9a44d550b09bc354e0e1c5b2993
theorem b459:Impossible (0x100000000040800100400000000000000000000,0x10005114b9541410000000000000000000000):=k 9 7 13 0x18b5080fc4c8e042f0ea9a6ba8f38cf8e5719e015b34641e313b11d3dc073156af878a2ad7f0fc113c519adcdd8d47b44b7aec749223d350934d127be46b94a64f8c480bf57a220958f19a3
theorem b460:Impossible (0x100400000040802100000000000000000000000,0x1000511439541410400000000000000000000):=k 9 6 11 0xaa5f8cdce3269da68b55c67cf14cf3259c16851cf1e604a81b4d7be4649c622958164b42ba30b6a971ce1a53
theorem b461:Impossible (0x100400000040800100000000000000000000000,0x1000511439543410400000000000000000000):=k 9 7 11 0x3668fdccd78672bc2cf4a65b78a184cfd52b862589b289d9429f100ccb6db1b499da54f707ce92148a4d0b6a145099b2499ea9514dc1f3866d9a1cc9c28a684144a78cd1bad81a1ef0a713ad26fa1c783
theorem b462:Impossible (0x100000000040800100000000000000000000000,0x1400511439541410400000000000000000000):=k 9 6 11 0x7250b82a6cef5b2c1cc98b6c807790a60ecf09c094eb604bc668d528444727db091a4852c265b6c88b6c9767c332d560150ae0f15b2445272201970915c1d8f190cdab
theorem b463:Impossible (0x100000040c00100100000000000000000000,0x101000101039141010000000000000000000000):=k 9 6 10 0x2924c867e2ce6daf961c55f054ea9ae1a190ed6d7cb9aa0f58a45824d4b0c1506734488181b339a80eb4ca656a4653419e38486a5a20c2a2254b1230866a3
theorem b464:Impossible (0x100400040800100100000000000000000000,0x101000101039541010000000000000000000000):=k 9 6 12 0x3ad7a7c9b13905e580d4e073d4972878b0b686e385523ac4e0f0c359a97673c3e739c3d0710c523abe6a360905a8dd5c3e7cb51a753dfc947c3
theorem b465:Impossible (0x100010040800100100000000000000000000,0x101000501039541010000000000000000000000):=k 9 6 12 0x9a6305db835cb17c11dc1576e0cd9b875a97e0a1b96f98e38a07cdf381c51631d258e4d382d469d29ca685371e5c3
theorem b466:Impossible (0x100040440800100100000000000000000000,0x101000511039541010000000000000000000000):=k 9 5 11 0x4ed7e49e76a562079891e773a56220f13ad96f50a994da1d40e033
theorem b467:Impossible (0x100000440800100110000000000000000000,0x101000551039541010000000000000000000000):=k 9 5 10 0xa27e9ce509a3c418543a23ad2002e528159bed8614d91813ed1a6c3
theorem b468:Impossible (0x4100000440800100100000000000000000000,0x101000551039541010010000000000000000000):=k 9 6 9 0xfcd1fc1442525340e3569883cf52812f9c95103135a91a2a0bbc92812bc04304d280bae940256c00b
theorem b469:Impossible (0x100000440800100100000000000000000000,0x105000551039541010010000000000000000000):=k 9 6 9 0x215bb8f7f3810d3561566bb6eb46c9873956113ad61e0e36c17058e695df3148d080205ced1e6c155860cf6f65d825b1622873a82976775bf19f3
theorem b470:Impossible (0x100000040800100100000000000000000000,0x101000511439541010000000000000000000000):=k 9 6 9 0x1ea73476c0f48174321aaf80ef0474aa4543e06580d01a74dcdd8895a03e86f990b944a56c00b0e7a3
theorem b471:Impossible (0x1010040800100100000000000000000000,0x101100101039141010000000000000000000000):=k 9 6 10 0x2daa095c30ed48bca33e4f4ea98304dd7adb1c6e5528bcb4ae96871d98c1f45e5f8cc6e1c0310f6e0682d294386099ae0c337a65a014dc6a6a8e28606dcb
theorem b472:Impossible (0x40010040800100100000000000000000000,0x101101101039141010000000000000000000000):=k 9 6 13 0x6e4087b719e2dd278b679e2d1012a6cd63375a7f826e99648b72f0369370308a1b7c58e6e28625460902e952385a0e5df3c4c885a0e5b73
theorem b473:Impossible (0x400010040800100100000000000000000000,0x101141101039141010000000000000000000000):=k 9 6 10 0x2da4be3aa6309787b90aea1c5f365b8da8d865110d0aee146e65719c33be714c52e495820fa3579e2d4a62f168118e192f9f83918f2b8dcd3
theorem b474:Impossible (0x10004000010040800100100000000000000000000,0x101541101039141010000000000000000000000):=k 9 5 6 0x3db14fca5a297e6099ac87d9c2a0e20603428e2ab
theorem b475:Impossible (0x100000004000010040800100100000000000000000000,0x10101541101039141010000000000000000000000):=k 9 5 10 0xbe547978a008c90a04fdf8454978f9f478c8a2ab14e0155e5b38a9043
theorem b476:Impossible (0x4000010040800100100000000000000000000,0x100010101541101039141010000000000000000000000):=k 9 6 13 0x186e09719edd279c29f29043a51462a22b8bc7e11c55f955ba56a4be1b0caef69bcfaac2d98d81554fb75106361982429e2fc40a3f19291771b
theorem b477:Impossible (0x40000010040800100100000000000000000000,0x105541101039141010000000000000000000000):=k 9 6 11 0x3abcdf04304e17f2e36b27935cc6908a4333278a31d71b34e0b078809de44633bcdc7f87e5c2d20b780d62c132754a3
theorem b478:Impossible (0x10040800100100000000000000000000,0x145541101039141010000000000000000000000):=k 9 6 11 0x62be78771a6b8e78173851c83012841939a609736e60aa7bdac44b528ca78bcc95d2bcee9c97aa6126c96e364b19bf3859e5a631aa35e18d5e3733260880a3850b5bb3
theorem b479:Impossible (0x1000440800100100000000000000000000,0x101100111039141010000000000000000000000):=k 9 6 11 0xa9a09daf546e78b8a6de398871eaf9ed3f5c154f79bad6ef8bbccf9fa9f1299ed7e19d3383a00039bdcf687129f0c15abafe113e01507e5dad93ee8b5e1d98720b
theorem b480:Impossible (0x1400040800100100000000000000000000,0x101100111439141010000000000000000000000):=k 9 6 9 0x2586a30c96580da3f162296bb3170f2a7970cd3247322d6f30ecb437180d85de6940141eb
theorem b481:Impossible (0x1000040800100100000000000000000000,0x101100511439141010000000000000000000000):=k 9 6 8 0xe370f8b77be8c538003d3b129bad7014c5bbce9619c4f494c06e8220719b73a1d4d76021cef34309a14e0b
theorem b482:Impossible (0x40000040800100100000000000000000000,0x101101111039141010000000000000000000000):=k 9 4 7 0x1140f81e0db81709b3c4e62df3c27063
theorem b483:Impossible (0x40800100100000000000000000000,0x101141111039141010000000000000000000000):=k 9 7 12 0x8cb4d21b4d3be08476704478e55680847b00582e044291e8e048184d4502605b96393bc390ac447a1f0cc6f01eec41c79b3def954ec0e18dba52d0e6dcef2a4e13990df200474a2389c3e5c5f37c89dc37332663
theorem b484:Impossible (0x400140800100001000000000000000000,0x101000101039141010100000000000000000000):=k 9 6 11 0xbc997451e4f2f8391e3f2e37e792d01e79121990dd6bad3609717d935a0cf2644e02565b5719ea6a71aed36e25841b6189412c2be6e1eb
theorem b485:Impossible (0x140800100001000000000000000000,0x101000501039141010100000000000000000000):=k 9 6 8 0x76793c128f4eccd743576b669a9c868a9dee2c9a7ac09e4d72763d1ed7254bd7bcef2edf0b75e27a9afab
theorem b486:Impossible (0x10004000010040800100001000000000000000000,0x101000101139141010100000000000000000000):=k 9 5 11 0x765f94bbcf8611c14202d52d5c6480138cc69031a85a8c120941c85480f160e5422deb
theorem b487:Impossible (0x10000000010040800100001000000000000000000,0x105000101139141010100000000000000000000):=k 9 7 11 0x1b9a5d3b00025aa95086804cbe0ea9d4da2c3bad36eeb85bad0cb2e382f53c4a1c096f4c56aaebc80da27a16958a48f25ba7200982b134e94e0a6965c9c326f5e10c10061080b444f43d47e3
theorem b488:Impossible (0x1000000100010040800100001000000000000000000,0x10101000101139141010100000000000000000000):=k 9 6 9 0x528b0c12008bdcb1c8b06a9a225bada5645d50ab67d0c4f25a003619b882dd6bad0e8b7a6eae3d28896a3f1c2f2f161902dd28147c3
theorem b489:Impossible (0x1000000000010040800100001000000000000000000,0x10101100101139141010100000000000000000000):=k 9 6 10 0x657ad4ff3f254827c809f0d664ad7c65d9bd7f11228af2e09c314477aaaf9b547a48dd24464dd5478e6b65ae32cd6caecf0b
theorem b490:Impossible (0x10000000000100010040800100001000000000000000000,0x1010101000101139141010100000000000000000000):=k 9 6 11 0x356cfa104080e15460f46dd6f24aef264f4cde430270f4c10251e305bc48816e39547c30519a4300bd1ad598df238dd66f7e28dcb
theorem b491:Impossible (0x10000000000000010040800100001000000000000000000,0x1010101100101139141010100000000000000000000):=k 9 6 9 0x3a374665d6bcf259392f8c5387990a4c64464e6be5ec9939e79706ad5495c5a6cb320ca09eb00691f89102cc6f9d4735827cf8638c2dcb
theorem b492:Impossible (0x10040800100001000000000000000000,0x10001010101000101139141010100000000000000000000):=k 9 7 11 0x3b3d942e15cb65a626f8572d95c21664d95e887c2b9605c266ae6b1013f0a6c1f35f0b9b37bf1cb42d46cb34ca6365a95a344b75b2fd73c9c342c1b4f827857715f2685b96d5dadd62a9139609a2b9aa7863ad0dcb42deb
theorem b493:Impossible (0x100440040800100001000000000000000000,0x101000111139141010100000000000000000000):=k 9 4 5 0xb4f9629576ac0932d5e4a3
theorem b494:Impossible (0x100400040800100001000000000000000000,0x101000151139141010100000000000000000000):=k 9 6 9 0x990cbd62afcb8db72f68254d53077ad6b06035abbbbf153dc7e01689509ef5bd34495c60e85e74e25e2c3129428b74b9c1205a882c7980d1e2224f27e664208a0598d7a793d7e3
theorem b495:Impossible (0x100040440800100001000000000000000000,0x101000511139141010100000000000000000000):=k 9 5 9 0xe749e4f275be70f3301b55b37a9bd3c603706f9557d4c57a654d32650997537a033
theorem b496:Impossible (0x4100000440800100001000000000000000000,0x101000551139141010100000000000000000000):=k 9 6 10 0x31b1dc158b802a6cb68f20e76bd6b5736a7b71b65bd474d1eef9f3093d45a6e7e344fe479e3e52a6b5b35b8f590d1a3a224e6814ac0b
theorem b497:Impossible (0x100000440800100011000000000000000000,0x105000551139141010100000000000000000000):=k 9 5 8 0x267d6540b03744d9364014bb47cfe4dd56f2a787e608102f4c11e67b7c683
theorem b498:Impossible (0x100000440800104001000000000000000000,0x105000551139141010110000000000000000000):=k 9 5 8 0x2d32702a500b5a254d17ad022ac05b8da3e5d2b000dcd1e67e3
theorem b499:Impossible (0x100000440800100001000000000000000000,0x105000551139141014110000000000000000000):=k 9 6 11 0x7b5b9ccd1b147abe6ea4068444bf05cd40fc3dbe4d25d6fc6a37cfeb89b6e78b0c11dbf926bc77cf0992d4097b055c18e76cbb7c9af98eb68373f19f3
theorem b500:Impossible (0x100000040800100001000000000000000000,0x101000511539141010100000000000000000000):=k 9 6 9 0xcdc23adf3728489702da67bb34a60bac8d196d864f03835665c17899ce8cc917cfd0438520f523522389f007f4a0c86058e78743
theorem b501:Impossible (0x10000001000040800100001000000000000000000,0x101100111139141010100000000000000000000):=k 9 6 9 0x2ed3532c5738534705aa91dc05286f348f8a64da9b34049eb31dab53d7101384a827997f2c480a174c88e904ad603c6a3
theorem b502:Impossible (0x1400040800100001000000000000000000,0x10101100111139141010100000000000000000000):=k 9 6 10 0x1e6bd092ca64de9e5bf2a692679bd609518023cf5383bdaf42582448098255dc0615386d592bb126f012d635771b
theorem b503:Impossible (0x1000040800100001000000000000000000,0x10101100511139141010100000000000000000000):=k 9 6 11 0x536087952ba744175282c66f94336afd36ddf27a4a6ecedbaedde9cbcacbaca24d5dc6167097ac2e8609cdf2f54a044e0d5b0d163d604c66b5eec61aa5ccd93e5b2593e5b25ab7abe6a3
theorem b504:Impossible (0x440040800100001000000000000000000,0x101101111139141010100000000000000000000):=k 9 5 6 0x376dd7b631e40338a0ccb255dcf141bf7279f9193
theorem b505:Impossible (0x400040800100001000000000000000000,0x101101151139141010100000000000000000000):=k 9 6 11 0x3537b56832dc7ac4be5627e6020547a7a6a9f9afc8a92ee80991ced9174326b304894f3f4897963cc13199afc8099a129e7a3759e2a669f10fcb4cad22bf3c04089813
theorem b506:Impossible (0x40040800100001000000000000000000,0x101101511139141010100000000000000000000):=k 9 5 9 0x3a58680d9ad4a0bec8664316034abd56a354df79aa1f66a8c7d5109e7932489813
theorem b507:Impossible (0x40000040800100001000000000000000000,0x101101551139141010100000000000000000000):=k 9 5 8 0x42d72444f4a7ab8739adc12dca870b5c6896447251827944f9afb32751b8d9e6e4e3489813
theorem b508:Impossible (0x40800100001000000000000000000,0x101141551139141010100000000000000000000):=k 9 6 9 0x2f6df772ddae525ce68393170ad39310175b6285b5483dd076325aa2ed8250f4f560e04a1cba50280fdf055f5e8a4d540a010c09913
theorem b509:Impossible (0x10000000010040800100000010000000000000000,0x101000101039141010101000000000000000000):=k 9 6 10 0x727cf54c6012f335e18a634e4d53c27c342893669c50d996d022dffae3179c25c9fd5ab50d18785f25d24514ed403d51625ea58ee7892a813e4a56a3
theorem b510:Impossible (0x10000000000140800100000010000000000000000,0x101000111039141010101000000000000000000):=k 9 6 9 0x1b3659b30cc1d163cb86088e44cd7c020587331a2b679936ca03a8610df200466375870886e5a670a6b8b1ab
theorem b511:Impossible (0x10000001000440800100000010000000000000000,0x101000111139141010101000000000000000000):=k 9 5 8 0x9344932811f1997ea990262464d1d04049b250004adb689f43
theorem b512:Impossible (0x10000001000040800100000010000000000000000,0x101000111539141010101000000000000000000):=k 9 6 11 0x24d31074ad05419b8424d5aa55305fa99e2401aa4abf5d1b6d120262374c0c3c52042a693507c5a6406e746540401b437ac1319a03cd338583454aed70f5a01a54c12f589643
theorem b513:Impossible (0x10010000000040800100000010000000000000000,0x101001111139141010101000000000000000000):=k 9 6 10 0x54120981b97a9302a3cc769174e6db509cb618a9114184aea6d0c2526a4ea077972052c6d34c78319a1cc2a105e2c54d71655168d4c407aceb084b
theorem b514:Impossible (0x10000000000440800100000010000000000000000,0x111001111139141010101000000000000000000):=k 9 6 9 0x426724b6ca9992d3e7e3649d256b96259096295679e401365bd5c49276275b19ea2b301e38c816d34c6c3
theorem b515:Impossible (0x10000000000040800100000010000000000000000,0x111001111539141010101000000000000000000):=k 9 6 11 0xcb6746274cf16f5070c8704e147a91a4dd0277a0a78c5384f4a491e0a8434cf84e11cc9e4d9a0f598c33ea95054369a02818c0b
theorem b516:Impossible (0x10000000000140800100000000100000000000000,0x101000101039141010101010000000000000000):=k 9 6 11 0xe7456d82c089368396099a430398d256a9d8e5d5ee45875c5b93a8610cc6c9a0c964dd322366742c6ac538b1465e55f385832198e326772eaed686e3
theorem b517:Impossible (0x10004000010040800100000000100000000000000,0x101000101139141010101010000000000000000):=k 9 5 9 0x149aaf0ac2522c57464ac3a48170b4049eb
theorem b518:Impossible (0x10000000810040800100000000100000000000000,0x105000101139141010101010000000000000000):=k 9 5 8 0xb6a829b046370b766081289add5fbaf3cbbb1d6b9a166348e63
theorem b519:Impossible (0x10000000010040800100000000100000000000000,0x105000901139141010101010000000000000000):=k 9 7 10 0x6a472f5e9f70ac2098e58ef43025ea48b65a27e15b306a81698db2a069dd365a873285838123182e1de985d2887a62f461e00211664ed44933b9c26182e81025c13d354a84ae554e04d0b
theorem b520:Impossible (0x10000001000040800100000000100000000000000,0x101000111139141010101010000000000000000):=k 9 6 10 0x215b224d5bd28d523563cac8d1b65a8c863718a429c161963ab016bd18e19c264e230335ab54bd604d5204057080c994d4065c2a04ae135c2c56264cf40c3d044a931d96a3
theorem b521:Impossible (0x10000100000440800100000000100000000000000,0x101001111139141010101010000000000000000):=k 9 6 12 0x5abd65ba80a80cb4a93c263fd58668b8af35670f53f1cad2e64e8c874bea64e13bdc25605cac2f8c194344d295373a1112548354a97a99da9cd8663
theorem b522:Impossible (0x10000100000040800100000000100000000000000,0x101001111539141010101010000000000000000):=k 9 6 11 0x126404f489f89eb46995e087a91a4da1a1ebc6992182a9385a5a9c21ded2a6135609023d663c49df05a70742d50c0b
theorem b523:Impossible (0x10000000000040800100000000100000000000000,0x101101111139141010101010000000000000000):=k 9 6 9 0x3ac8550272dd70b1da77baa9286047af76f658b9384d721e192c6a3c48a707e97a7e972c7681305ebb0d02591379a64ec87008253cf46a8127a4e6b3249930b69a240422663
theorem b524:Impossible (0x10000000000140800100000000001000000000000,0x101000101039141010101010100000000000000):=k 9 6 10 0x852239356295680e7b98a291c838340260b648e05873c3648ee069d0d33c7fa95046092215704f8d1c18590c16957c2c3b8cc64b518a41c50db834782d1a2d18e3ab
theorem b525:Impossible (0x10004000010040800100000000001000000000000,0x101000101139141010101010100000000000000):=k 9 5 10 0x172ea97812e9070cd5ba951a3304d16d975a1c17e9c0e3
theorem b526:Impossible (0x10000000010040800100000000001000000000000,0x105000101139141010101010100000000000000):=k 9 6 11 0x25a026a1699be709ab5c68c29ae7465d6f0775d4ae9297ca99f4230078e8bb573c3222b0ba134f5fb295822356cd65b70ba0e3c705eaf890e5dd982284a85813
theorem b527:Impossible (0x10000001000040800100000000001000000000000,0x101000111139141010101010100000000000000):=k 9 6 11 0x422c463821a636c9530e95e219b6d40e2870b47a2d33848a8f734312d53791208406ce19a9a2e153a3302633466e13f2560cd71a3464af72170b2a18e0b
theorem b528:Impossible (0x10010000000040800100000000001000000000000,0x101001111139141010101010100000000000000):=k 9 7 11 0x12a2d6eb64b7cd3897c2a65cf84d3983c5c551d072db21b4eba03375263c6cac6a312dd457cf460107365ae444e96b1324ebee7648854e96e166382d332940e41123848843d40c66bd017a931813
theorem b529:Impossible (0x10000000000040800100000000001000000000000,0x111001111139141010101010100000000000000):=k 9 7 10 0x29a475532d930791a30284f8020e72a67ab764c1e468c5205c160f97a9930c8170b0a25bd663b5d583989023e2b57ac09aa67377d2896db706537cf20099b38658a916675b2628750ce95594cba8a095ae0dc6a3
theorem b530:Impossible (0x10000000000140800100000001000000000000000,0x101000101039141010101010101000000000000):=k 9 4 6 0xb5025004936ed68433ec99c49ab
theorem b531:Impossible (0x10000001000040800100000001000000000000000,0x101000101139141010101010101000000000000):=k 9 5 7 0x6299f56e2f9ea990d4e6a385a1ea486a051813
theorem b532:Impossible (0x10000000000040800100000001000000000000000,0x101001101139141010101010101000000000000):=k 9 6 11 0x9ad35476be5d4dc54e644c668714397a910a009c2a812ed43941461709b7cc12a704bd64b81c69cc138ae760a372f194dd2051b812d469d4304f0f9d4604d0b
theorem b533:Impossible (0x10000000000140800100000000400000000000000,0x101000101039141010101011101000000000000):=k 9 4 6 0x3158ec409a75a3026813aa8453
theorem b534:Impossible (0x10000000000040800100000000400000000000000,0x101000101139141010101011101000000000000):=k 9 6 11 0x16aa10feabae8cd1a451ab858a217d584f14cfa951d004b9cea2885b51ed31e74aeaef992d030494ac0d5f55536dba9804b14dab0546388a756e5e2a5295645346013
theorem b535:Impossible (0x10000000000040800100040000000000000000000,0x101000101039141010101011501000000000000):=k 9 6 10 0xb6d9719a9c2cfb938dbd7a33c5a5c0a3c526dd5ba7a90829820bc4c160a1c1369a67a49d78aa354b97566cc66a9cc04da004094eeeac1cb1251b4d31a17e9aa72d8a397d5cb3
theorem b536:Impossible (0x10000000000040800100010000000000000000000,0x101000101039141010141011501000000000000):=k 9 6 11 0x2689097e9239f52b2dbaf142e4c3688d4bcb054020db8923308a344bd986d52dabd5a8cf629053
theorem b537:Impossible (0x10000000000040800100000004000000000000000,0x101000101039141010151011501000000000000):=k 9 6 10 0x4a9ddca11004f1c665912d520b8049478b4c70b1009b4d020963287ecc102e211e7a6d723010f5ce436b0d26a1f2c11a8f6982d1a0514b
theorem b538:Impossible (0x10000000000040800100000000000000000000000,0x101000101039141010151015501000000000000):=k 9 5 9 0x5b54da0963126981a7adc70989756f4d3469b4a572ea92cdaa659c535251f27a829a33
theorem b539:Impossible (0x1000000100010040800100000010000000000000000,0x10101000101039141010101000000000000000000):=k 9 6 11 0x62e2a51f32515f3e39ce4d9b2dc2e0b750a077f4d547726de5e15168e9c091619150ff46f9287a7a64be7f8c4b25f20278a863e26e98c0d59bcd7a5b24b79af40395017c3
theorem b540:Impossible (0x1000000000010040800100000010000000000000000,0x10101100101039141010101000000000000000000):=k 9 6 11 0x32f92b8caa1d9bd164ca40732da1def36cbaa64c3bb2d323d7fcc7bb041274c17a2c09c3cbd55a92d5326edfe6bd3562989ed5bd6b3a9b5c8cd51e9c1d9fa5e98039e289706af0b
theorem b541:Impossible (0x1000000100000440800100000010000000000000000,0x10101000111039141010101000000000000000000):=k 9 6 13 0x4a508d3bf8959e2509b125375646200ca193aadfdcf024e8416ca940722b2fd414af1205d2a5e045664483d4a0c6dea547abe73b476a5624a5dfd2299f0a56241a6c3
theorem b542:Impossible (0x1000000100000040800100000010000000000000000,0x10101000111439141010101000000000000000000):=k 9 6 11 0x1d784278356ebdc3a755af0bd647032cb6f148c4817a3c5f0430e789526a6478902f850d97c15256a01c9170709b23e0234cf16aaf47ac8013
theorem b543:Impossible (0x1000010000000040800100000010000000000000000,0x10101100111039141010101000000000000000000):=k 9 6 10 0x2a6d050244340b86caa592d0122522c122465a9396cbaa24e7d4d3ae1da6d954b226092232d724a51eb3d49130ee425c30b
theorem b544:Impossible (0x1000000000000040800100000010000000000000000,0x10111100111039141010101000000000000000000):=k 9 6 11 0x3565ae57da3265030b07894be01cd53c04fc4ca24437a027935d9fede522826a9c2e860ba2c917cf24658ed9231a65db1692ba0a3
theorem b545:Impossible (0x10000000000000000140800100000010000000000000000,0x1010101000101039141010101000000000000000000):=k 9 5 8 0x3af8e044726cd97cf6c331a67b5397911e5c30c76bc716f6a9cdab
theorem b546:Impossible (0x10000000000001000040800100000010000000000000000,0x1010101000101139141010101000000000000000000):=k 9 7 11 0x9949aec0e24d3188e9205c574073a4d0cc193450e27358ec427221b2f70a965dae7938616d9d660912e0e5b4de044dab14911832f24635d9e3223274e4462fb266cf6844c882fd0c42313b3d6216a3
theorem b547:Impossible (0x10000000010000040040800100000010000000000000000,0x1010101001101139141010101000000000000000000):=k 9 5 10 0x21244421533dcf250242e418ee64348283140a9daf9e443acd4144196630b
theorem b548:Impossible (0x10000000010000000040800100000010000000000000000,0x1010101001141139141010101000000000000000000):=k 9 6 13 0xa8148bdae5bae16e9a080e968a907d1a1c9184d2a54c150c0b42db2f5dc93844e129c4593c0b622212538e56351b24fb80d222736489663
theorem b549:Impossible (0x10000000000000000440800100000010000000000000000,0x1010111001101139141010101000000000000000000):=k 9 7 13 0x1a34521cff81356a810456063bedce6d6cba167b09be72054426290e4814f9c89f021d4ca6c53ce404f8229a44312921a7331abcf3813e1e5820d7ea3d53bcb8685f372c726084256bd668a8aade4bc640c3b3
theorem b550:Impossible (0x10000000000000000040800100000010000000000000000,0x1010111001101539141010101000000000000000000):=k 9 6 10 0x9909b07e1e59ed2a55e004f408d26c1fc703267b68700a6d95248f05421c274e1dc06b96b28e4302d934579027c3cf76638a43024e663
theorem b551:Impossible (0x140800100000010000000000000000,0x10001010101000101039141010101000000000000000000):=k 9 6 10 0xbc8801a34dd4479e09c3e6987301a674e6d930ecdb2ec30d91a70cc1387e8da5a7dce44b8b31b568c502d62c136f4a2598cf6d140c2deb
theorem b552:Impossible (0x10044800100000010000000000000000,0x10001010101000101139141010101000000000000000000):=k 9 5 8 0x15b6cd1b6cd3a9aa6cb765d25d417a9b9745aaf131c41964b5839f03
theorem b553:Impossible (0x410040800100000010000000000000000,0x1000101010100010113d141010101000000000000000000):=k 9 5 9 0x18a1dc068d3d9a935dc5a431b9a1b33da391a796d5c3a4bb1a84b
theorem b554:Impossible (0x100010040800100000010000000000000000,0x1000101010100050113d141010101000000000000000000):=k 9 6 7 0x84f8f2eeb096ac281cfd7268139da64e59edeeebc4ad464ac79202e1e34467bad9116004b
theorem b555:Impossible (0x10040800100000010000000000000000,0x1000101010110050113d141010101000000000000000000):=k 9 7 11 0x5b54353d071b6a00045140b60f2301b15ccb3dac7c51edaa48f79df6c869b3559606644a8e6242af4ca2514e8a09fcd21c1af7a1edda6de6d73562b89ed592c935191d992c9c94cb2272e12f5eb3
theorem b556:Impossible (0x1000440800100000010000000000000000,0x10001010101000111139141010101000000000000000000):=k 9 5 7 0x1d369fd4eb3e533c76a562452de6b5271e8c60bd7e479e3ee6b10b
theorem b557:Impossible (0x1000040800100000010000000000000000,0x10001010101000111539141010101000000000000000000):=k 9 7 12 0x425e80be3e5e7044616f41cc13e7bd55369a135395421d4de109508623cbbdb543278a2404a0f598d53c107731c2e1254ccf7489e944378655e274699c2c1fa60baa459aa70b6531d0dab
theorem b558:Impossible (0x100000440800100000010000000000000000,0x10001010101001111139141010101000000000000000000):=k 9 6 10 0xe520c40dde4ee75da907632b573b5cb2a60973dd89c027592e1b2deaf0c31f73b2e873c9fcbdabc1e4922c5bb3abef517941cbf18225cc941eb
theorem b559:Impossible (0x100000040800100000010000000000000000,0x10001010101001111539141010101000000000000000000):=k 9 6 10 0x2af8e1eabcfd4ce64db335ed70f0e6970c2184dadb65a186302c26bb029ded2a6136448c6e9c067e1b560b5d8a90db4331811eb
theorem b560:Impossible (0x40040800100000010000000000000000,0x10001010101101111139141010101000000000000000000):=k 9 5 9 0x12b2a657db064f14434cbb4daa990b30cc25432d4b0533f0b7c877622009dfdc32663
theorem b561:Impossible (0x40800100000010000000000000000,0x10001010101101151139141010101000000000000000000):=k 9 6 11 0x1a98d6232e821c1275826d3fe452aa66340b0b1512424e6896ab83a1bd7ca040932ee58de989472a59203cd8264ea8284ad922c12d3285c48c30663
theorem b562:Impossible (0x1000000000000140800100000000100000000000000,0x10101000101039141010101010000000000000000):=k 9 5 7 0x1e93daf475e4dd5766399adf2f5f57d9f51a2964404db343
theorem b563:Impossible (0x1000000100010040800100000000100000000000000,0x10101000101139141010101010000000000000000):=k 9 7 11 0x1aa2ca53166459414422472b8c8debab354aa54257c097c7258647275cad3251e061c65e8325451fad51de04119177943911df4016265405fa44ff4bd395a95810c6cd753c7a3
theorem b564:Impossible (0x1000040000010040800100000000100000000000000,0x10101100101139141010101010000000000000000):=k 9 5 7 0xcb740e48b32e4a478168ba7aa0bd391aa67b8a441002fe7e3
theorem b565:Impossible (0x1000000000010044800100000000100000000000000,0x10141100101139141010101010000000000000000):=k 9 4 6 0x15383835fcbc704c9e3767e9f3873
theorem b566:Impossible (0x1000000000010040800100000000100000000000000,0x1014110010113d141010101010000000000000000):=k 9 7 12 0x21220eed4097ac1215c126cc48f6b2b57ea1cdea79ea70b6135ebf9ef3a9be49522020e75cd57678af59ed7abcdea70b6eb203bbd7f3827a35d48a86e9f9af491896d78252fc0f47ad95d9eb3
theorem b567:Impossible (0x1000000001000040800100000000100000000000000,0x10101000111139141010101010000000000000000):=k 9 6 12 0x5255831381ab1545aa070cbc0e9816364d51d9a382d148682a53c32834bd86c3397438e282465d26cb225192bd21ea4e962410159fa54fd191013
theorem b568:Impossible (0x1000000100000040c00100000000100000000000000,0x10101001111139141010101010000000000000000):=k 9 4 5 0x2678f8c05662b214b478c1c8b
theorem b569:Impossible (0x1000000100000040800100000000100000000000000,0x10101001111139541010101010000000000000000):=k 9 6 10 0x74aa74780eb83e7d2ca7595783d65875a30e70e2f539a854ad86c2d930541915960a80cbc503e66b91a0d9304090695c394c150f658299705a8c5408978743
theorem b570:Impossible (0x1000000000000040800100000000100000000000000,0x10101101111139141010101010000000000000000):=k 9 6 14 0x9022abdec9d658aad46eb68471c050d874a53c0e6093a9e70e144b85025d66a4e5b2b29d012d364a7404d66ca0452d26cd644f15c9e889c30b
theorem b571:Impossible (0x1000000000000140800100000000000000000000000,0x10101000101039141010101010100000000000000):=k 9 6 10 0x214d743b20b05baddb6b93d4d7eaa5813e4cd6150db3ac6ceb1d9bd5e6090e44c5e2aa18a23289eb9afab
theorem b572:Impossible (0x1000000000010040c00100000000000000000000000,0x10101000101139141010101010100000000000000):=k 9 5 8 0x1edf2d6f19d60e7c01fd50645e5cd6cbe4a354e87567a0890b
theorem b573:Impossible (0x1000000000050040800100000000000000000000000,0x10101000101139541010101010100000000000000):=k 9 5 9 0x3da7b7599ed6ac2fd5d488c9cd78b923880efc5366eb458655b9138d0b
theorem b574:Impossible (0x1000000000010040800100000000000000000000000,0x10101000141139541010101010100000000000000):=k 9 6 8 0x7b7580e1734d98e3842c8690dbe70549a2f0749bef499a82e9345a57e9a2761edc2f768a68b14c1685bae82ca3321b45cd7e3
theorem b575:Impossible (0x1000000001000040800100000000000000000000000,0x10101000111139141010101010100000000000000):=k 9 6 9 0x1528cd043439bb016c33651221a2733ca6a0e0b5180d22f4b970de6a9c2e87aae505f5759a1013
theorem b576:Impossible (0x1000000100000040800100000000000000000000000,0x10101001111139141010101010100000000000000):=k 9 7 11 0x3af054b9706ad57c702ac1a039eed4e42b964b64f2273f0d136ee04bfc91e47035c8ac4016405cad23833474354fb24a7eb29646504d59c16a36581e7b27cf22068f7327f0f50c0d598e60e45813
theorem b577:Impossible (0x1000000000000040800100000000000000000000000,0x10101101111139141010101010100000000000000):=k 9 5 6 0xc4e019aa712c1384a4e5eacd291170260964cf37cb2409913727ce17c3
theorem b578:Impossible (0x410040800100000000000000000000000,0x1010101000101039141010101010000000000000000):=k 9 5 7 0x143dd439d6d157e10dd9be78f2bdc8169b54b81a6d5aa40941eb
theorem b579:Impossible (0x10044800100000000000000000000000,0x1010101000501039141010101010000000000000000):=k 9 5 8 0x310490c09cf84a16ea1cfd60080a10767a3580960bda043472dd4870dab
theorem b580:Impossible (0x100010040800100000000000000000000000,0x101010100050103d141010101010000000000000000):=k 9 6 9 0x2df2eeaf96ac39ea9920a5328a6a30cc139fab8371c654350170e168b53c4c544513f0cb29b6445a012c95ea4f09bdc7e3d3d3d49160543
theorem b581:Impossible (0x10040800100000000000000000000000,0x101010110050103d141010101010000000000000000):=k 9 6 13 0x4df2706bc12f584d727654d76071ab54d07ac55cf767e439bd3136d22e2a85f6f79e8de0d7bd2a91193b304c9e28c9cbae41384fcd2027f928356097ad96b1e41d9eb3
theorem b582:Impossible (0x1000440800100000000000000000000000,0x1010101000111039141010101010000000000000000):=k 9 6 10 0x25b80328444c462d679e53b505abc09a0a94b4ae16107a774ca9249ab32dd2441350b69bcad598ecb
theorem b583:Impossible (0x1000040800100000000000000000000000,0x1010101000111439141010101010000000000000000):=k 9 6 10 0x14e0c56af46864860d162a99ae00e705b2d4e3a6c68c064dd6d9e55a1b2e712c1b578a24f598d96bbd5038e4f4a9e0d5813
theorem b584:Impossible (0x10000040040800100000000000000000000000,0x1010101001111039141010101010000000000000000):=k 9 5 9 0x2f3650a55b6db24c98626a36dbaa6cc09a27ea28496ae3128a50e54af025510b140eb
theorem b585:Impossible (0x10000400040800100000000000000000000000,0x1010101001151039141010101010000000000000000):=k 9 6 12 0x12a31293e684a4a8c5f4a5058f3252a73c31e69b33a524ac52d92ace9430e55ef0628d2a784e7070f82ceb070bd5a7da6b8e184e9c9b143f5cd37c8b35212d468929013
theorem b586:Impossible (0x10000000040800100000000000000000000000,0x1010101001551039141010101010000000000000000):=k 9 7 11 0x24deee54f49d4a813a01cc1209026f5a4d20a4dd681280735500177ae07e96c9150cabb244c4f781302fd27541f38311b477aec78ad36cb32d4a574395e9880bc48f0532d894ac6a3
theorem b587:Impossible (0x40000040800100000000000000000000000,0x1010111001111039141010101010000000000000000):=k 9 4 5 0x24d068f5051b4d763d00863
theorem b588:Impossible (0x440800100000000000000000000000,0x1010111041111039141010101010000000000000000):=k 9 6 10 0x152e07275c30c50b5c4dd6d1074807370a240ae13b9d6a911be4329cd07d9d61dee218254229ef3756243a94395e1b2cca69aaa64c6a49ce0b
theorem b589:Impossible (0x40800100000000000000000000000,0x1010111041111439141010101010000000000000000):=k 9 5 8 0x7a7d439da6cb43009aad0c13c324a73f6a4dd1dcfc1933184d1498c0b
theorem b590:Impossible (0x50800805000000000000000000000,0x1029141110000000000000000000000):=k 9 6 8 0x44956819b235392418544b5068c6b44816e906eea35f5691ad4a7cbd417e91ad93eeb56623
theorem b591:Impossible (0x50800881000000000000000000000,0x1029141114000000000000000000000):=k 9 5 8 0x112540343e7aa47b786417cf23518283116e8c6b
theorem b592:Impossible (0x50800801200000000000000000000,0x1029141194000000000000000000000):=k 9 6 10 0x795da75aaa128b0ca242b552a22659b655a4370cd1615a5aaa822e8a51cb366f9948dfa40346729b3994a46b0bd3685230d8032661903dc8232b
theorem b593:Impossible (0x50800801000000000000000000000,0x1029141194200000000000000000000):=k 9 7 11 0x1123dee9eb63462b40f25ba6464a55caedf9563102f520792d2fc3475b58f345a379d70d16a8d3c88af1a0d2def8d168f303b10ab4ba2d165325b32d2350963c48a3d1f2ad29c0a462b46fead21192888aeeb
theorem b594:Impossible (0x100050800041000000000000000000000,0x1029141910000000000000000000000):=k 9 6 9 0x6944957597481c6b3c8de238abadf2f93668ccc85619867ea6dc9894d879934c1346416434156bf0743583
theorem b595:Impossible (0x50800041000000000000000000000,0x101029141910000000000000000000000):=k 9 6 10 0x12c1e4a158a569a9e129ae580de0cf083469e04b3678b142026aed518d64cd12c1d203f4e02ae2919baa27d27588f8b2b
theorem b596:Impossible (0x50800405000000000000000000000,0x1029141950000000000000000000000):=k 9 5 7 0x25de2de835d3c31a6964be3bcd2816a106cb4568892c0bab
theorem b597:Impossible (0x4050800401000000000000000000000,0x1029141954000000000000000000000):=k 9 5 11 0xa7c1d2066697113256af05bc791d2b97c5759cd064fa34ad549bab7d183
theorem b598:Impossible (0x50800401100000000000000000000,0x5029141954000000000000000000000):=k 9 6 11 0x2207d0df1f4c40590170a6dd2f477956709e02ceebf565fa6ca2cd17c20d1a568d92205f10130da8ab3d183
theorem b599:Impossible (0x50800401000100000000000000000,0x5029141954100000000000000000000):=k 9 6 9 0xf590937c75719e1ba7b2148e177a679d1a56ab66956cd41341a15dd6eb37c128bdace6e6de5b04e6858959cde48720b8b12bf1ea43804fcb
theorem b600:Impossible (0x50800401000000000000000000000,0x5029141954100100000000000000000):=k 9 6 9 0x1b90a59adc1ec144dbf575eaf952fba41c1344efea4137ae50f04c28368175e1b6e906e59b3
theorem b601:Impossible (0x50802005000000000000000000000,0x1029141d50000000000000000000000):=k 9 5 8 0x75ca751bd36e96c5f241419c321ac32be5eaccbe4e9f2bd5c8c96b0d3e2b
theorem b602:Impossible (0x50802001000100000000000000000,0x1029141d54000000000000000000000):=k 9 5 8 0x2140617da10d5a6434d9ab468158cd36e8c5a6c324ad089459ad6afe40c9c89813
theorem b603:Impossible (0x4050802001000000000000000000000,0x1029141d54000100000000000000000):=k 9 5 10 0x2f287060a5e88762bca1d8919a5688321507d505ea7aa8b95c1c214c3
theorem b604:Impossible (0x50802001000004000000000000000,0x5029141d54000100000000000000000):=k 9 6 11 0x65f3c920189c7045886f0675417a9ea61e0daf12b443831e91eadcb0582a27afe9dbd40f3728582d39529ae1060ce1913
theorem b605:Impossible (0x50802001004000000000000000000,0x5029141d54000104000000000000000):=k 9 6 9 0x21d5b0459410cc5372b68b292b50454331edba62b2bef3f487749a0386a1c0b355c2e836cb0804c36b14548c1c2d172b1505c135502c22aa5704c02b
theorem b606:Impossible (0x50802001000000000000000000000,0x5029141d54004104000000000000000):=k 9 5 6 0x3ad0ac48f24f7a413edacb04d1215b0d6638f6b
theorem b607:Impossible (0x50a00081000000000000000000000,0x1029143d50000000000000000000000):=k 9 5 9 0x51af46235f8adda62166a361499ab3bc99056d368b6b9c2d9d79b117119f4d5165c4c3
theorem b608:Impossible (0x50800081000000000000000000000,0x1029343d50000000000000000000000):=k 9 6 11 0x313eba349ac30535ba3118ada5d07612b746c59aa925580dfb5ca5c764434983df428c56e5290460344188b459d2800640466a344ec332d1682d938da5ad16f56334dba3328ebf123
theorem b609:Impossible (0x50800201100000000000000000000,0x1029143dd0000000000000000000000):=k 9 5 8 0x2aa56fd1828df0ccd3a0083699eba1a61856798631ecb656003
theorem b610:Impossible (0x50800205000000000000000000000,0x1029143dd0100000000000000000000):=k 9 5 7 0x5a72fe4a8fa9968f15bde58665f2b0ebf9217e97238a
theorem b611:Impossible (0x50800201000100000000000000000,0x1029143dd4100000000000000000000):=k 9 6 13 0x1268d0e6ab146f130ccb3cd931d2af2c733f2902c88b813a229b65c391b2e504947b2dd7b9938d186038a
theorem b612:Impossible (0x50800201000000000000000000000,0x1029143dd4100100000000000000000):=k 9 6 10 0x468f0533e2a19c1053e5c72816570af6ba50105c195c056d704f13747961e560af40a0705dbccb1aca699f140ccf2c7e0759b3
theorem b613:Impossible (0x50880001000000000000000000000,0x1029143fd0000000000000000000000):=k 9 6 9 0x1146e4c05b25a1da830532c1499897c902412530bca100b9e618c3267291256508c332ccfa840201833
theorem b614:Impossible (0x50800001000000000000000000000,0x10291c3fd0000000000000000000000):=k 9 6 10 0x3d27447bcc11d3032f45948d5200e174b092a021499e8ed27504011989374f5e838fe52ca33d0c2cb862acf6238c4b
theorem b615:Impossible (0x10000440800801000000000000000000000,0x1039141110000000000000000000000):=k 9 7 14 0x14b1f2405cae4e37c679daeb9f2769ab45aa353171a56084563eabc68df3424b8abae1224c395a6e9ea760b5cfc61902c6859bbd8577dad2998d5af3bcd92d6133f50a78350b44f50139699926077ed603e544dd75af181113
theorem b616:Impossible (0x10008040800801000000000000000000000,0x1439141110000000000000000000000):=k 9 6 12 0x12d24b5110ab889294c0c92740cc6b4cd0f956893256cf28180344c09242e095a80ccd76b5113a9caa106facf53d4d0da879ca973f38cf850dca6180cab
theorem b617:Impossible (0x10000040800a01000000000000000000000,0x9439141110000000000000000000000):=k 9 6 9 0x12913c726c61d14a6eb36dde15aa42929e8dd26bb52cfa854dba5335220cde1c331ad9468cb737564618364bb19e7ab01b2a265ee7183961d8fa8eb
theorem b618:Impossible (0x10000040804801000000000000000000000,0x9439141310000000000000000000000):=k 9 6 14 0x8b47bb14a588bcd46d1f7545d0317dc8d42d1bd89a6d62f43427648192da2a3c1d998e6cec48ae5283a8d6a1712e53c2c65516559ad62e6bd52dcab61caddfc0d72ba98603
theorem b619:Impossible (0x10000040880801000000000000000000000,0x9439145310000000000000000000000):=k 9 7 12 0xacb1d7bd9caf5aecd9f6879a2af346490615006125c2336ebf26a879b0c268f7067a96a46ed5c16a160b5cbda249134269b6ef40b943f6909aa589e8e06eb74919b5cb03ab6929a2dd68b479d278ed58022153
theorem b620:Impossible (0x10100040800801000000000000000000000,0x94391c5310000000000000000000000):=k 9 6 10 0x3a49249e3a29132a78324ad49691ae0197f41883482ffccd62b2555c3d1c2179d1ae7c856965592d66e8483c9628f76a2a67941a5a3459201b295743
theorem b621:Impossible (0x10000040800801000000000000000000000,0x1094391c5310000000000000000000000):=k 9 5 10 0x35a09e18660fe15264f163ea35a558cc921c83d0ea32048f1ab466b5d2c595956e4deb
theorem b622:Impossible (0x10000040804001200000000000000000000,0x1039141910000000000000000000000):=k 9 7 12 0x186c1fe9d1f528d2af9488a3ba51ba4adc94d8c4ed237b12198a54416a5ae74eadd8964cd7a944574aa29496198d64ce66f2619b2c16b9422b34b099a8d754b20b086cc86e91b146d17ca34d4603
theorem b623:Impossible (0x10000040804001004000000000000000000,0x1039141910200000000000000000000):=k 9 5 8 0x29aa352fbacdb2ca2c064a8403d909965cad0109f399a959568bd4ea4703f8e0b
theorem b624:Impossible (0x10008040804001000000000000000000000,0x1039141910204000000000000000000):=k 9 6 9 0x33e92bd8bc4864b9f28666be18658b4192d82508ba455ca6e86b52d52acc6862966313948d64ce56d11948f2a3ccabc4dd425a9d5e9785e66943fc497f962a3e939505ad603
theorem b625:Impossible (0x30000040804001000000000000000000000,0x9039141910204000000000000000000):=k 9 6 11 0x7250ee91afa96b2692933259ad4b4b09aa08867c52d12cd774c5692d2a52e5257a51970c5625d2debfb21c81c235c342dd3155380166c7e3
theorem b626:Impossible (0x10000042804001000000000000000000000,0x20009039141910204000000000000000000):=k 9 7 11 0x2952936b13e2ba9566759d235a85d658bb261b68822ef5da3c4ad76d1729102593325ab435a46be352c558ad82be289d660fe129a2dca121e74a27d8eb295eeb419ad876b63e55058e57c603
theorem b627:Impossible (0x10000040804001000000000000000000000,0x2000903b141910204000000000000000000):=k 9 6 9 0x2c882a5cc15100c76d8c4cb4562e0830ca96ca03c27095e03d62b64f01192569946ba887e98bec6a42cf8f49ab3
theorem b628:Impossible (0x10100140800401000000000000000000000,0x1039145910000000000000000000000):=k 9 4 7 0x10976126f96c9acdb926c5b1a9b24eb
theorem b629:Impossible (0x1000000010000140800401000000000000000000000,0x101039145910000000000000000000000):=k 9 5 9 0x76589d4684412d9f240982043422ebb09935a5411f2c256b2a01603
theorem b630:Impossible (0x10000140800401000000000000000000000,0x1000000000101039145910000000000000000000000):=k 9 7 10 0xf5eabdabc0e795ac5bed6eb08ec5cd7e54abbade0813174b50b759aed6b5329d954c468dbcd7a1b866395e3a80c1ae6b1d8a5fe405578cd73d62d719200485ba9918bfc8d7e6db8700b9af4b
theorem b631:Impossible (0x30000040800401000000000000000000000,0x1139145910000000000000000000000):=k 9 6 12 0x459a24eb7b62d5a7c4d7b5e0d25dabafd4f9a2813266e58c335a656b8a12cd68d0af8ea5e649000590fc81108662bd5ccc1a9d6c003c518ab57e9a236f6b70b97344ebdad0b
theorem b632:Impossible (0x10008040800401000000000000000000000,0x20001139145910000000000000000000000):=k 9 7 10 0x5a559c5657599da42d20ad52934af62eb2545cc33c349ab454d06f90e785a152a2d6d6e58952d656a5823c80cdca8b9119a48592564cc569b114a8ebdbd14825216e48b77e5603
theorem b633:Impossible (0x10000042800401000000000000000000000,0x20009139145910000000000000000000000):=k 9 6 9 0x6a64f025196a7a6a62be2c2872f669a5a8d5a825e1a17594024ba23adf95de74aef43da42b86ef8479db2c133fcbd76e0500f6b
theorem b634:Impossible (0x10000040800401000000000000000000000,0x2000913b145910000000000000000000000):=k 9 7 12 0xa4e9eb9cac48b3c434a099e2492032a114923c570adf0c5654d184ab258ac4220426fa42454d59e654897ca956022832a3355e2908ed317e656b620054c59aa515abe96ca85a65328351a03daf09bd3
theorem b635:Impossible (0x10000040802003000000000000000000000,0x1039145d10000000000000000000000):=k 9 7 13 0x17d253928d4cf6534cf2510ed1689b061a8c364d302f72cca481f25f9c66c0d9ee6e8ccca2331acf3046de86e523311a2d05466a33ce12540f0270812566ac404438f259b760d1869b4869738982e5375b2313a2f4b
theorem b636:Impossible (0x10000040a02001000000000000000000000,0x1039145d12000000000000000000000):=k 9 4 6 0x6ac7357a769610425258aea549e33
theorem b637:Impossible (0x18000042802001000000000000000000000,0x1039345d12000000000000000000000):=k 9 5 6 0x5492b96d405a07a842dd50f3cb53d2d12834919690af6b
theorem b638:Impossible (0x18000040802001000000000000000000000,0x103b345d12000000000000000000000):=k 9 7 10 0x8d125ab51b40b76892a3619a486e910e92d4726acd408f5dad427251e93f9b53826db749abcda886b5e94a35013a9e64d3b5d4f41884d2c798164903f835095cb61ba5b5da789eb2bba3d3
theorem b639:Impossible (0x100000c0802001000000000000000000000,0x8001039345d12000000000000000000000):=k 9 6 10 0x2d8235a35a824d9eff23c56719b0bdd68d508cc819a4c96079b0ed234a07bdd1e9ecd6a35a64cd5eb511981636bd18a912c0f24b
theorem b640:Impossible (0x10000040802001008000000000000000000,0x80010b9345d12000000000000000000000):=k 9 5 9 0x195f96914909ac92410b49acc5ac0b05a3c43e4bf4ced6a7aee6c4f48d703f4cdf63
theorem b641:Impossible (0x10000040802041000000000000000000000,0x80010b9345d12008000000000000000000):=k 9 6 9 0x3506e755b4ef05ab581621569d0336b54a336946c34d9e912e46a331ac9716d83ae56ed289602b29a94f4b
theorem b642:Impossible (0x10000040802001000000000000000000000,0x80010b9345d52008000000000000000000):=k 9 6 8 0x33365b4a1268f00b113b415abaa566964bbdd6f7551b40cd469d69b440ab0c0b4b07947982d5601764d0b
theorem b643:Impossible (0x10000140800081000000000000000000000,0x1039147d10000000000000000000000):=k 9 6 10 0xd61b8f635ca82230e839a2d038e4ea2b52226997a1aea46285884a4759b349b6c7bf8b682bc6284b
theorem b644:Impossible (0x10000042800081000000000000000000000,0x1139147d10000000000000000000000):=k 9 5 10 0x55a6983f5352177912cd287f0fd449c8d690f085a8d86a178daef28dd08f2b
theorem b645:Impossible (0x10000040800081200000000000000000000,0x113b147d10000000000000000000000):=k 9 5 9 0x1290d53d324cc00d68932eba8dca6337c62b533e0d9a168b9588ef2a22b
theorem b646:Impossible (0x10000040800081000000000000000000000,0x113b147d10200000000000000000000):=k 9 7 11 0x256a654b355115a2d106c018ad1bec80f2a95c522af0d54b11b2a8122a62cd12a2280b208ef2a22bcccad13de62b36699804b158d13312d26acd15e8c783735b95e12b955a2a669da81a2be5cb9b2c99432f324cd4a56ad3d311a33
theorem b647:Impossible (0x10000040800203000000000000000000000,0x1039147d90000000000000000000000):=k 9 6 13 0x2ed65632eb524472c65d328991a42f1691d72acfc7946cfb6d10d1725bf94d92ea88868aacfc79b68f1a653ca4664b47ae6898057b93664cc16ea5234e2013e9b84e2e6ca2f4b
theorem b648:Impossible (0x10000040a00201000000000000000000000,0x1039147d92000000000000000000000):=k 9 2 3 0x65b258c
theorem b649:Impossible (0x100000c0800201000000000000000000000,0x1039347d92000000000000000000000):=k 9 7 11 0x12a4d0aceb66c168b5561e6ad78cd479ab305b6caa83c66c2f3a48deb5d2728983ccd69306f52126c7a4d860b76f425ee4340bf9ca98cd5acd785d37c8d71c696079bd3b49b0492689056f36ced40412b2e0ad3ea6ccd6a1fe252d4c4b4a7a3
theorem b650:Impossible (0x10000040800201100000000000000000000,0x10b9347d92000000000000000000000):=k 9 4 8 0x2e556f843d6ad894c96cbc1aa0d895c6b
theorem b651:Impossible (0x10000040800201000000000000000000000,0x10b9347d92100000000000000000000):=k 9 7 10 0x25c5a04f16d11b347ea27e9017f5ea0624dbad2f46a953c8d026a3646896b9d2f46b58578b729d6c69e6a258cd123ac6604d528c51fa6e9726cc4976e968c1ad46a102a08f28ce4685fa5e8d4b
theorem b652:Impossible (0x10000040a00041000000000000000000000,0x1039147f90000000000000000000000):=k 9 4 4 0x116aa589c5da49824a3
theorem b653:Impossible (0x10000040880043000000000000000000000,0x1039347f90000000000000000000000):=k 9 3 4 0x536e0ba5c8d96233
theorem b654:Impossible (0x10000040880041000000000000000000000,0x1039347f92000000000000000000000):=k 9 6 10 0x86a1086dd712566a2b638b6268d727de08bb50fda366eb5284ce169b15bdd12a5312d18a34890dc669b1299d696c354e1719b625992937d2026a350ba8dd2cb90ced25c3ad36ab713d1905833
theorem b655:Impossible (0x10000040800041000000000000000000000,0x10393c7f90000000000000000000000):=k 9 4 6 0x228b1e4b6f32dd42f8201a3
theorem b656:Impossible (0x10000040820001000000000000000000000,0x1039147fd0000000000000000000000):=k 9 7 10 0x7a6ca94cbb4d90100d11add40e75ca7882f3a027ca0781dd409f2ad62d36fa4ca8cc064c1ad26aed267f903c0689408e9615e8c49d286d63a32cf32d76d9fa314b1315a95c6b74e8ea82c4b
theorem b657:Impossible (0x10000040800001000000000000000000000,0x1039167fd0000000000000000000000):=k 9 5 9 0x152434d82544e080479a40cb49a936199ad964cc9369362318b24a37c6213459233f81603
theorem b658:Impossible (0x100440800081000000000000000000000,0x10001039141110000000000000000000000):=k 9 6 13 0x1a4d394fc0e478499175b619264153d37cd938814aba814a9f81a3660c46227aa584cfcb1c990788a6479a172a3dfc7a394f518f5e69e28a9208b
theorem b659:Impossible (0x100440800001200000000000000000000,0x10001039141190000000000000000000000):=k 9 6 11 0x114cf2612d8ad4f21a67d90294801e49988cf26a446ae075fa95790c4df20322c668a559c14365b250313e49b00614d146bb146539f09572eb39496750c83ccab
theorem b660:Impossible (0x100440800001010000000000000000000,0x10001039141190200000000000000000000):=k 9 5 7 0x4354685627f516f0cd659005c42c2992d2a59741154344c5657acd0d4b
theorem b661:Impossible (0x100440800001000800000000000000000,0x10001039141190210000000000000000000):=k 9 5 9 0x2648497e64f21a3579406b4232a78f11a2214d0dcb15af487460b64ba38f3
theorem b662:Impossible (0x100440800001000000000000000000000,0x10001039141190210800000000000000000):=k 9 6 9 0x3523e94462922a1e234440c7c8d030ab4c8ad15bb4c79ccda144c3341c62b549299f3e1ca9700f8d0718e6484f639520ddc0ee056a53e1a288537c88c183ce8b
theorem b663:Impossible (0x110040820001000000000000000000000,0x10001439141110000000000000000000000):=k 9 7 11 0x132e4c3953a90aa92a4b95f3bac7279f242c06e310a6b1cb975cd76c161e15e18bb70f9a3ace6cd62e166ce55ebd264b02a1cabd7615364b020adabf5fcc97cb15a07ccdf8b4d9855062d84abd4901603
theorem b664:Impossible (0x110040800081000000000000000000000,0x10001439161110000000000000000000000):=k 9 6 14 0x116079d469d4adc23613159fe5888eb520a86bbd5a748cfcbf5623230d332b237a6398bc8e201019531983e254ab958035e8c54a9208b
theorem b665:Impossible (0x110040800001200000000000000000000,0x10001439161190000000000000000000000):=k 9 4 8 0x7a42fc26109d142f208b0a465cb186dcab
theorem b666:Impossible (0x110040800001000000000000000000000,0x10001439161190200000000000000000000):=k 9 6 10 0xd3aa0543852bc280340a874b70fa00ca5a237a705be44e4b46801d55117895394074344abc66f9f480c4e0e811152a030a72945cbaa22e94438ec89ec7f92e3100e87e3
theorem b667:Impossible (0x10000100040800881000000000000000000000,0x10011439141110000000000000000000000):=k 9 4 6 0x159155292a91638c996993cc0c6b
theorem b668:Impossible (0x10000100040800081000000000000000000000,0x10011439141910000000000000000000000):=k 9 6 10 0xd2696183878648f60eb0615093492a635bd355a5404e160c15061555583ad121a47c2fd28c52c6bf2db2e146b84a669bbdc1700592870c5cd905839019d7a3
theorem b669:Impossible (0x10000100040800001200000000000000000000,0x10011439141190000000000000000000000):=k 9 6 10 0x5a4eb13a51a443bed215957638406129252d2a7911d68b074ad583a515ec578f3ce082b1ad932906e4415b2418220b861970e14302b8851b44b1049443e91d157a3
theorem b670:Impossible (0x10000100042820001000000000000000000000,0x10011439141190200000000000000000000):=k 9 6 12 0xa35c0354aef85b65b20c366e20b61a2ce51251004d68487d206433959a4243ca8d7f962c2e872b4588211200ceb
theorem b671:Impossible (0x10000100040820001000000000000000000000,0x1001143b141190200000000000000000000):=k 9 7 10 0x395b30bd3fcc96437cd522b1e6bbf3de924559e58ff4a9f842cf2d334ac5bd31ceed7ef02cf7d4a9af462e4b1ae94cbd53154d625ad92948679747db27a7f9a3fd4d4e3b344ad76525996d90063602164492e562c0b
theorem b672:Impossible (0x10000100040800001000800000000000000000,0x10011439161190200000000000000000000):=k 9 6 8 0xa51bc4032b55d1f1d18aeaa17a18d63cd56d1f4faa65e307b21af86296a28dd3a0e8fab071adcb
theorem b673:Impossible (0x10000100040800001010000000000000000000,0x10011439161190200800000000000000000):=k 9 6 11 0x29138e58b4e14c528c3bcaba4e9c0a86c91bc068168a1b9619e52bcf20ccf25788064b3803586746d96cf9605250e8e863cf1c6874a0de86a03acabc4ab12a596795206635bd3
theorem b674:Impossible (0x10000100040800001000000000000000000000,0x10011439161190210800000000000000000):=k 9 6 8 0x2248fab031bc06bd088cb0ce642b952530c9d6ab687a30ca9420c2be1986468eb64b573aa19f3
theorem b675:Impossible (0x180040800401000000000000000000000,0x10010011439141110000000000000000000000):=k 9 6 12 0x96cac570c53977994e1f341565bbc8d2e36e545a2d53963147ce53719d945f8f92b7c955228f3729ae520c5e3399a6ba55e991633070a2cd32d7669cc2ff2c504c294a0b
theorem b676:Impossible (0x280100040800401000000000000000000000,0x10010091439141110000000000000000000000):=k 9 5 7 0x1fb755cba927314e31a9c24689c6a553d58af3e38b93c2f56f2c5a31ac06a9e44c475b73
theorem b677:Impossible (0x200100040800401000000000000000000000,0x10090091439141110000000000000000000000):=k 9 7 12 0x72ae789799512d4a66082af4855539365b846fa7ddc6291a45b737a1568d6b453a95b8f15d705450808a35df97f9c56b2a7a699b2eb9266c4b941e8f03a696ee34db2a475f9e9c72c6643
theorem b678:Impossible (0x800000100040800401000000000000000000000,0x10210091439141110000000000000000000000):=k 9 6 9 0x12a541cdd396997aeb35785462d18ac511783e532e521d570da6b979691d11df32ba3005555e33
theorem b679:Impossible (0x100040800403000000000000000000000,0x810210091439141110000000000000000000000):=k 9 6 11 0x12b25eac4b5fe642d490976511c53155749aa7e3149196b9d26535dfaf05672ab7e335cc9643
theorem b680:Impossible (0x100040800401040000000000000000000,0x810210091439141112000000000000000000000):=k 9 6 8 0x1197cb17499232d3235f28e8872adcaaf9654cbe8e128443a4c8628aaaedf7491af94aa8475df3
theorem b681:Impossible (0x100040800401000000000000000000000,0x810210091439141112040000000000000000000):=k 9 7 10 0x15940b7e9c52ac229232c06b50b2c554f55b9d5603654c9a3c64910f1f56292d1cabf248cb84b1631f9244355baac554f54c9b9d57ca63648cb85ebc962d7e6e44359a84a58932c8a4395577ceeb
theorem b682:Impossible (0x400000100040800001010000000000000000000,0x10010011439141510000000000000000000000):=k 9 6 10 0x45c6fcb54062d1d551578b6aabbdb2e9136c0562aae7243018d6d90a2da198276ce10ae22eb99a15f0f71cab01acc8531003d1cacdf885784a563
theorem b683:Impossible (0x400000100040800001000010000000000000000,0x10010011439141510010000000000000000000):=k 9 6 10 0x18b780ac6607aa5753fb62d635ce428cb5b2b58cf078a5590f1220cf84e30e1649161a57838196697c88d8e54abe4f45522f0619c6763
theorem b684:Impossible (0x400000100040800001400000000000000000000,0x10010011439141510010010000000000000000):=k 9 5 8 0xc866e36cb458c6e61996669bac32a5e31c18e719d8f1528f3838156e3
theorem b685:Impossible (0x400000100040800001000000000000000000000,0x10010011439141510410010000000000000000):=k 9 6 13 0x133030f458cb4dd7aa0b8583348468a57a70513e005ba22ccbb49578b6dfc682d10e6c16e60384e30437ad5106e7758d7aa54e57545831963
theorem b686:Impossible (0x400000000100040800001400000000000000000000,0x410010011439141510000000000000000000000):=k 9 6 12 0x1d58bc764866437d8c52909a20ddd295a22382f1301861dd3604755d640086157916bb6152801b9a2946ee3db651670ba4940afd367f5ba4039acab
theorem b687:Impossible (0x180040800001400000000000000000000,0x400410010011439141510000000000000000000000):=k 9 5 7 0x2e05224c1f831855e2df266327c6237562dccdfe43cc8b
theorem b688:Impossible (0x100040800001400000000000000000000,0x400410010091439141510000000000000000000000):=k 9 7 10 0x24d4eb679f34cb71844f560e79224ae01c15755924c9394af3e696b9c882a24c1cc82422eabd18652aaf62654a7740359857ab089c6d3515e991332e923c5a7e79f195a226292218d6201dd4d643
theorem b689:Impossible (0x400000000100040800001010000000000000000000,0x410010011439141510400000000000000000000):=k 9 6 11 0x65b0ab5e2d9e2de44c538515243c6cd565b70f61a15b85ad39c3143dd6b9237837c185f97ab5c6215c539733714a99429973e532b18cae6d9cae6b
theorem b690:Impossible (0x180040800001010000000000000000000,0x400410010011439141510400000000000000000000):=k 9 5 7 0x67d42b88966335c615965b44516034b264d88cb
theorem b691:Impossible (0x100040800001010000000000000000000,0x400410010091439141510400000000000000000000):=k 9 6 10 0xd95c8576c01a44c56ab44c0c3a53b2445ac86378cd70b7d51570f9e8941c34503cd7199a0af85c384e30ca5057a36cb814a1fc39a2218d1affcf2ccb
theorem b692:Impossible (0x100040800001000000000000000000000,0x410010011439141510410000000000000000000):=k 9 7 12 0x35717f3c1262d1ef53bc7892498ec04a8f06bd51054536a77880dc526d9ad7a3d56511eae9c49006b2aaae97b8c1bf169568be04e0c4a2ad190d928c823f06891ee4340d60b640c11e295763
theorem b693:Impossible (0x10000000000140800001040000000000000000000,0x10101039141110000000000000000000000):=k 9 6 12 0xf9f5e49d10e86094a5becb8528775a02d13e31ad168e1435c13e70e60c072f46eb0111a604e94988c0c1a26011622c609aee6c3a43dcb568b6a09434d03e6d4fab
theorem b694:Impossible (0x10000000000140800001000000400000000000000,0x10101039141110040000000000000000000):=k 9 7 10 0x393c9027c962e03340b248dfe30e779f51aeab8cf16015b80a86b7cc2d260d645a38a009988ec688d11e8d0c47560936fec73e13477cf96859a56a8e34d324dcf894c3964ab25a07a18732caf7e057e05222643
theorem b695:Impossible (0x1010000000000140800001000000000000000000000,0x10101039141110040000400000000000000):=k 9 5 7 0xcde489013a4e6d226691a615baa1eb900041a7431c9f7423ae3354ec51b5c42fab
theorem b696:Impossible (0x14000000000140800001000000000000000000000,0x1000000010101039141110040000400000000000000):=k 9 6 9 0x328d0321cd933482c173c92c5e0398e49255c863434e86bb7f8bb4d9b53abb9ad43526073027b9161b012e41a1094ceb
theorem b697:Impossible (0x400010000000000140800001000000000000000000000,0x1004000010101039141110040000400000000000000):=k 9 6 8 0x79468604ecd570e96b28105f34c0885e2d50d3e6c7881013227199bd8faa214b4093442fab
theorem b698:Impossible (0x10000000000140800001000000001000000000000,0x401004000010101039141110040000400000000000000):=k 9 6 12 0x3643889b2c1a356c6ca5585613529fab970a1fa87702709764666bead26f55835ea11b29118babc0adb18d7ea44c6c6a37ab3261352949720afa915a1aecbe039d0c878db
theorem b699:Impossible (0x10000000000140800001000000000000000000000,0x401004000010101039141110040000401000000000000):=k 9 5 7 0xc902f4b6d804a1b248bf51d6690bd97a8050dd409933849a9de042266b8f8c39a53
theorem b700:Impossible (0x100000010140800001000000000000000000000,0x10000010101039141110000000000000000000000):=k 9 6 10 0x8cc902515a4ac4452f3354ce1d8b92e2f95cb2cc9f0026c958cab0cf1f2a541af54a864eab
theorem b701:Impossible (0x100000000140800001000000000000000000000,0x10000010111039141110000000000000000000000):=k 9 6 11 0x6a941cd83ae5632ecd6a1383715ac69b158e5792e484e31a32557433cadec484a435c09a4da4bd157944995d19570dd478208ffcad78ac5a26808c04535e158fc073
theorem b702:Impossible (0x1000000000010140800001000000000000000000000,0x10100010101039141110000000000000000000000):=k 9 6 10 0x119aacc85f0c706c42e15eb3ce13b3a5a04d1ae3c66b4e3b1e8f9f2c66aa6b5c8042c320008f5973
theorem b703:Impossible (0x1000000000000140800001000000000000000000000,0x10100010111039141110000000000000000000000):=k 9 6 10 0xccd83db05c2bd2cdd2113b9a85aa429486981349ba47a423ac1aef734d9e51e70872b5659d9bdd17499331a60e6408f9a1743
theorem b704:Impossible (0x140800001001000000000000000000,0x1010100010101039141110000000000000000000000):=k 9 5 9 0x490160d529b2c37be3adaa7058cd7a3ad9245c6804f53935c9d69d0500023d771b84e06fab
theorem b705:Impossible (0x140c00001100000000000000000000,0x1010100010101039141110001000000000000000000):=k 9 4 7 0x39e25243f86b96f48a0563c073
theorem b706:Impossible (0x10140800001100000000000000000000,0x1010100010101039541110001000000000000000000):=k 9 6 10 0x12b670008101d2b44b01becb89c60f52e7d51170903c30472ab41de6a140216eb7c9c39743
theorem b707:Impossible (0x140800001100000000000000000000,0x1010100010111039541110001000000000000000000):=k 9 6 12 0x6a943489c88d7066a446b830acd489b3630694c39f2fe56ac6c5e2aa6b36cf2dbb10779ae1e6d0ee6c9ee2ba4dcbf523a16d90ef7dd2ba66db87742c8dbcef2213235e931a743
theorem b708:Impossible (0x140800001000000100000000000000,0x1010100010101039141110101000000000000000000):=k 9 3 6 0x4b120228ac2
theorem b709:Impossible (0x10000000000000000140800001000000000000000000000,0x1010100010101039141110101000100000000000000):=k 9 6 9 0x1f2d91a652aec3b33db93709cbe19923a1743f5c223e1e938447a1ea88b1babaa0cea93a5bd1561cfd412c5813
theorem b710:Impossible (0x140800001000000000000000000000,0x10001010100010101039141110101000100000000000000):=k 9 6 11 0x3668f5c0211139d49341d675685be7cfaa75e047af1228a62f542fd40a8ef5858732ce1667d40a06970c42e9384f5bb3
theorem b711:Impossible (0x10040c00001100000000000000000000,0x10101139141110000000000000000000000):=k 9 6 9 0xe560eba4f417f0a512d2b8515566aad5d19c2f168c958783952af0981ea5548216e42cef2024b8481743
theorem b712:Impossible (0x10040820001100000000000000000000,0x10101139541110000000000000000000000):=k 9 6 9 0x2705129588154a2dc0a87759e4d94a1465a8d75bc70a625a3548b189e04a608d592e519a049c53091b234d981603
theorem b713:Impossible (0x10040800081100000000000000000000,0x10101139561110000000000000000000000):=k 9 6 12 0xc5c9644db0471658306a96c803958bdcfc4e41a5670bc25814a119a2459a614008f47a950c3
theorem b714:Impossible (0x10040800401100000000000000000000,0x10101139561190000000000000000000000):=k 9 5 9 0x39a44ac02d57265c3cb90b8e7ead9dc1f3f1d2a8bbeb220f9f0e944b
theorem b715:Impossible (0x10040800005100000000000000000000,0x10101139561590000000000000000000000):=k 9 5 7 0x13237e86211e69b262053756129d1aedd3d961423
theorem b716:Impossible (0x10040800001100000000000000000000,0x10101139561594000000000000000000000):=k 9 7 11 0xd2c4950383045164b4022c480e590d7014459a7b39429505bff180c4775d2e1051e546273cbaa8019168e1280a6c3a521b77b001d2aed8249ec351975d112b0c06c40a6ea0762117c3
theorem b717:Impossible (0x100010040800001001000000000000000000,0x10101139141110100000000000000000000):=k 9 6 11 0x6489d68e4575e2a52e813808a8764b34f404f4dd5c6bd6a1cb25e1db3d513c12f4c36d112827a56a9f2792875a1b9765df27970dab04e270390d78bc590ae7b936fa403
theorem b718:Impossible (0x10040800001001000000000000000000,0x110101139141110100000000000000000000):=k 9 7 12 0x93406f73db34f579d6ae122f2c4b61a8df542fd512ca6eae0c0233fa6e5aa48a86560b5ea0b81357566b82397947ccf2d78d1e78b020c8111627a3aa05e2f168cf29a9ead0bed196af9535c134ba53a000dd11a39352868900c06f0222f0b
theorem b719:Impossible (0x100000010040c00001000000100000000000000,0x10101139141110101000000000000000000):=k 9 3 4 0x7650f04cd48cd283
theorem b720:Impossible (0x100000010040800001040000100000000000000,0x10101139541110101000000000000000000):=k 9 4 8 0x1a5542914c4d94ab3a65a1eab674783
theorem b721:Impossible (0x100000010040800001000000100000000000000,0x10101139541110141000000000000000000):=k 9 7 12 0x1790af990aeacd76e84a65d014ecb5cd85cab3d54a63595f5af13cb214d942b89116c4e544f4a95426bf8655ca89ed7e0dc6a14d4336cf03ae32ace0545cab18b45bbe8897f892d32c4f4fd705d11743
theorem b722:Impossible (0x100000010040800001000000001000000000000,0x10101139141110101000100000000000000):=k 9 6 10 0x11138a916142aa18852eb650aa1a7bad2a625095e004030a6ca19a2774ea0346695be5c42e570b04d942f3ac238467833ccd50d3d942f95aa9ad19813
theorem b723:Impossible (0x100000010040800001000010000000000000000,0x10101139141110101000101000000000000):=k 9 6 10 0x49a794aca88b4f85caf1320d220cb756ac0e9118569911096191625d2aa783811e234e3070a45e1639aa6170e4ae1697f8951bd88534cb8480dd255f0ca6c90b0cf4c91625853
theorem b724:Impossible (0x100000010040800001000100000000100000000,0x10101139141110101010101000000000000):=k 9 5 7 0x3e78f60f344d968e7575be680500d944af297857499a0aa1813
theorem b725:Impossible (0x100000010040800001000000000000100000000,0x10101139141110101110101000000000000):=k 9 7 12 0x65ca124249b65b21a2585ccc52554001d013cbe50bc4f54f042e548cdabdce1f896bc594425a28f13d5a55a331af54a80b49a5351982d0ae544f22d402859f160925ad935a180e8b6c81d19853
theorem b726:Impossible (0x100000010040804001000000000000000000000,0x10101139141110101010101000100000000):=k 9 5 7 0x21309f1ae6540695a2dc72c4d01a68d82af867344b
theorem b727:Impossible (0x100000010040800001000000000000000000000,0x10101139145110101010101000100000000):=k 9 6 12 0x85c4e56cbcc82f45ab8771e169350923884e9588d711cd71e0c170117ab58f0b834a2ad19a4d55e20bd9459b57b91638c4be4a20411a4d00958289117d34598422a1a4d122af4b
theorem b728:Impossible (0x10000000010040800001000010000000000000000,0x100010101139141110101000000000000000000):=k 9 6 11 0x30d65366194a36faa7cdcbc41116495c9e92558128cb0a0c886045897c9d399003a1394d8a6183050222f0b9513e3284e5e3a5a6c4add72b3ae93365710fe1853
theorem b729:Impossible (0x1000000000010040800001000010000000000000000,0x10100010101139141110101000000000000000000):=k 9 6 9 0x9374f821b10fd4e4d6add245e59e48a5b9b10b12f12a92ac8b2bc4896f754c13f54a42c2982e1ef320168d31184d4bde887b5053548d722f0b
theorem b730:Impossible (0x10040804001000010000000000000000,0x1010100010101139141110101000000000000000000):=k 9 5 8 0x425284b86ad3609708262c84f812f5d38170d290b75f3877426ae1a6c4bdcb84f0f0b
theorem b731:Impossible (0x10040800001000010000000000000000,0x1010100010101139145110101000000000000000000):=k 9 6 9 0x5a596099b186f970b714a928d9b97c99233f925782d4ae468539606dc544834c8b12d5257c2916a94af2be4c25a839893ac461b52f7488c06b5388ad860f10222f0b
theorem b732:Impossible (0x10000000010040800001000000100000000000000,0x100010101139141110101010000000000000000):=k 9 6 9 0x392d7813937cff9a9e4dd3f0640a6396a05a64f0b05af5199aa06ce33fcfb2f5c8f5cdcb8536ecb89bad95c6043ae1409fcf138ab360455cd0b
theorem b733:Impossible (0x1000000000010040800001000000100000000000000,0x10100010101139141110101010000000000000000):=k 9 6 9 0x1ed7a49badc69ff26953e37b8260982dae6b30a6a954f871c30ea8657f9c591e28d322cc344828e20b3aeca703943c2d5209bac136cdc3d704e0d866755c4afc3e6b804d0b
theorem b734:Impossible (0x100010040800001000000100000000000000,0x1010100010101139141110101010000000000000000):=k 9 5 10 0x1944994d9d12dbb9504ed21de8f446cc49d775c24d99474e30272ab18110264f21d73
theorem b735:Impossible (0x10040800001000000100000000000000,0x1010100110101139141110101010000000000000000):=k 9 7 11 0x194c920f6f8f568f8be1c795eac8e035f29eb32452139bb04b15ea09329334309b442481d4ca09b439182d7aa3a88adcb69b88500839bb01215dcb65c0e41c3650c4f03af29ab7cb8f0b
theorem b736:Impossible (0x10000000010040800001000000000000000000000,0x100010101139141110101010100000000000000):=k 9 6 10 0xe4b90504b92e4248d71cf0a60b70bfa70984f00a7096ac2c4af98b744a159609e1428972cdb3ecdb3fceb885824dbb9f89820a70905ae57cef3616f971c3609c28536536685cd3
theorem b737:Impossible (0x10040800001000000000000000000000,0x10100010101139141110101010100000000000000):=k 9 5 8 0x2d6ca15f33ca734bdb37dd38a350bc1826f361e147582e1442e0ba4813
theorem b738:Impossible (0x1000440800001100000000000000000000,0x10111139141110000000000000000000000):=k 9 6 9 0x2ed75b8375ac3c5aa65b7ce69620507990dc19f3c501be31e12d0a694a2d1f38308910a749a1f0e16ab7a59669910ccb2a194d0af56968694c4b
theorem b739:Impossible (0x1000040800401100000000000000000000,0x10111539141110000000000000000000000):=k 9 6 10 0x5dbc4cce8e56c978c269072cd480d2b7225c80a2593478339ab991a34ac17a2b214ac1a32292e194d92b25ac4cb21604b
theorem b740:Impossible (0x1000040800001100000000000000000000,0x10111539141510000000000000000000000):=k 9 6 9 0x65b0406b13a7051ae13a5db98305aa1f0146f72cb6f0e59b674f814928892987374ae74629c1e3a445f2912b2ef60eb68b121ac2b
theorem b741:Impossible (0x100001000040c00001000000000000000000000,0x10111139141110100000000000000000000):=k 9 5 9 0x13a7911142f40a425a30f6b570d157989a0d5bd48c86e80bdb8a563
theorem b742:Impossible (0x100001000040800001000000000000000000000,0x10111139541110100000000000000000000):=k 9 7 15 0x10a6912f12c9c1c33651bd94cbb19495dd99a5e9b347f0126e6ca2a37896d585629ca91610bb1784e16d72dd36387496e2cdc2d2b5cd92570ac3f066b878534a8baca57e3f48419f5479c2b189743
theorem b743:Impossible (0x1000040800001001000000000000000000,0x100010111139141110100000000000000000000):=k 9 6 11 0x32702a5af4a66913cd984d90a705e65db8cd6e6a9226535615b2553e4f4e585aa42b3da85d2e1eb90a6dce87ca8c722201364913c95257a174218a42520a6a3
theorem b744:Impossible (0x10000001000040800001000010000000000000000,0x100010111139141110101000000000000000000):=k 9 6 10 0x69bee440b28d6f4859282c17042cd9c2bd6aa8f1495864af4c899f3251a557aefb9282a06b5a2ca578c178f523d685ea9f312f11a22f57bdaafba150f0b
theorem b745:Impossible (0x100000000001000040800001000010000000000000000,0x10100010111139141110101000000000000000000):=k 9 7 12 0x34dae366c596f2dc9b347d009c3c8762a9e2f04a22ea34f8e5e2546c1e9543c2c5255de836d1c8b0bcac13878a8d625b57493ee6c7a01ba5e27d343c2c3984d09a44dc9930245812c09e4d6491113049b3cb64896a3
theorem b746:Impossible (0x10000000000001000040800001000010000000000000000,0x100010100010111139141110101000000000000000000):=k 9 6 12 0x5bb354e0451b0461a04e661cf48081359e26cb401bc87a811ebd551bb342ef3b5dea949b6073bceeb3835785aa6f3e7b43885864087cdcb068ed93efa4d5bb32b
theorem b747:Impossible (0x1000040800001000010000000000000000,0x10100010100010111139141110101000000000000000000):=k 9 5 8 0x96f3e27e5664f9e2680244b0269693526957f01cd534146859ad1f57d3430e789d26af0b
theorem b748:Impossible (0x1000040c00001000000100000000000000,0x100010111139141110101010000000000000000):=k 9 5 7 0xaaa97252c26bd2842d92adf4233999289111548bbd3d0aa8119b73
theorem b749:Impossible (0x1000040800001000000100000000000000,0x100010111139541110101010000000000000000):=k 9 7 10 0x2dbcc6ce0e92435b9b25b981ab866a9c26cb739a36448d9ccc66a1654330c8b7d0196bdd925b8c564914abd014e0ba564cb38213e147885b277bc1357309257b73226eb46f2a6241166cb0a6a3
theorem b750:Impossible (0x10000001000040800001000000000010000000000,0x100010111139141110101010100000000000000):=k 9 6 12 0x936824d8213952529111e4084504c89b260f651bc882bd5a1e160f1e8fb951b295584cf0d1b2d0e0b0a7ea1483e18158be139eb45f0519291009a33
theorem b751:Impossible (0x10000001000040800001000000000000000000000,0x100010111139141110101010100010000000000):=k 9 6 9 0x6c855085c24660c942aeb14ad6151d2b3485f08b70ab2a189659a385701a25827090a0cd1ab30b6ca3382c86813
theorem b752:Impossible (0x1000040800001000000000000000000000,0x10100010111139141110101010100000000000000):=k 9 5 7 0x6ca32e929b215e088c82cf6a8a0259e51b813
theorem b753:Impossible (0x40c00001100000000000000000000,0x11111139141110000000000000000000000):=k 9 5 9 0x2ab0352a059e8618352a556491e587071aef2f441494aac92d103e143
theorem b754:Impossible (0x100000000040c00001000000000000000000000,0x11111139141110100000000000000000000):=k 9 6 9 0x11478a95e025ab7a70cb55ba2d5496c0472374d1e7a791923375f22573c9abe194dd125e3
theorem b755:Impossible (0x10000000000040c00001000000000000000000000,0x100011111139141110100000000000000000000):=k 9 5 8 0x19b4d334de3d41319bc14634159b2bd325d19f385bedc4b
theorem b756:Impossible (0x40c00001000000000000000000000,0x10100011111139141110100000000000000000000):=k 9 7 12 0x4acb34ec82e2b41cb2207325f67f325e0f4759edae78a904da1ead0aa01ce104cf9ea25ea7152a1a5c104af9a53b489287a2664e7cd5299814133277a67cd59da7ce0912d291aa607a32561f33
theorem b757:Impossible (0x440800001100000000000000000000,0x11111139541110000000000000000000000):=k 9 6 10 0x10a0111e70a14e7d130c6ca8e25817b90489689c190c137cbbdc38d7aa05c01825cf921e7e359a1c85008853222a7a48019c3
theorem b758:Impossible (0x440800001001000000000000000000,0x11111139541110100000000000000000000):=k 9 5 10 0x12a9522a91aa68e5443c10830e8015fc3468fe32242694abf0fc053
theorem b759:Impossible (0x440800001000010000000000000000,0x11111139541110101000000000000000000):=k 9 6 9 0x1092db4596d82cd2544ccb312f548804c34744908520a2a5bbdb75caf9d0fc613426df351a1c3a6e7c3
theorem b760:Impossible (0x440800001000000000000000000000,0x11111139541110101010000000000000000):=k 9 7 12 0x1e93cb836097b90aeb9c5bae19102934cf2335c0b6f66f312db984d19a778737984d0222706ac13059a7a9407bb2b5609048b308f4fd48b04816e3c510a5ebc28775db75eb811136e6ea43c113999f3
theorem b761:Impossible (0x40040800401000000000000000000000,0x11111539541110000000000000000000000):=k 9 5 7 0x71ad434990cb15adcfc991a98d07385a5c261a5b9d56f93e3e5b98a46f2e629f2e29ae6d4dab
theorem b762:Impossible (0x800040800401000000000000000000000,0x11151539541110000000000000000000000):=k 9 5 7 0x1a920136e9e878e971c0ff30b63b92238700b
theorem b763:Impossible (0x8040800401000000000000000000000,0x11951539541110000000000000000000000):=k 9 6 10 0x24bd22c7bd3d3c64f54a25cf46d5c2d44b9d3f5b9e1e2b40177927ae12ef2435a2812f71a3cceb219a7439f45054a5dc4b5afd30b49895873
theorem b764:Impossible (0x4040800401000000000000000000000,0x11959539541110000000000000000000000):=k 9 4 6 0x10984a73060e9d2b1cb11cd21896b360b
theorem b765:Impossible (0x20040800401000000000000000000000,0x1195d539541110000000000000000000000):=k 9 5 9 0x55f41d490d1df31245c1a2b51e9c2f4e5de440f3
theorem b766:Impossible (0x40800401000000000000000000000,0x1197d539541110000000000000000000000):=k 9 7 11 0x24a72973d24856e9c8966a0d3c91109603496d5f2584d6a7a0db77a0a1de8d2b01b53f55adcae6396e5b3709cc26d516d5acb6f910dc42d5bd39719d584e8dab0c8deb580d6ee6580dd0431e703
theorem b767:Impossible (0x400000040802001000000000000000000000,0x11111539541510000000000000000000000):=k 9 6 12 0x2ad6e2513945847c81e7cdd4fbaabd34e30d769f12fa1cf482f33079f7454a6e5aad3a0660d7696da9c0176851d051ab6a7c3
theorem b768:Impossible (0x400000040880001000000000000000000000,0x11111539543510000000000000000000000):=k 9 6 9 0x853be185b60fc1ab0702f07cf99e2548d35c80b854a83f8f5741f70a70db9c2d7a27307864f105386d4f17c133
theorem b769:Impossible (0x400000040800001000000000000000000000,0x111115395c3510000000000000000000000):=k 9 6 11 0x11963f1d944ec7924ad9429917a89d8e4403487837500d93a6add5969d031a9c3f0232215b994bfc7ac94033dea95d170d29e258514330a7a3
theorem b770:Impossible (0x10000040040800001000000000000000000000,0x411111539541510000000000000000000000):=k 9 7 12 0x7c927a879222a7ab032e6f9be73b7557bd0e616454c069140db98aa6600562a75b531bdf219060d1d7772a173b2e95430eaf99177094b6199d353a5a37b50a9850474dcf47892ac0234ec3138309acd82d66ea851a9c33d50accb
theorem b771:Impossible (0x14000000040800001000000000000000000000,0x411151539541510000000000000000000000):=k 9 4 6 0x392bd66a5e07aa42f818d62b95a3
theorem b772:Impossible (0x10000000040800005000000000000000000000,0x4411151539541510000000000000000000000):=k 9 5 7 0x72cb64f00cb6c91f0789522ed2e3500b1ad575395aae1417a3
theorem b773:Impossible (0x10000000040800001000000000000000000000,0x4411151539541514000000000000000000000):=k 9 6 9 0x217c9e44414a5ea370986a370b06f9860d6ef982ba52b51b8583c270ad99a221d78b37b8224333e789ec8f3838a6470b4b86cd054058cdcae0b
theorem b774:Impossible (0x400000000040800001000000000000000000000,0x10411111539541510000000000000000000000):=k 9 6 9 0x2a8af55455d6d86693d38dba007596d6e1f20bd1ae5c0294ce806b882c53e354ce529299d3ad0a177549b1299f20b02c6be54ac4eb0a2dbe70c8f3c103d4f9100a48f28cb
theorem b775:Impossible (0x10000000000040800001000400000000000000000,0x410411111539541510000000000000000000000):=k 9 5 7 0x84c1e17c6042bc243d68c322a35d56692a1591a3349501643
theorem b776:Impossible (0x10000000000040800001000000000000000000000,0x410411111539541510000400000000000000000):=k 9 6 9 0x3340f34f978447657afe4c0cbc44fa23632853d1820434eaeae33e76dd83832352011b374e82107520161603756ab1bf40170ceb
theorem b777:Impossible (0x40800001000000000000000000000,0x10410411111539541510000000000000000000000):=k 9 4 6 0x6a556970cb5a652e557b36f843
theorem b778:Impossible (0x140800240100000000000000000000,0x1029141111000000000000000000000):=k 9 6 11 0x452beb8ba219264bc4b72bcf4216306cba11c87c85c94ce46a03572705e8d73044775b77ad3b0b97160c783b5a3da9b3f2e5e1d9ceb
theorem b779:Impossible (0x140800240000000100000000000000,0x1029141111100000000000000000000):=k 9 7 10 0x314a8572a5857e674705e2b2d22fa341a45dc6f0ec6a376acee33ac1d3d7247b00e96cceb3a47586dbaccad3d00b569b56382fd74f61c743b4f1e8066e91d68b68f05fa76f1a5871813
theorem b780:Impossible (0x140800240010000000000000000000,0x1029141111100000100000000000000):=k 9 6 13 0x4373374cc06664b36098273354825a32128c4ab5a1f339a7d9b3812b375a5434aca3a7698efe374831869952c12f13a43aca22769a1ad35cc13db9d0d28e0e04af6b
theorem b781:Impossible (0x140800240000000000000000000000,0x1029141111110000100000000000000):=k 9 7 11 0x3200ce04a0746a77811a8e9c2b519da9bad03ddec0e832ccd18b4e140bb65c1d7b5dac30af75ba3040f7487448fc5a2d71a2d23b33a1faf278f75ac300cc5a6eb61a9c8da62b006d604e36b055bb4c13afb4e319ae36f5a0133af4b
theorem b782:Impossible (0x88140800040000000000000000000000,0x1029141311000000000000000000000):=k 9 5 8 0x49b592ac04d771ab43dc815e8319a40af0480e976834afa103
theorem b783:Impossible (0x8140800040000000000000000000000,0x81029141311000000000000000000000):=k 9 6 10 0x44b177a2d0041a077a22b581385e66f2688a879333dbe9d2666b4ce94721f2c0227a66bf97ace9f04b4fcd66cd20b4a076941ad30dab44b5c875a089ba590cab
theorem b784:Impossible (0x140c00040800000000000000000000,0x9029141311000000000000000000000):=k 9 5 8 0x894206c33341a671a58c4ed7a5972d6c6d133
theorem b785:Impossible (0x140800440800000000000000000000,0x9029541311000000000000000000000):=k 9 7 10 0xd5968568f36985a0ae8e9982ddbce88ad321da5af14906e67435521080b4c59a24d7410d2d0698d162d274436662a0cd0410b0606567cd335792589025f0a0cca843d12941a7b1933
theorem b786:Impossible (0x140800040800000000000000000000,0x9029541711000000000000000000000):=k 9 5 8 0xc4d815407785003cfd7a3154bcce0c05a64cb183
theorem b787:Impossible (0x140800440040000000000000000000,0x9029141311800000000000000000000):=k 9 6 11 0x1e9d23aecb622690cc4d3e4fd0e9f305ed72ad7e9f8fe11363f5a6431d251359ba3adb99d0876a77ed67cc5382c226cebcf6a36d6559dd6021933
theorem b788:Impossible (0x140800040040000000000000000000,0x9029141711800000000000000000000):=k 9 7 12 0x8b52a0f5c9773adf3e9ca80d5e8d169df6305ba7153bcd834c1b2b5ed4cfb97f51917e1c0173471383dac98631559a65c69b8d6a18e92e434c49d3218adc7ed24cd270b498dce0b6b59ab34c7935cb17c9f96d6d5813
theorem b789:Impossible (0x100140800040000100000000000000000,0x9029141311840000000000000000000):=k 9 6 11 0x842fa1b0069059e4ce03352000141930db80d1a6c359ba06a74315bbcafb000eb3db7dd0af929c6a6a50c16f836fe4e1002a6cd1fa35287e58aad089813
theorem b790:Impossible (0x100140800040000000020000000000000,0x9029141311840100000000000000000):=k 9 6 10 0x20d30754352916070595e8a83c1d177ac837f0742cdf68541604d269d1e4e8087cd3297c17834dbf4cdcdb9d5cd3a1a41743
theorem b791:Impossible (0x100140800040000000000000000000000,0x9029141311840100020000000000000):=k 9 7 11 0x934d4ebb55a62401d6334280997349a00e859a0d153bcafc004ca76a044ae0b263e455589b6c9a0ba26743c4da8b7b52e6148a832bc16558a904ac1fa6ea0e579d6f9ac8312899d67db8d0ea0ba1b93
theorem b792:Impossible (0x2000140800040000100000000000000000,0x109029141311840000000000000000000):=k 9 5 8 0x7cc5425c3a0aa05a655a0d01a0d260137ccd392844ce96bb068b4ce943
theorem b793:Impossible (0x2000140800040000000000000000000000,0x109029141311840100000000000000000):=k 9 7 11 0x19f6984dce81b8ad9a333c079024343c095acd83bf0560fa185acd0670b4b875fa50655fa951d4562ac44109d7899a164e9ad20bac9d2d71670c275038a02420c3a4acb9c37409c095c520d3004c99c33
theorem b794:Impossible (0x140800040000000000000000000000,0x2109029141311840000000000000000000):=k 9 5 9 0xf2748aa4b0cdc4882860a82ce6213a6ae5c819563b603370ca0d8013
theorem b795:Impossible (0x1000140800400140000000000000000000,0x1029141151000000000000000000000):=k 9 6 8 0x22a2d530e1896e0d80e2d184a6136c22d5ac0698f4984d4cd566202670f0d96694a643ccc0f0b5b73
theorem b796:Impossible (0x140800400940000000000000000000,0x1001029141151000000000000000000000):=k 9 4 8 0x14916c03416231a5a1073a4fd3151542f2b
theorem b797:Impossible (0x140800400140200000000000000000,0x1001029141151800000000000000000000):=k 9 5 8 0x35eae06b6c6d66bf435b959d335216dd8995b987307a90ba4fd2b919f20e663
theorem b798:Impossible (0x140800400140000000000000000000,0x1001029141151800200000000000000000):=k 9 6 10 0x16bb56b0345a7442e50e6e343bcd35e72b744715b01358b6668a64cd6fd7cba5c180dcc564bab9a62a8a82c7cb03abe26e588d7215026e54d7b2d3359229a7c4a268b59b912540eab
theorem b799:Impossible (0x2000140800400108000000000000000000,0x1029141151040000000000000000000):=k 9 6 9 0x76ed4a41bdb30dbc5654ac4e89c24d91b78b3499ea6213b4c1694f92e42b6ceb2c5f256bb1fa508a378b0276983f8ab284eeb
theorem b800:Impossible (0x140800400108000000000000000000,0x2001029141151040000000000000000000):=k 9 6 13 0x2b3cb02c596895653188f4d160d6cbdae959689532eb462b25d4b56311d656facd8c0b8da95ed4ab813bab0b9b1258d62914d8f8b
theorem b801:Impossible (0x140808400100000000000000000000,0x1029141151048000000000000000000):=k 9 6 10 0x31ec969d0ba6dd3c95974a55d33a2cf8e68471ab5a7727b592d1db65957e2c92b5ec2d017cbd78091ab5b2982ae1b6ebc7a3f531595aec623
theorem b802:Impossible (0x80140800600100000000000000000000,0x1029149151048000000000000000000):=k 9 6 10 0x172bde8969b260c812569b241e6c24a1335bc5925cb9ac26f10d0c74a134d9f117bc4ddae6416e58a419834d6b
theorem b803:Impossible (0x140800600100000000000000000000,0x81029149151048000000000000000000):=k 9 7 13 0x1490e52004b58235e02d368d3e10b2de98e46d66a76b5a530da1b78b4b1db45ec986d238d213b666b54805e2016f6c9cb87f28d76cc87ea35f9789ad7758a6d46b5cdb75cd93219a646dd6b58f3f5b2d2427129f772e8152603
theorem b804:Impossible (0x140800400100000000000000000000,0x1029149351048000000000000000000):=k 9 6 11 0x353566fc2b264cd40baca36462643d2e56ab0184762587269b4097473406b9d199f4f88b47b74429b034a64983d8f8b0410269444d8ccfb35e8803b2d73a12ac9068f7b00ce952854c6b
theorem b805:Impossible (0x140800400040000100000000000000,0x1029141151100000000000000000000):=k 9 7 13 0x55b941ccc8f6f56e704a5e0b5d7b57ca05b699ab8730ad56837e2166c5faa2c0e5243b2e6b7fbe507055a9856859afae8cd6ab4212060b4696ba83854c8b94c15e608eb71b5cc13246609b770e62addf893302ab6a663
theorem b806:Impossible (0x140800400000000100000000000000,0x1029141151140000000000000000000):=k 9 7 12 0x296c71116e0e46f4d8660d99a6769654ae4366d634049b70f3043626bb42fe2c3395a7b56d014a98e2feb44c0bce95905769838e588a9d934ce881858a4a84589345839ad21f87ce1623
theorem b807:Impossible (0x140800400040010000000000000000,0x1029141151100000100000000000000):=k 9 6 10 0x885228981cd855933cd901520500e56f9e63840088085f176a150800afa749038d6d99a28b4c1538045eaea8042f2693631f2d0af4b
theorem b808:Impossible (0x140800408000010000000000000000,0x1029141151140000100000000000000):=k 9 6 9 0x1d0cc15926a0ac56c99a6cad2d4158ad9342ef269bcd96cc41a64b77131c95781c921d933191434567da54925e0460403
theorem b809:Impossible (0x140800400008010000000000000000,0x1029141159140000100000000000000):=k 9 6 9 0x768140b02a410b35b6eb942e5f8866365b4a43b0c5f2f1e2076f0daf956bd802f93cbc7e97d3950e7e08603a1a6c661ab1f49ca2fdf172a35b91468c7c590cceb
theorem b810:Impossible (0x140800600000010000000000000000,0x1029141159148000100000000000000):=k 9 6 8 0xf5e077f13e41e2cc65bdb27119b83236c90302e2c36a173af0b2fef110bca4bff614965fa91d49c305d603
theorem b811:Impossible (0x140800400000010000000000000000,0x1029141359148000100000000000000):=k 9 6 10 0x60337c5660962b4587da6c98b0eb4ca64c6eb6206172b07920acd6eac9f160c958622a71f652348ae80b019aa13118ac897b9e3d17c2d7b005ed00feb
theorem b812:Impossible (0x10000140800400000001000000000000000,0x1029141151100010100000000000000):=k 9 6 10 0x96d2d23a1c4b61b05820415cd7bcd11d4338546e5417990ae5402174075b576a2104afd7c7c214258283e989fe5484028078803af4b
theorem b813:Impossible (0x100000000140800400000001000000000000000,0x10001029141151100010100000000000000):=k 9 6 9 0x169620902d3ae94066a6b64d5991f235a0e96c68e3feb47144b3a119e549826b9a8aab2eb07c95276bc342fa6e3
theorem b814:Impossible (0x140800400000001000000000000000,0x100010001029141151100010100000000000000):=k 9 6 11 0x22c4e2bc8578b0482f112cf3ab8371d6d7cf970cde77963dfbf2402df79123a62d738590c72410b040e75c3c7075b59707d3719d3
theorem b815:Impossible (0x1000000140800400010000000000000000000,0x1029141151100011100000000000000):=k 9 4 7 0x10a8782d6ee4771a47723161378f35c2a1683
theorem b816:Impossible (0x100140800400010000000000000000000,0x1000001029141151100011100000000000000):=k 9 5 9 0xb5c5c2f869d21d4685784e399cade1a830a82614d36c8d3
theorem b817:Impossible (0x140800400010000000000000000000,0x1000101029141151100011100000000000000):=k 9 6 11 0x2d63e19ac1708be598f9385aa50f79120ae1e3dc18c46e16dce6bae6088742517d08cdb08c6f4b51b9487c218fb56c36690e14630a69ad3
theorem b818:Impossible (0x1000000140800400000000000000000000000,0x1029141151110011100000000000000):=k 9 5 8 0xca1d6fe4d515117c9aa62ef2cddc839e1cd639210f56858284e2057995550d30b
theorem b819:Impossible (0x10000140800400000000000000000000000,0x1000001029141151110011100000000000000):=k 9 7 11 0x1291208d12093127220ebc2e936539666235899d5939c9160897068f9a08d08031520d7d12eab680ef3f5856eb4f24239d171e897ffab9855ecdde2136ca90c739198190ae699a794a864db2431a683
theorem b820:Impossible (0x100140800400000000000000000000000,0x1010001029141151110011100000000000000):=k 9 6 12 0x45c23139339b33a7c91d48fc5a11b55f96d90ae12c361d3563945d2ff4d136674ece560bda60a1c98da9b65a9e4ec1a6796200121b7963526b
theorem b821:Impossible (0x140800400000000000000000000000,0x1010101029141151110011100000000000000):=k 9 6 13 0x2646a71291024715cccfc32986c64c6158434d26b80ca0c01121ecbacf926335a6384d70a15e308c6ed78328d3a2f79caeb016b1eb415cd222411c9aa7198e69b53
theorem b822:Impossible (0x140c00080100000000000000000000,0x1029141551000000000000000000000):=k 9 6 10 0xa418c7e25c9a2599a9eaf5263f054f5349aacc40f13a214818f054e95c40cb98ab9c68498ad8850e5570b07367c4c3
theorem b823:Impossible (0x140c00000100000000000000000000,0x10291415d1000000000000000000000):=k 9 7 13 0x1e92389735624268ac341a07ed1895a431bf946fd0a3486e4c06a1716bb5c60cd0725215ca5c60cd2bac81fb48a6369498a449ea76819c2d640b12feb249a83345ba3a50630354260b55c0c8b
theorem b824:Impossible (0x140c00000010000000000000000000,0x1029141551100000000000000000000):=k 9 6 10 0x9cacd0bd04280f92dc853e674858e056d60cd2b45a2412ac81f0bb580feba49de8707680655a25c0944d9afd616c0e16c9a16a9e2412c8dc01adc4a7b46307680623
theorem b825:Impossible (0x140c00004000000000000000000000,0x1029141551110000000000000000000):=k 9 7 12 0xa5b35d15880f30d58ed9bdebe49d394b311834dcdc66d0ad530a34e8682cc2969d24c05353d2e9694067933802ae101f5e2b908b2e729e2b211f46775fbc2be4e25fb1488b6645a53
theorem b826:Impossible (0x140c00000400000000000000000000,0x1029141555110000000000000000000):=k 9 6 8 0x559a55830168d15e83c748b80387a91383c61981a177985e2c18318b15b4e294c54f99b315aaed3b786d0bcb9a02ac8b
theorem b827:Impossible (0x140c00000001000000000000000000,0x1029141555510000000000000000000):=k 9 4 8 0x79304340787b566e84d02460008b
theorem b828:Impossible (0x140c00000000000000000000000000,0x1029141555511000000000000000000):=k 9 7 11 0x2a54c3856291211d3d50adae9699c94ae46b1e35e24498ada8b399a991a7c98185783a488ff22962ec03751a3481d26182322cf9aadda0385696236b27c11de42fc1828ab96d1f04645a53
theorem b829:Impossible (0x140802004001000000000000000000,0x1029541551000000000000000000000):=k 9 6 11 0x92e5e2a4f2490cd2f4441a105260f0ff2d4008fd5da4871595158db249b16faab0f21b648ac596b9d2d36f17f4c8d4a785852e52915f170335b4781c880b
theorem b830:Impossible (0x140802004000010000000000000000,0x1029541551001000000000000000000):=k 9 6 9 0x1c905bc3eab0835ea068b85f4840ad06e500c56c011162aca4981d57e9d4e56f9e190e2b
theorem b831:Impossible (0x140802004000000000000000000000,0x1029541551001010000000000000000):=k 9 6 8 0x7594e13ea34ad731ee4ebcdb345a056d94709aad5a1d71348807566a01ab95f74005a663050af4b11a67a56e79535c18bc02d3c5091474e0b
theorem b832:Impossible (0x140808004000000000000000000000,0x1029543551000000000000000000000):=k 9 5 7 0x41b790af1e2eaef263e5ebd89fa42f7a5c93783c46e2d6cf6b25f17a3
theorem b833:Impossible (0x140800804000000000000000000000,0x102954b551000000000000000000000):=k 9 5 9 0xf51a551506fc51163c54a1d0568dc6a234ea8c60b5e808421715aafab
theorem b834:Impossible (0x10140800204000000000000000000000,0x102954bd51000000000000000000000):=k 9 4 7 0xfcc9222dd288933426bb78bcc81cc1320b
theorem b835:Impossible (0x400140800204000000000000000000000,0x1102954bd51000000000000000000000):=k 9 5 7 0xe6be4998ad4cb7382df2bb60a0f8301c59a454584c82c18d3
theorem b836:Impossible (0x140800204000000000000000000000,0x41102954bd51000000000000000000000):=k 9 6 10 0x568ad82d12279d490169a8d4ae341dab5f2ac8141f2499c16358ad0107a24c3ad29a3ec82ad340bb568834eb26763
theorem b837:Impossible (0x140800004000000000000000000000,0x102954bf51000000000000000000000):=k 9 6 8 0x136957b2b5822aee372266c849c8d41a670a1a7436c9c0920b067a90bda816c16750bc42c828515e2cb998f522af4d5658af16b4e2b
theorem b838:Impossible (0x140800080100000000000000000000,0x1029541555000000000000000000000):=k 9 5 12 0x2e6b8e5eb34401756a54df234e06149f811891161aed0a338e7ab71d8
theorem b839:Impossible (0x140800000100000000000000000000,0x10295415d5000000000000000000000):=k 9 6 10 0x215a6d9c05e50867ea718de0cd16baf56600f5971c407d1fd70a8b7a839c931f04a66b5c42a17360d1298d60a93402b46389a47eac06bb576e8c0751d623
theorem b840:Impossible (0x140800200000000000000000000000,0x1029541555100000000000000000000):=k 9 6 8 0x20d0479b5a2d226e252b5cd6ad7da6e34b18eed0dbee5098a607163b506c0cab4a68b707504d5a6d603da1cd19b3dc91f8fd4a480559f3
theorem b841:Impossible (0x140800080000000000000000000000,0x1029541755100000000000000000000):=k 9 4 7 0xf4a2d4a685dc8bb4f8e36024
theorem b842:Impossible (0x140800000000000000000000000000,0x10295417d5100000000000000000000):=k 9 7 12 0x8502751af73079706f0661b493c5f8fb291b75c0e32b97210eca2b41b07a223a0db38d6b983ed76484cd46fb2da80c33559a7423d8866e45db638bbced40ec906559a4fba50db8ac55564941671cedf032ac8b
theorem b843:Impossible (0x1000040800400110001000000000000000,0x1129141111000000000000000000000):=k 9 5 9 0x315c834c37d965f152f9fedc8b41269e2ad68b1edcd48b68b6209853b5be484a3
theorem b844:Impossible (0x1000040800400110080000000000000000,0x1129141111000001000000000000000):=k 9 4 5 0x2edfa520db6494426c34d9ec11b049a683
theorem b845:Impossible (0x1000042800400110000000000000000000,0x1129141111000081000000000000000):=k 9 6 9 0x5db756176b979a628f2c5d513119271baec213ace9ea5c4d96f4a208b6154a87c22a2d10feb
theorem b846:Impossible (0x1000040800400110000000000000000000,0x112b141111000081000000000000000):=k 9 6 10 0x15b50ba91aa0e1faeb6a52086c11823487e20622f17118e4c97690d09d6d13a956d0a20f1427f4e4bc74fb5b8534c36e0b027e2b2f2d86c714663
theorem b847:Impossible (0x1000040800604100000000000000000000,0x1129141111010000000000000000000):=k 9 5 7 0x8b67ea451a91a85d07d392e66a5349769b063769964d331c6d41236ebd24a0b3
theorem b848:Impossible (0x1000040800404100000000000000000000,0x1129141311010000000000000000000):=k 9 6 13 0x3923d72941664a0dd2b5689d8665d00b22e66a401d2ce6b90e6e973451f281d582c2014d76ab7b2d0996d29a47a261b46ac775648394ccd5666a2ccd4839341a6b5eb3210d2feb
theorem b849:Impossible (0x1000040800680100000000000000000000,0x1129141115010000000000000000000):=k 9 5 11 0x2365d36dd6e34e0352bb831b656bc55138b472bbcd7d944365966bd5eab4ec98b3
theorem b850:Impossible (0x1000040a00480100000000000000000000,0x1129141315010000000000000000000):=k 9 4 6 0x1322df69426d4a2b7227264a2decb
theorem b851:Impossible (0x1000040800480100000000000000000000,0x1129341315010000000000000000000):=k 9 7 10 0x691ee67f75a14b2a27894dafcd1b930436d171e600a99a47b9a6ebb103a563d136495a2898364949b746e4e96956a69eaf1dca89c25eb2a7eaade948b84e8cc40dc76b45d36e8d9921d6c6d6638f6a070a54d4b
theorem b852:Impossible (0x1000042820400100000000000000000000,0x1129141195010000000000000000000):=k 9 6 9 0x635cb926e909a2a77aa3903c3bc9091fd649dbd44a90c6a55cf44a669b6eb41c20dd703
theorem b853:Impossible (0x1400040820400100000000000000000000,0x112b141195010000000000000000000):=k 9 4 8 0xa5517de97cfa4bd6a4209cf812bd2d3
theorem b854:Impossible (0x1000040820400100001000000000000000,0x40112b141195010000000000000000000):=k 9 5 8 0x14a2d284551b4d148397c0d24143d2d3
theorem b855:Impossible (0x1000040820400100000000000000000000,0x40112b141195010001000000000000000):=k 9 7 12 0x1ed1aaaea4ca8c9486b5eab4c93b7cf01e014076a09dced94814fe097ccd6d510f2d950b94b13c6b3536887175b11d2344106836aa4699683589a13fa725aed4dbf58ad114b11b44805cc36d12038d06d91a529a1334901e595101fad284ab564e341ab3
theorem b856:Impossible (0x11000040800400100800000000000000000,0x1129161195010000000000000000000):=k 9 5 6 0x51b292ed6062a81468c94e88b25e83023
theorem b857:Impossible (0x1040040800400100800000000000000000,0x10001129161195010000000000000000000):=k 9 5 7 0x4536e8ec81faf95064b65159a83d52598d023
theorem b858:Impossible (0x4001000040800400100800000000000000000,0x10041129161195010000000000000000000):=k 9 5 9 0x6b41ea5ab292d66ab346c88bd4e7706c0531669b536a13fa34f120d1447a3
theorem b859:Impossible (0x1000040800400100800000000000000000,0x4010041129161195010000000000000000000):=k 9 7 13 0x3ad70a1d68a6c76e970aadcd245928b3b1ba3aa65b546d650a76fcaaa70a141a2069e2694b1cba3517cf69a2691094f1e276b63a5abcfad1a7389b24d4c5ea79e5610ac508daf96f9eed9e49610a446d7b4d1114bb7fdfa34e7e3
theorem b860:Impossible (0x1000040800400100002000000000000000,0x1129161195010800000000000000000):=k 9 7 10 0x323c6a149749538b34478d44231b2d8bc18a75669900a7b222ef691316a8f3d18a542d1e44e94c559b8ab9019a288dc6591003f1a2906281cb0045b389a47150a6a355eb4da231e7aacc1094cb6a172e0801ad3
theorem b861:Impossible (0x1000040800400100000000000000000000,0x1129161195010802000000000000000):=k 9 5 8 0x748021834058d120059a2d5007408833566098cd48b
theorem b862:Impossible (0x1000040800040110000000000000000000,0x1129141511000000000000000000000):=k 9 6 12 0xeb6130dc382423d2dab1ba0299ae1f8d9c39a244b1ac92540a26608adc588c8ad73630376925a14c6a97759d114fce668a47b7ea8cd7294866b98262329ac106a3
theorem b863:Impossible (0x1000040800040180000000000000000000,0x1129141511010000000000000000000):=k 9 4 7 0x75bc5b563429a670352e7e2051aa6e86b
theorem b864:Impossible (0x10000408000c0100000000000000000000,0x1129141511090000000000000000000):=k 9 6 8 0x1f6b87dae08b78c2d7398c86ab0b8a3de76378f8e7772cf82ab4e199294da2669116321b9c21aa371cb334830cd36dad3711a6dca5304ec371ed253
theorem b865:Impossible (0x1000040800040100000000000000000000,0x1129141591090000000000000000000):=k 9 7 11 0xbc917d052122254afe89436915330dac3854e95a53d1c26cfb59df193ec80c60a3255670a9f694dc7b92ab1c60b63966b9f07dec6b96b95a70cd46e158d7186d5225ec31f1ad147889694c6b
theorem b866:Impossible (0x1000040800004110000000000000000000,0x1129141551000000000000000000000):=k 9 6 11 0x3945863cfe609ec868d3a5e308d228045fa62392f140635600d4213e0166a334a887388f563525ca559a2a9c59853
theorem b867:Impossible (0x1000040800004100400000000000000000,0x1129141551010000000000000000000):=k 9 6 11 0x4c8053d291e2a3c0630c4835d8d4c8d602c6c97699a5776cf570ca863b1bccd234807ae66a8d8623c4895983348034c971b73b80dc8d6c356053fa
theorem b868:Impossible (0x1000040800004100010000000000000000,0x1129141551010400000000000000000):=k 9 6 9 0x1881d880a2722ce7aae74573bd19c5823c1a364446b5cb91e2c11d8d0dacc118a9b12b61828931ae5314244dac31dac792b200234cc5116a3
theorem b869:Impossible (0x1000050800004100000000000000000000,0x1129141551010410000000000000000):=k 9 5 8 0x1aac25215ed22301eab13d5c1e367ba0047b0b2e152fc045690a60a8259ab3
theorem b870:Impossible (0x1000040800004100000000000000000000,0x1139141551010410000000000000000):=k 9 7 11 0x2247b056377c71365a8dc1c2c4f49b0d5a6b985567642342820078e0fabc70f4ac70ae2006c4a561756c0501d81aca6e1cb680cd46b5a66b6437e2036218d12adca6e0e171b1d96c451cb3
theorem b871:Impossible (0x1000044800080100000000000000000000,0x1129141555000000000000000000000):=k 9 6 10 0x4d39b635a7516d41a1c1afa98624474ec1720a03b60f169ccd1ca530e6b901d588c169418c086b011f56e34da541230055485d3320f1684663
theorem b872:Impossible (0x1000044800000100000000000000000000,0x11291415d5000000000000000000000):=k 9 6 10 0x8524b375231c6b3489345a948b60b6007fad1789c8c7b231e85e834390cc26d560b7463d1dac8da674429bad800ed439d46b58e158d623c588248db749544c3af01a0d1ac140f05853
theorem b873:Impossible (0x1000440800000100000000000000000000,0x112d141555000000000000000000000):=k 9 6 11 0x1ea41698a2bd6162ef9bad0a82ae739221182d99a70228560118f3f513d8f13b5ca6ef71ee95caacf1d17b9464737bf0fd44e8461a75d870582aadf0235a603
theorem b874:Impossible (0x1040040800000100000000000000000000,0x152d141555000000000000000000000):=k 9 5 6 0x18b2c8675fcb8b2cc96e8c10cd69a0d03fa81ec683747820b
theorem b875:Impossible (0x1000040800000140000000000000000000,0x4152d141555000000000000000000000):=k 9 6 11 0x6973cf969d38d62e80e6dc0ada6d5fcb6c621ae134403eaca6d92325bc7208149de9428f9d1673
theorem b876:Impossible (0x1000040800000100000040000000000000,0x4152d141555040000000000000000000):=k 9 5 7 0x156e9e127ca2eac52b4f539ce66916861adb7219cfcb
theorem b877:Impossible (0x1000040800000100000000000000000000,0x4152d141555040000040000000000000):=k 9 7 12 0x2c6b9f447c14ad386e88d08dce7bce584340fea8df0705a2458d38219e28d4b321bab45e7394a3760ac82c5b669c04dbdc82d16e589f562ab78abd60bd5a3e3d2ce62347885c5b922f7203d1acd120d643449cb68a88c32e60c2b
theorem b878:Impossible (0x10040c00080100000000000000000000,0x1001129141111000000000000000000000):=k 9 6 12 0x14b4414b934dae41ae2b22a76b67c0c52e4554dba362e122dd588cd054e96b2acc891863440dc643455cea34624e546ac9c9a0a86dff2e7725570b2355e2d5546c3
theorem b879:Impossible (0x10040c00800100000000000000000000,0x1001129141191000000000000000000000):=k 9 6 11 0x22b7c2b1d9428031d47095084cd2c7aae4b8499731a1b58b12f2a8351e8d16b37d0c1d769e90982d570331ac41b416cb7aeb287acb0d4723
theorem b880:Impossible (0x10040c00400100000000000000000000,0x1001129141991000000000000000000000):=k 9 7 12 0x5e6cab2e4e94599a45ba6598ddcd99cd72d16c17c5210669b299a3dbd241a47e134ed207d8d7ae92358b342669ba34b134bec8694268a079866601c6ad0965512c635670d1676597344e88a02c8c68f10166b64acd1166e3
theorem b881:Impossible (0x10040c08000100000000000000000000,0x1001129141d91000000000000000000000):=k 9 6 12 0xab54c4bc84c9017b9ac9b3dadd583d6cb5888779049f6c45f99789b8c535921c3714b93e270c049a3f493cc3add2da702cd872d8625660cca6ca64f7ac081463e5c16696e04b
theorem b882:Impossible (0x10040c00000100000000000000000000,0x1001129149d91000000000000000000000):=k 9 6 10 0x56d75b3475b35936ef3a7608c0ac1661b3e1ca43c02a16a30da94d263a10594a5cc4b0dbc42ac483423095801b51b893b583a139584c0d8635833
theorem b883:Impossible (0x10040800004140000000000000000000,0x1001129541111000000000000000000000):=k 9 6 12 0x15a536e73789a806629e167ab300022e66d2c0e274ac2abb1b23473884c29d658257164a546f1a9c4d5e717aa90a0592cf28739cc472350815ca690f8330a6e8feb
theorem b884:Impossible (0x10040808004100000000000000000000,0x1001129541111040000000000000000000):=k 9 7 10 0x5da8936e5277d082f2e534003d789a20300813042325bcb437adc9e389a7c6cc96834342729002185562910f52399b1c362773a417a5ca52b8550d5649f73c4d08031494d4ad98846267364e73509d0e13fc0da2c96705853
theorem b885:Impossible (0x90040800004100000000000000000000,0x1001129549111040000000000000000000):=k 9 6 12 0x16906e85e180cce400a39a61519178353276385394ea66f223272e09455029d16b0591aac9623
theorem b886:Impossible (0x10040800006100000000000000000000,0x1081129549111040000000000000000000):=k 9 6 10 0x3120444354a440f2af306c8a9f29d18b025db042cc29a132594a89014c72f434a3458a30222d869b7531cfd945e9166e783e0bf6ea430b1ca87a5e7091a34433a49623
theorem b887:Impossible (0x10040800004100000000000000000000,0x1081129549113040000000000000000000):=k 9 7 10 0x6a8b1cbd93303689c8909d6436a578028344424c9441130ec6f9e271a34916960d5417110814c145b97146f97bf574b84853517ceeb04e094811170d1c89460922d2c96d17ba120a82689a136014d72c01835db3
theorem b888:Impossible (0x10040808400110000000000000000000,0x1001129541115000000000000000000000):=k 9 5 10 0xdda0dacc421a8b30a65374b02e23511f0d3601fc34d8cb34d59f0d0a70d9a62cecb
theorem b889:Impossible (0x10040800400110000000000000000000,0x1001129549115000000000000000000000):=k 9 6 9 0x15114fb54fa56484f94c3904769314442f791a82e83b678e3258118fa2b2978815d40b3bae56c97d008368b31386d56e2c45becd0996428e484f0d0763
theorem b890:Impossible (0x10040800480100000000000000000000,0x1001129541115010000000000000000000):=k 9 6 9 0x12eab935cd825019735cd93908f59b44b3c59b2957259115c8d91c503566aa6371c6d96712efa5718b73023
theorem b891:Impossible (0x10040820400100000000000000000000,0x1001129541195010000000000000000000):=k 9 7 12 0x950b9a78883957ae658d570bd762218e485b3a267358b90bcf1194814ec133d9f05bd9605f993c08724390acfeb9492a109f669216405985612b29f389d90b375d21a72173bad54851795a2ced375642de2b752e603
theorem b892:Impossible (0x10040800400100800000000000000000,0x1001129561195010000000000000000000):=k 9 6 10 0x91aa2f85994c0c41f391a9ce26810a8022c63bf4d592344f149b6cb002ccb200b9b976a2702218a8f8729840f8e7ecd48b344b9ad3
theorem b893:Impossible (0x10040800400100000000000000000000,0x1001129561195010800000000000000000):=k 9 7 11 0xea20a9150212433542e5cacdad96e307eb114a85c8f160873aa88fafc67cd12214fc4752165c8d516c826ab54ee3953ae200e1662b253142007e3ac835cd9688e08b34400d69d33
theorem b894:Impossible (0x10040804080100000000000000000000,0x1001129541515000000000000000000000):=k 9 6 11 0x3d295ee8069d72fb4062cd728cdf68b7b1a2957722288f1b2d33c5e69c544f55190371cad46e24ef36ca2e39959180ca6916abf8a438d56c6c3
theorem b895:Impossible (0x10040804000110000000000000000000,0x1001129541595000000000000000000000):=k 9 6 10 0x61b5dd4eb90ace6828b333458feeb6d10b3c9b6529828b7de6f87242e1fb301b0d53e1057f2169d1391368b755623269b0d22c2cc39e732b8b
theorem b896:Impossible (0x10040804000300000000000000000000,0x1001129541595010000000000000000000):=k 9 6 9 0xa5562aa171fa3506a24221add7c583cb4d22dd56ea54d084c269d1c8d68b7ad4d5273919cd356af45f914603
theorem b897:Impossible (0x50040804000100000000000000000000,0x1001129541595210000000000000000000):=k 9 5 9 0x29a208b578acbd5626837f929f67f9138921ba0d51b5384ef794a530e6397da67fa621396603
theorem b898:Impossible (0x10010040804000100000000000000000000,0x1041129541595210000000000000000000):=k 9 5 8 0xa4e95b53874c2c729dc7b2334c53458562b8af37244562a8be2c39c4d466984d6a516a3
theorem b899:Impossible (0x10040824000100000000000000000000,0x11041129541595210000000000000000000):=k 9 5 8 0x1b95db6483a252fd64b449887da2c09bc5c26b1745bed62a3e2bdcc9e4a8cc940b12603
theorem b900:Impossible (0x10040804000100000000000000000000,0x11041129561595210000000000000000000):=k 9 6 11 0x2c688002423d8d43c5234008b92cb363aa44cb25b0394c512c81cc0e28f9d304820944e4a24db2a1099cd458a2ddb4d8e674a671364fd02c5612a33a2c07e3
theorem b901:Impossible (0x10044800080100000000000000000000,0x1001129545515000000000000000000000):=k 9 5 8 0x89ae5f89c44ddae2f608b688aa40076b27bac7261c623
theorem b902:Impossible (0x10044800000100000000000000000000,0x1001129545595000000000000000000000):=k 9 6 11 0x8151e081257ca07c16c3974e4b4025624fd2c128198d2e5736586dbae221389299902d72b214c2ebf560e31af7375234494ca2f5aabaf86c007236cb47dfb9019d623
theorem b903:Impossible (0x10040800000100000000000000000000,0x100112d545515000000000000000000000):=k 9 3 5 0x3120dc41160
theorem b904:Impossible (0x100000040c00800100000000000000000000,0x1011129141111000000000000000000000):=k 9 6 9 0x4a406893e1d392c970a3cf6b24d1f54f5525f0cc22ca5852a0d46e9053182ad6f582ade81e8eb6b91be52b8f106dea358e8b5098d629aa3276a0ab5bd703
theorem b905:Impossible (0x100000040c08000100000000000000000000,0x1011129141911000000000000000000000):=k 9 6 9 0x44a64184329af5824c8f409dbd49cb2321e9733459c40382ab371832731095346c38b65300280b74cab3d0c2cb
theorem b906:Impossible (0x100000040c00400100000000000000000000,0x1011129149911000000000000000000000):=k 9 6 9 0x1e244c1c6b44aa90a26e4441964c5dae1c18ccb281b8c1f3b50e6bd62a35a13bc909164740642b3d06916683
theorem b907:Impossible (0x100000040c00080100000000000000000000,0x1011129149d11000000000000000000000):=k 9 6 12 0x4aa258f720e7cfc0a9d2c8cd355031669b536c0d59a24abc03194d90ccd069e22a6a582998063d024d33c71c98d15ef91ea4a8e7b2850a1ae06c3
theorem b908:Impossible (0x100000040c00040100000000000000000000,0x1011129149d91000000000000000000000):=k 9 6 8 0xa6f9d4fb45364fb4638b712a82010e550880a68374240d52e038672a7d91299ae383b0c6b
theorem b909:Impossible (0x100000040c00000100000000000000000000,0x1011129149dd1000000000000000000000):=k 9 6 9 0x2525426c295c7a920cbc58274d0c146e049a2ac739cd059190518976a0a258a8aab7161842624b594c0d860cc6b
theorem b910:Impossible (0x100000040808400110000000000000000000,0x1011129541111000000000000000000000):=k 9 5 6 0x52da63bcf2f4d3f7306940b52485ae1d3edfe3
theorem b911:Impossible (0x300000040800400110000000000000000000,0x1011129549111000000000000000000000):=k 9 6 11 0x2281e6288b9d28e713648c39313a6d72296fb463ec94e7690a0d283a6837490f3830546b42669f3df26c519a4298b3
theorem b912:Impossible (0x800100000040800400110000000000000000000,0x201011129549111000000000000000000000):=k 9 5 9 0xdaea29066e9ee6eb24b58d08ce6c578830690992d9521de7463483
theorem b913:Impossible (0x100000040800400110000000000000000000,0x800201011129549111000000000000000000000):=k 9 7 10 0x12975753afdceb22ae4d6b751ac472bc15869c628cb3a713588868394aac00214f73e51ac46e91aa5e90d064b7ceeb39b14a4847486d62218d20ed7cf3c85394a0d2eeb14e3dcc19095ae89d73
theorem b914:Impossible (0x100000040800404100000000000000000000,0x1011129541111010000000000000000000):=k 9 6 11 0xfb4ce4a058345f47c378bdde2ce2894e819997ad769f07378bd280a0b3f5a897ed2b4b426635ea05a6ca89dd5280cb996db6f3368992c8e2212eb41baad3d4875463eb
theorem b915:Impossible (0x100040040800400100000000000000000000,0x1011129541115010000000000000000000):=k 9 6 10 0x315e621cdc69d7c7464465fe7cfdcaac92ab60665d120598d1685047e6480b5a70bddfc4b794a08e0b0eb858e1d033c202e64b5e9279907873759cd20d7a7936a6a3
theorem b916:Impossible (0x110000040800400100001000000000000000,0x1051129541115010000000000000000000):=k 9 5 7 0x11fa06efbcd529533d2dd72a19a263c76486a3
theorem b917:Impossible (0x110400040800400100000000000000000000,0x1051129541115010001000000000000000):=k 9 3 4 0x45ba4a1d60173
theorem b918:Impossible (0x110000040800400100000000000000000000,0x1451129541115010001000000000000000):=k 9 6 12 0x2ba78db7487fa5202c89734c03f181f334dac98afa7e783559a2488a294a06495af534fd392d738296f8f4623da623688eafcd00377c0cb9b0d0acce971c3629273
theorem b919:Impossible (0x4100000040800480100000000000000000000,0x11051129541115010000000000000000000):=k 9 5 7 0xaac9152e6e45662b214116c9d18aa9140b3
theorem b920:Impossible (0x4100000040820400100000000000000000000,0x11051129541195010000000000000000000):=k 9 6 9 0x32036a0f1c05581259d196ccdae170861c02fd50b8e765883d182f4a480050be7518b3
theorem b921:Impossible (0x4100000040800400100000000000000000000,0x11051129561195010000000000000000000):=k 9 6 12 0x4ab58a5344cb71638f1019f3d4368d614291fc3c524733e4a5492997055144f64000b56682cd8ab378a100344b325c428a16b25f1c8d41ba483d62ceeb
theorem b922:Impossible (0x1000100000040800400100000000000000000000,0x4011051129541115010000000000000000000):=k 9 6 12 0x8b4c2177c91cc7176aa5c4dd0636f520a592f46381da871f24302d2b748f7fa7085c56ab5245adcaa52a667cc0ee70e90ba96df75f8c5245b594a43183
theorem b923:Impossible (0x100000040800400100000000000000000000,0x1004011051129541115010000000000000000000):=k 9 6 9 0x665ef5514c0cc3d25669063d41f064af5012f25a6f7525f8ed482e64ff1cad5260c6b673516811d711ae0c70af4a059a56aa75c582a63c1e301e8e88b543f77a31c28b3f19f3
theorem b924:Impossible (0x100000440804000100000000000000000000,0x1011129541511000000000000000000000):=k 9 7 12 0x1d5d58b3bb52c7645881d1d5d7c58ec8b1d3d4860df3baf72242df7562f04339e24b711656100e6cbe1a980d158a4b95abf0cf6e90b99cdac85b3f51a87c0d0b6f03b2cc96f5068b9c27ce4339a2c979da98f3
theorem b925:Impossible (0x100000050804000100000000000000000000,0x1011529541511000000000000000000000):=k 9 6 13 0x396d141173b6cb20b4bc9fe5d8f42007e512607226b05f1232b96062c0e6135d5cf8e7e582e0dae0a9cce6d16e3064a156ec3d56903972523e5610305cac4b
theorem b926:Impossible (0x100000040804000100000000000000000000,0x1011539541511000000000000000000000):=k 9 7 10 0x1955728842608486b0afd5a9a755a2465aa46bcc91eac33f3235a5334c16ecf5706e7872d651664dbdc80866cae52cc16882bd1c26086b0e79913d568d609ad11aca801cd569960e1ad3
theorem b927:Impossible (0x100000040880040100000000000000000000,0x1011129545511000000000000000000000):=k 9 6 9 0x106a932b69420d8201a75aa4c6634420518f384c1029b3c58096a933ed7851a5309b0742e1354257e94a08d85d60b81596b2ce18a933a539524f8d46e3
theorem b928:Impossible (0x1000000408000c0100000000000000000000,0x10111295c5511000000000000000000000):=k 9 5 7 0x2d6eb8b69f26087bb412af6cd3315ea23603cd465354e6338e3
theorem b929:Impossible (0x100000040800040100000000000000000000,0x10111295c5591000000000000000000000):=k 9 6 12 0x6aab0a68f3d58abac111150b04a77c0559c2d9823ce0b04898992db7ae0f16f8afaf4f8faba3ae154117d2b311ac4f39b2891d32f1772416449b5530a8d29a56cb07fd7a3
theorem b930:Impossible (0x100000040808004100000000000000000000,0x1011129545551000000000000000000000):=k 9 3 4 0xf9cc88dd56be97a7
theorem b931:Impossible (0x100000040800804100000000000000000000,0x101112954d551000000000000000000000):=k 9 6 7 0xf269023acd204b4c55bbd54831fad55f2f4b39fab96edbae955981c70b27f9ec68b1cb018e53263440bb66a3
theorem b932:Impossible (0x100000040800084100000000000000000000,0x101112954dd51000000000000000000000):=k 9 5 8 0x12c109ccf6a271a709b588a3166ac15bbc4fa3
theorem b933:Impossible (0x100000040880004100000000000000000000,0x101112954ddd1000000000000000000000):=k 9 5 8 0x41b0741a05f8f5518ed9253d518c14147982a53004ae34ac94c028f3014aa771833
theorem b934:Impossible (0x100000040800004100000000000000000000,0x10111295cddd1000000000000000000000):=k 9 6 11 0x5b642c1883cd4ef4056401129b9cdc65fd52124e6c160b659cd3bcd80351a2893ec58c0cb45506765a400b25b3c030f39a6d4a48d1e6038692e73baf4623
theorem b935:Impossible (0x100000040800000100000000000000000000,0x1011129545555000000000000000000000):=k 9 5 9 0x4bb5c4f808906a50908b0253d5f4e01180c948fbadf69b02bcbeb
theorem b936:Impossible (0x1000000000050804000100000000000000000000,0x101011129141111000000000000000000000):=k 9 6 13 0x39beb2cdcfaa259802a30b372c820ae52828608b26b072bc4b2479ae5870785a8c724a92f18737da1789500e326aa6b5a78ac17b82dcc172eab89eb
theorem b937:Impossible (0x1000000000050800000140000000000000000000,0x101011129145111000000000000000000000):=k 9 6 8 0x112e378650978a8b58e94c152bc1159a96536878b6a258e687998787898d4b966235972b694b65a18b3
theorem b938:Impossible (0x1000040000050800000100000000000000000000,0x101011129145111040000000000000000000):=k 9 5 7 0xc4dd7d5e4ea88d9aa15813d502b211c543
theorem b939:Impossible (0x1000000100050800000100000000000000000000,0x141011129145111040000000000000000000):=k 9 6 10 0xf5a6c0ae02722bcfd6236738322026caf916e6cfd2c239a9729e252118a0e2522cda250b8896743
theorem b940:Impossible (0x5000000000050800000100000000000000000000,0x141111129145111040000000000000000000):=k 9 5 8 0x648823e2f4ef222abe387073e952fd22c3ac4e93516c6a78d7c463
theorem b941:Impossible (0x1000000000050800000100000000000000000000,0x4000141111129145111040000000000000000000):=k 9 6 11 0xebe3d7866038834781ccaf32779a54b61b6dc00104ba0c923810e568632b8b648d625be67936694903c01227c3538669e2d66cd1a026a6630e7a8d3964db
theorem b942:Impossible (0x100000000000050800000100100000000000000000,0x1000101011129141111000000000000000000000):=k 9 6 11 0x49101774997621e3b73550426b256a7c3c4910831ee41284c126ccb6c17c4a169a248997191d0c9429873
theorem b943:Impossible (0x100000000000050800000110000000000000000000,0x1000101011129141111000100000000000000000):=k 9 5 9 0x9227fa33f2d5a60434c7142976aa712c543baa569ed053
theorem b944:Impossible (0x100000000000050800000100000010000000000000,0x1000101011129141111010100000000000000000):=k 9 6 11 0x1aaa3dff2fcda8ec026637ce4941bb7a9bdc9ac95a9f0cd2a78831d4de00a9f2009873c428a7a85a68d81e011cb
theorem b945:Impossible (0x100000000000050800000100000000000000000000,0x1000101011129141111010100010000000000000):=k 9 5 8 0x11684d18db2ad192e5b24284ba2e66fb5168502b2db45ed35499f82d1c812b5c29973
theorem b946:Impossible (0x50800000110000000000000000000,0x101000101011129141111000000000000000000000):=k 9 6 9 0xb9a5b5b8e5959ed726e70c542bf370e6c949b79b6e327eb49f9f7375998f26e5390ac3d952fd94569b25da614d6988d02051f6a97cdd9214da64aa7f9f342cf6b
theorem b947:Impossible (0x10000000000000050800000100000000000000000000,0x101000101011129141111010000000000000000000):=k 9 6 10 0x16a09bef547ae6a8ad5ea6809a8da0a169b26802429fa9af8a1a8dcbc48813f5409ee408f5d4da229b4722027b5aa72b54aa509e34712aaf88d85b546b4f4b
theorem b948:Impossible (0x50800000100000000000000000000,0x10101000101011129141111010000000000000000000):=k 9 7 11 0xcaf4135400d51c36a75368b822d53d013dadd6f66a9b5bd285a64ad5c0685039aa72b49af5ea6af51adc95a98532969ee506f0a1ea813dae33246038f493426f0c9439c7b4d8b1a98e7894664c733a9aa0b98b169de6f4b
theorem b949:Impossible (0x100040c00000110000000000000000000,0x101011139141111000000000000000000000):=k 9 5 7 0x368528065a41bce419c3fad4a196ed37c8e9eccd943
theorem b950:Impossible (0x100040808400110000000000000000000,0x101011139541111000000000000000000000):=k 9 5 8 0x1f6e3a50414c7396759f2f1eced2e4d3ab1f6d9675bae8561b3
theorem b951:Impossible (0x100040800400110000000000000000000,0x101011139549111000000000000000000000):=k 9 6 9 0x6942f6a2341593be13679494d86cb3d86cacdd1d68353b9d32bb67135926385598106d4232a0f463ced7d64b13a00244a170da83566e97209c36a0f4763
theorem b952:Impossible (0x100040800000110000000000000000000,0x101011139541511000000000000000000000):=k 9 6 9 0xd225c1706081ece49e3b3196893d1fd60a379961fc0b2ccb9a2db3a51a96836a6ad38785b99656dcac2bf5b9a2da0b82c330aae72c51853
theorem b953:Impossible (0x100040c00000100100000000000000000,0x101011139141111010000000000000000000):=k 9 6 11 0x128d28d71c019f594d06ecc606ddc700551a97597e3b0f6ad2ab86e0c6a8c142b22e15088990cc52e68aa45a692cd56bd2d08bf0c2e6aa0798566836743
theorem b954:Impossible (0x100040800000100100000000000000000,0x101011139541111010000000000000000000):=k 9 6 11 0xf2943a13fd129d296c951ebb494a945273bac15601684478634eef92e5534adf2d42e2cdbad925ca66b4fb2d49e0e539ad38743
theorem b955:Impossible (0x100040800000100001000000000000000,0x101011139141111010100000000000000000):=k 9 6 10 0x16b8a516b9f3828d94eb353bcc61645d4a690b92c0a7eae734b0e1419fd32a25c6a14bac9f1cea1069d0729cf8645813
theorem b956:Impossible (0x100040c00000100000010000000000000,0x101011139141111010101000000000000000):=k 9 6 13 0x99ae69a3a1365a635e979f9eec3a1b331b00485c618745a18a8f08b72c13235523d46897251f550982e1e81b3aca0a3e02291eae051cf36523fea8220ca3ea64f83848b71a73
theorem b957:Impossible (0x100040800400100000010000000000000,0x101011139541111010101000000000000000):=k 9 7 12 0x16a978f0f6e0f170a3ce7cf948aa9ba4828e1e29d7c57678a9554cb22900222aeb24ab702d095eaab1cfa0460dcbd270a8c539e999647b83f58094b8d2b1c9274f240460d245a1311a83171f13badf357f0c36e9c8958e7c1a73
theorem b958:Impossible (0x100040800000100000010000000000000,0x101011139541511010101000000000000000):=k 9 5 8 0x14981383146e9d18271238c1c8d4232d56e4b5da6bb3249acf351853
theorem b959:Impossible (0x1000000100040800000100000000001000000000,0x101011139141111010101010000000000000):=k 9 6 11 0x6652b4e65609235e656b8530bf1fa5231a6d0be69ab1cf174b82dcf06a171114b4d4b2b64fb311a012fa66036743dcc285706a679ae679a1ecd15e819591acd9813
theorem b960:Impossible (0x1000000100040800000100000000000000000000,0x101011139141111010101010001000000000):=k 9 6 9 0x6642f3c85352855286d5c6a4d4d9395ae52914814bd9d0c46d0523ac1215c0d22dbae027d99d013
theorem b961:Impossible (0x100040800000100000000000000000000,0x1000101011139141111010101010000000000000):=k 9 6 11 0x11a77852a6f047e90085e71285a7436552dd6f1c578a461dc76a8c0adf28451a92cda1813
theorem b962:Impossible (0x40804000110000000000000000000,0x101111139141111000000000000000000000):=k 9 7 13 0x65c250a965f67fcf66c9e04f364bc1d32c82d168040140b4df2bf0e88c9e62be139873f505a221be71182a0ec7cbe115cb02c26d081e937554c96a983b962ba44e78eb9aa42b4ec32b
theorem b963:Impossible (0x440800000110000000000000000000,0x101111139145111000000000000000000000):=k 9 5 8 0x1736b9adc12a41ce5f15cc86e225beda1dd60279f8d3651dcb
theorem b964:Impossible (0x40800000110000000000000000000,0x101111539145111000000000000000000000):=k 9 7 15 0xcc87784cd7c3d4c9a7923135ed799dab93b214d802cd404d71aed74190d6569625a3808e2a35e162943c53a9811d9c102fac53a4318dba5e21a85cf02dd4c08f9984d3a311c364f714d9e0708c98f59dae16591195e9743
theorem b965:Impossible (0x1000000000040804000100000000000000000000,0x101111139141111010000000000000000000):=k 9 5 8 0x65e2212a94952ab786c90e694f14c82b6caf389b95543
theorem b966:Impossible (0x1000000000040800040100000000000000000000,0x101111139145111010000000000000000000):=k 9 5 7 0x2f2935299435e3c43565be646d214765ca3075daeb1a804f4b
theorem b967:Impossible (0x1000000000044800000100000000000000000000,0x101111139145151010000000000000000000):=k 9 4 7 0x48aaf37cf33139a99339b477acd46b
theorem b968:Impossible (0x1000000000040800000100000000000000000000,0x10111113d145151010000000000000000000):=k 9 6 10 0x1469a6ab5da742ccd357e96690267366839b99735eb1cf10b0ef7da6cf4ba1dad3fd26e0d5aa1af3e29e719021a7ab5e004ff2f5436a78a35a5a9e6697150f2b
theorem b969:Impossible (0x100000000000040800000100100000000000000000,0x1000101111139141111010000000000000000000):=k 9 6 11 0x126b66860904813366935d68e84fc9b674e643474cb43022f395c231470271613780173a65a65d5a813a1a971b4851d930d0c29758280c08a3
theorem b970:Impossible (0x1000000000000000040800000100100000000000000000,0x101000101111139141111010000000000000000000):=k 9 6 12 0x1d3a06976e9c68e84e79d3fd785851952bb652b8d674a5c6548d9f1c6dcaf55a9d0d56813c9acad4e26a0a20a6a3
theorem b971:Impossible (0x10000000000000040800000100100000000000000000,0x1000101000101111139141111010000000000000000000):=k 9 6 9 0x95e896e9e35992d1c1204c49a9ca752a48155a97aa8c29daea6c7859e42bb644fa650f2b
theorem b972:Impossible (0x40800000100100000000000000000,0x1010101000101111139141111010000000000000000000):=k 9 6 11 0xc1aa4c1aa368604e2049d296a359824e8c0d7868cc6175b65b97038a4a02982587e4c96b460595aa4295b4b94325e06009b53
theorem b973:Impossible (0x440800000100001000000000000000,0x1000101111139141111010100000000000000000):=k 9 5 7 0x3d7d6d37ebeba4da9a4d72f069b28e0d1eebc4ea800f554809cf3
theorem b974:Impossible (0x40000040800000100001000000000000000,0x1000101111539141111010100000000000000000):=k 9 5 6 0x1f294c2d502359e649b1a4e860973d521c94d0e79813
theorem b975:Impossible (0x40800000100001000000000000000,0x1000141111539141111010100000000000000000):=k 9 6 9 0x54a925311a6502c269b08743a51a026c94ae7404b2daa4e996c013ae93a181269dad72cac5cc88f0bf5b0404b9785c14b02433
theorem b976:Impossible (0x100000000000040800000100000010000000000000,0x1000101111139141111010101000000000000000):=k 9 6 8 0x1489f0424d401b312e136e84026ebb4a27d0114b655ee8b968434fd29614d73aa6354b026a3
theorem b977:Impossible (0x40800000100000010000000000000,0x101000101111139141111010101000000000000000):=k 9 6 11 0x353004f5f535d4629112b53d67d01375d63532942971b7c09de94804ea277acacf21c81a80a66bf4f78530b
theorem b978:Impossible (0x40800000100000000000000000000,0x1000101111139141111010101010000000000000):=k 9 5 8 0xc5442985e69f01378053867f942711d78baaf37572f8a86097be1804c36a0a385008a3
theorem b979:Impossible (0x50804040010000000000000000000,0x1129141111100000000000000000000):=k 9 7 12 0x5c89fea8680e86b0dd68681f99a2603047884cd7470332c31add6c2a607db42f710b44bcaf180659aa9d112dc4b333efd212030ca74cd520a31a060d8da09ab4f2b3581b465ba81d1746ea55c06194d068a07d1259961d276a07e3
theorem b980:Impossible (0x50804004010000000000000000000,0x1129141151100000000000000000000):=k 9 6 10 0xaa6414e43ca13a582666c80664e33c9734da97e5650d6cb3af437421136a56536cb62f1b272789b22e683
theorem b981:Impossible (0x50804080010000000000000000000,0x1129141155100000000000000000000):=k 9 5 6 0x14042b03501f572900c3c62b649480c6b
theorem b982:Impossible (0x50804200010000000000000000000,0x11291411d5100000000000000000000):=k 9 6 10 0xcc81e66996501e99e640ee0ebfd3919680fab0c341bae51e586794271e96885f4933debb8fab
theorem b983:Impossible (0x50804000810000000000000000000,0x11291413d5100000000000000000000):=k 9 5 8 0x146817aba52a91ca4fbe92b3592d19ab0c14be92b4e0683
theorem b984:Impossible (0x50804000210000000000000000000,0x11291413d5900000000000000000000):=k 9 5 8 0x1a5369ae6274b45cbf71b49f74a67bd5b478b333646cf490793426911b9cd6e50b16653
theorem b985:Impossible (0x50804000010000000000000000000,0x11291413d5b00000000000000000000):=k 9 6 11 0x14358f33c04eb4de9347b8d2d06d978f1365d5fd6eac54cecd976569e974b25e3ea42629064ac781db23c58ca1e60474e86d4ea1d99025acaa4b96cb62e86d97d683
theorem b986:Impossible (0x50800040014000000000000000000,0x1129145111100000000000000000000):=k 9 5 7 0x1d4f3c36b44c528d943935c26f96a097947903cbdac6b
theorem b987:Impossible (0x50800044010000000000000000000,0x1129145111104000000000000000000):=k 9 6 11 0x86980c9afcc99a65e589d94eb8ae8e4b3365be60af9635d0d0386d9ae55ccd11817199ef7c3e5ad3e0d3b5a7ce1d0d121d3151221749cadc743448a3
theorem b988:Impossible (0x4050800040010000000000000000000,0x1129145115104000000000000000000):=k 9 6 8 0x61b7427029af88d76d8270e39e5b2df224f0e39e34f815ed64b45bcd2527ce08ebb575d0d9a4b05904066e3
theorem b989:Impossible (0x50800040010000000000000000000,0x5129145115104000000000000000000):=k 9 6 13 0xeb45640138d462e3b32dd682451c1375658667ddcbacc075ae06b2999091126734f53cf9a92c09803e7c0c06b30d3759960a24cb3683611a7194cc84904f6b
theorem b990:Impossible (0x50800004018000000000000000000,0x1129145151100000000000000000000):=k 9 6 11 0xa586d37362b348e9a375336687c71f0d869f72fca49235b23728e6491df812e9c986dd2953a38c8f697064e163b8ed3a6e411f2903ae536c8b9b9146959ad9581b2b911649ca3988c6b
theorem b991:Impossible (0x50800004010400000000000000000,0x1129145151108000000000000000000):=k 9 4 6 0x2d23425d085341bd33a836d2769e9623
theorem b992:Impossible (0x50a00004010000000000000000000,0x1129145151108400000000000000000):=k 9 5 7 0x5e5c06d23c851c2f128c1951abd0e81b52fe2318ac9623
theorem b993:Impossible (0x50800004010000000000000000000,0x1129345151108400000000000000000):=k 9 7 11 0x4e52fa5b077c2f56fb5c2b732d769b3092c12ee90e68e769c2f2c7186d5be6998c470a6580a86b95480dd6ba8d6c8e36e10d698d586588e09e66c8cf010668b81173421a909638dc2fa00acbcaa532c4603
theorem b994:Impossible (0x50808000410000000000000000000,0x1129145155100000000000000000000):=k 9 5 10 0xc46692a1f35a5ee4d9d6d8e23301e25f80ec47c460b321b15a0
theorem b995:Impossible (0x50800000410000000000000000000,0x112914d155100000000000000000000):=k 9 7 13 0x5d3d180721b15a0749801140ce9365d9845f7334e1847059b2b85b220002cda41a2df2b423667348bed1282a5238e342cf9a4d94b8e9294026ad3e38ec9c552f109373c4c07a588e1541f7c5812966cf844f6a5680cad1983
theorem b996:Impossible (0x50800008010000000000000000000,0x1129145155500000000000000000000):=k 9 3 3 0x30d753e68c
theorem b997:Impossible (0x50800000010000000000000000000,0x112914515d500000000000000000000):=k 9 7 10 0x3af1696d38bc90de2292cbfac0f8933cc5842f0bc46b65fd74ae34b8b6906791619206183344ede17de40216d41301ae56a7b65982d9745b58ac8dced6859b384a16d383e6a35c79e0a67d9511131591d485e9623
theorem b998:Impossible (0x10000040804002210000000000000000000,0x1139141111100000000000000000000):=k 9 6 10 0x76d1ea34636a35094c75ca64bc0898419bb1dccdda62806361365945ee77bfd3d9d5345b27b122dd14999f40bb16cd97940b8db63eaf074f73b56936050c6f2b
theorem b999:Impossible (0x10000040804000210000000000000000000,0x1139141113100000000000000000000):=k 9 6 9 0x695084c42ba30b8a6ce0fd64b97037cbe139b66abf24f9e2db381d0da2f43609d841a961b56fb25a54b4023
theorem b1000:Impossible (0x10200040804040010000000000000000000,0x1139141111300000000000000000000):=k 9 5 9 0x2a6ce9473d66e0d5e573227e2b3e119c2578892d140b
theorem b1001:Impossible (0x10000040804040018000000000000000000,0x201139141111300000000000000000000):=k 9 5 9 0x1d729d64b940946eba3e532d2b14814900c94c846cbb52ba7b1c950d02cab
theorem b1002:Impossible (0x10000040804240010000000000000000000,0x201139141111308000000000000000000):=k 9 4 6 0x45b9554cc99fa5baad6e9b1e3
theorem b1003:Impossible (0x10000040804040010000000000000000000,0x201139141311308000000000000000000):=k 9 7 11 0xf54452e4c79b10646ff005fd454aa5e3c952ae2996c6578d1ba64b07449606e8986733e0860f83a60f8466e92a92eb7bdc1ae3f8f55acaf46195a02df98ed9245b5933d8f3acb9314af07837e178427f44b15a73
theorem b1004:Impossible (0x10000040804002018000000000000000000,0x1139141151300000000000000000000):=k 9 6 10 0x654563f81aecd515499a91372caf074e556b47c9ec9d3fab49b3a6d1765c392fb2c5c00b
theorem b1005:Impossible (0x10000040804002010000000000000000000,0x1139141151308000000000000000000):=k 9 6 10 0x5a78f27f2d9e9747eaa3404deae8bfac868575e43699f875a14b9f1d30cf68bd5e2699aa93894588ea6d30f22527817564374010d7ca8cf1e1213
theorem b1006:Impossible (0x10000040804080010000000000000000000,0x1139141153300000000000000000000):=k 9 4 5 0x7274f87fa9d1585ccf223
theorem b1007:Impossible (0x10000040804200010000000000000000000,0x11391411d3300000000000000000000):=k 9 5 7 0x1aa1c193ca94456646b4cf8a753a7d20f8b
theorem b1008:Impossible (0x10000040804000010000000000000000000,0x11391413d3300000000000000000000):=k 9 7 10 0x199b0a48bdeb88d94e970fd1710bf1259d00b06c1f4f87b67eb0cc94002cc8f70281a3418650f8515f175972171086463d95a27d962a2e95a10d6cb41c25dc96c1921d0925929d38ac4b
theorem b1009:Impossible (0x10100040800400011000000000000000000,0x1139145111100000000000000000000):=k 9 5 8 0x75d10c5180a2cda26c974ccc2db2b993c094b6c98c28f99642901b3
theorem b1010:Impossible (0x10100040800400010000000000000000000,0x1139145111101000000000000000000):=k 9 6 10 0x64966c211b47f3761a1479a2f69c2669fd311aa459307ccb376d3e7f3f6789ad172ae4419b3450661592d384a5a03af1412912207a605a32b
theorem b1011:Impossible (0x10000440800400010000000000000000000,0x101139145111100000000000000000000):=k 9 6 12 0x18bd8a36eed9e3d3858998f13eeacb603194098bc53375f057bc4b13eac9b344342f97af8bd46a0dcb
theorem b1012:Impossible (0x10000040800400010100000000000000000,0x101539145111100000000000000000000):=k 9 6 10 0x4644108bd73f48385bc99a6159a5ab924393d32f4f418c2f26d70d6bf72bc6cc193de908161cd934475a178c2847a67910a7a0d1b24e9d254f02f2b
theorem b1013:Impossible (0x10000040800400010000001000000000000,0x101539145111100100000000000000000):=k 9 5 8 0x5b093cad6eac5c562046312d9315134098bcacd3c40b74724630b
theorem b1014:Impossible (0x10000040800400010000000000000000000,0x101539145111100100001000000000000):=k 9 6 11 0x164f90b609f579522c9b312da16c36ebe90e1514259a788c6176ab34cf7ced679c207a2d9710831b0de1a17498589480b72dd56a142e2b2b65b6765b9598c2dab
theorem b1015:Impossible (0x10000440800204010000000000000000000,0x1139145511100000000000000000000):=k 9 6 9 0x4cd001b42f525acca2933e0e69b299c22c7a7ea3c32f9215cb0c6736d659ccd166935da2c3ad118ffb0586cd0b
theorem b1016:Impossible (0x10000440800004010000000000000000000,0x1139145711100000000000000000000):=k 9 6 11 0x5aad1900a52a5e6ca09dad131dac401a0d10629e99321274a831ac10da63467bdf1094bc115e256f30c51b56695ef8b4909940186d5bd06898400cc13a188afeb
theorem b1017:Impossible (0x10000040800004010100000000000000000,0x1539145511100000000000000000000):=k 9 6 10 0x840226e94f00806b64a00a8da402ba80664237544468a132add362d4ab8acb26a0455bae8e1c2eafeb
theorem b1018:Impossible (0x10010000040800004010000000000000000000,0x1539145511100100000000000000000):=k 9 6 10 0x6446f172a0168af02ed70164abb2d14af35453180f02e50e0346caac65d1bd0c196233544bf00be4c0d12a78032805cc5708c849ae6940664231db45d2f0164b911a0c6b
theorem b1019:Impossible (0x10000040800004010000001000000000000,0x10000001539145511100100000000000000000):=k 9 6 10 0x8de3cd5eba274e4973038585ce57a3f1b2c3a1a18c46b97206d2a402e6d91271b6c80e642346c8420c6b4517ebbda95e9ec6287478bbb14b1ae9207625a2ac0b
theorem b1020:Impossible (0x10000040800004010000000000000000000,0x10000001539145511100100001000000000000):=k 9 6 9 0xc714044ce689d29ca7882701fd5cd36171b2a494e090a10400fea72838f028536a920018d61b7eb12df33
theorem b1021:Impossible (0x10000040800040010100000000000000000,0x1139145515100000000000000000000):=k 9 6 11 0x25e0cba5ceb6beceb1390453f061a1cd0b09a65c5e1326f93211ae59b990ab352bd468fac89f0d13c50cd350e71cc5215e5719da2be112004232a92030c6b8c8d4b71a0395e8f0b
theorem b1022:Impossible (0x10000040800040014000000000000000000,0x1139145515100100000000000000000):=k 9 6 9 0x6670fa678ccb2f33b2ccb97b56358cd6678656bf2b118cdca02e96dcd16dfb195a6e1795ed609924bc5cd227b4a3
theorem b1023:Impossible (0x10000044800040010000000000000000000,0x1139145515104100000000000000000):=k 9 5 10 0x1d6f2e558524006e8d86ab2774358298d409c7a6b34d4eb92f6b
theorem b1024:Impossible (0x10000040800040010000004000000000000,0x113d145515104100000000000000000):=k 9 6 9 0x1950f05b95e6798ca4472ca9a605c2d1bc8b84de085c33c1ab53341d269cb9a9c0e685a8cd3c7349138e32d92bda806b49a8f6b
theorem b1025:Impossible (0x10000040800040010000000000000000000,0x113d145515104100004000000000000):=k 9 6 12 0xa5a734ef0e29c6b6cbacd669d766bb9d1e4b9eb37ca9c6b7b5badda454e28ed6b3b5cd013251c30eb7ca9e5992873252e644e6689c08668d7b4e58cde014d78a40a69ed0cd0a9afb5f4f2b
theorem b1026:Impossible (0x10000040800000010000000000000000000,0x1139145555100000000000000000000):=k 9 5 7 0xdcb1c6f06e89e2b398faed66b82a06ae1605cdaf72c34b2acb2246183
theorem b1027:Impossible (0x100040804040010000000000000000000,0x10001139141111100000000000000000000):=k 9 7 10 0x337b3949443aab1091669114a821e9a30cb0c8ae571aec52df632b30b9996cb95b561959b948187cd0d761d995f42a98cc65be320cb4ab8d785a411b58794e3255c690492d333c196a3
theorem b1028:Impossible (0x104040804002010000000000000000000,0x10001139141151100000000000000000000):=k 9 4 6 0xd36abe1739b446ce5580b70ad33e1a6f56e3
theorem b1029:Impossible (0x100040804002010000010000000000000,0x10005139141151100000000000000000000):=k 9 5 8 0x11a69a678ea427ea55feb808e36e5771d0df08534c3
theorem b1030:Impossible (0x100040804002010000000000000000000,0x10005139141151100000010000000000000):=k 9 7 11 0x5ada3ec8152b32059e4d42e162e05b6cc32e152b85b2eb9c2c26a17065c2b04acd5884a9599517f4e170640a81c5970b07095ead7652547a37aba2cd998d76286550eca2ecbb65b65c1050958d3
theorem b1031:Impossible (0x100040804200010000000000000000000,0x10001139141153100000000000000000000):=k 9 6 10 0x1d2878c99e54fa9148f60abab46650bc196e30dacb4cf9054d550babf1830cc9c94a906c3
theorem b1032:Impossible (0x100040804000210000000000000000000,0x10001139141353100000000000000000000):=k 9 4 7 0x43a721a35f558a551ca85f64918583
theorem b1033:Impossible (0x100040804080010000000000000000000,0x10001139141353300000000000000000000):=k 9 6 10 0x12af433c2a546b0485757e2968d28919a4c2e52547ae99c3cc81345018b91a33a38d17c4894857643a2656a8b92bf3802cd5559973
theorem b1034:Impossible (0x100040804000010000000000000000000,0x100011391413d3300000000000000000000):=k 9 7 14 0x235c924f484d6c5674c0894123df0b62328a06a92fb2c3d8a3255ccb0cf54574fb252a152a0f30b8708a9d523c4b171992439966b62b8262a87d3993a70b2a0a6c8b835f52166b628b8ccc5478878acaf8b
theorem b1035:Impossible (0x100040c00400010000000000000000000,0x10001139145111100000000000000000000):=k 9 6 11 0x117c030cf8a103689d09bcccb74b12b26049c1365fa72211c593b4cb7fa7b0686c0af93c7e906df6524c4733668325a5cfc680df241785bfcfd9c4d82ee434eb25cd4b
theorem b1036:Impossible (0x100040c00040010000000000000000000,0x10001139145511100000000000000000000):=k 9 7 13 0x46d0a0084618d252bbac66a5f94b26f96675b638140cc7bb0c711c0a2240ac9965346b8d74b9c29d794c66a1018cc1267cdd6b88e0565006f02240c66f935197a5c2c1086594124738413
theorem b1037:Impossible (0x100040c02000010000000000000000000,0x10001139145551100000000000000000000):=k 9 5 9 0x6349a4e50d9e920eb26dd180c102cef304f10aed2cc3bf290a5603
theorem b1038:Impossible (0x100040c08000010000000000000000000,0x10001139147551100000000000000000000):=k 9 5 9 0xaa736c94a83067792cda48cb4e5351ba4cc4ac76d9603448a4dbb31c6a3301893
theorem b1039:Impossible (0x100040c00200010000000000000000000,0x1000113914f551100000000000000000000):=k 9 7 13 0x1436e258615d2a9f8382571c10653604968615ce015a1749d38a579558e4e8bdfc76086c105814844305afc81bed5e527c99874d83916b32d16a815a4ae03e568cbb291c8da3ccba6a32e849ae6cb0186da4b0cf35cce863
theorem b1040:Impossible (0x100040c00000010000000000000000000,0x1000113914f751100000000000000000000):=k 9 6 10 0xaca106d5bf4e04c02b4541b4d5bcc67963ed6399d10e243cd29f3d242769619260525981424e568b18635833
theorem b1041:Impossible (0x500040800040010000000000000000000,0x10001139545111100000000000000000000):=k 9 5 9 0x75b343bc326543d9a24f394cc8b9acd1af92851710bf9e24899f374fb785a075e968c
theorem b1042:Impossible (0x100440800040014000000000000000000,0x10401139545111100000000000000000000):=k 9 2 3 0xf5138d7
theorem b1043:Impossible (0x100440800040010100000000000000000,0x10401139545111104000000000000000000):=k 9 5 9 0x52fc48d7f61d23f4e4b94b91025f4228d762341bb3102b33ca5f14c3
theorem b1044:Impossible (0x100440800040010000000000000000000,0x10401139545111104100000000000000000):=k 9 7 14 0x8924837f2fc691198979d344884a92c0697309f2d3eb6e970af0572d332085b33b3e3ac9960a5e75d12f4f131525b0ca7e34e8169d3d85ce867cd15eb94d66533215932d15e857a98412ffa9a1aca624b9bebe78d3a1c13
theorem b1045:Impossible (0x180040800040010000000000000000000,0x10401539545111100000000000000000000):=k 9 6 8 0x59756e6ec32fe34b87535e31441af348e446dcf2b84c5e21af32ed3e018adf17a7240543
theorem b1046:Impossible (0x1000c0800040010000000000000000000,0x10481539545111100000000000000000000):=k 9 7 10 0x56466e968b54f4bbe26dc671d0d1220cd3e70b5ce00880ce12b42c56265e9dd60accf9244466dceb2940364f8184e8fecb5968331ac2e26998abbc66f0f60395e968c4a603687fa37c93980d72d6b21b87e0dab
theorem b1047:Impossible (0x100040800440010000000000000000000,0x104815b9545111100000000000000000000):=k 9 6 11 0x54a9c9621e3d24bc1a891e6b5be47bb978b4f24e87bb51aefcb69b6de92344e0f3fac53a6ade9da608d474f06d966a92c8608f74e39786ce978566aa21e9fa9d3c4f892eab
theorem b1048:Impossible (0x100040880040010000000000000000000,0x104815b9545511100000000000000000000):=k 9 6 12 0x19a89f2560b118499a21a159116b05aadb9da454871fcb0b2b4cf1df257830f98539306530506093070f2205256d5a2652e42e61f1c9a0a4ad86e135e990201e5345803049bb3
theorem b1049:Impossible (0x100040800040010000000000000000000,0x104815b95c5511100000000000000000000):=k 9 5 8 0x1ea7589c2f15f3a594f15af3acaca6a1d2bb4e11d41ed274b4c12bcaaacab
theorem b1050:Impossible (0x100044800400010000000000000000000,0x10001139545151100000000000000000000):=k 9 5 9 0x52e1c18c442e993a0631106b9f024e11231017a0f38bfad7295e0d4e879973
theorem b1051:Impossible (0x100040800480010000004000000000000,0x1000113d545151100000000000000000000):=k 9 5 10 0x136aed9a6998aa2d5603118ebc68a884d7224d73c4e3
theorem b1052:Impossible (0x100040800408010000004000000000000,0x1000113d5451d1100000000000000000000):=k 9 5 9 0x2658beb4e593a605cabc5ab2fa2a3d304eb8e50a43168e480b86e971f5e3
theorem b1053:Impossible (0x100040800400010000004000000000000,0x1000113d5451d9100000000000000000000):=k 9 6 12 0xa6967c685775d90f899ea35ae335b2731f59242b4f6054cb953a553148d629322a7d483e2d322a679ad9198427b9d3e2b94cd28927b4c570a63fafa6d97360674b41b13
theorem b1054:Impossible (0x100040800400010400000000000000000,0x1000113d545151100000004000000000000):=k 9 5 10 0xadb0bfde668d3e85c72cd6e9c65659bcc95f6c18f1ae32e67cfc68d396e57a586ddafd34b99b3
theorem b1055:Impossible (0x100040800400018000000000000000000,0x1000113d545151100400004000000000000):=k 9 5 10 0x56d7c893c68d38b8506659bb542a27d5d42a5387d301aec43c69d272bd2d66d17ba4a1b3
theorem b1056:Impossible (0x100040a00400010000000000000000000,0x1000113d545151108400004000000000000):=k 9 6 9 0x18b236c887e2cd63d959acdca3ef9943f5935a598d106cce99a8371228d62725db74b87dfc6e964936663
theorem b1057:Impossible (0x100040800400010000000000000000000,0x1000113d745151108400004000000000000):=k 9 7 10 0x6a77e2b595317abc4e01e567c70a0ccc769a2f294511a53b0e2ead294b53ef6ba5b8e5224baf1b1ef332c36cd3eb327df49099afd5176a57d35c628bd80661b4eb2e7692cca4a4f0dc83dd6e2cd42cc1f371d93
theorem b1058:Impossible (0x100040800000010000000000000000000,0x10001139545551100000000000000000000):=k 9 6 10 0x8828d60ded485806093eb39bc742ee4fa39bc77220cd45bb0e16cd312fcd739441c02e65598d42f44246183
theorem b1059:Impossible (0x10040804000010010000000000000000,0x10101139141111100000000000000000000):=k 9 6 11 0x25280cf86cb4a21a740ef45e50a9b1c516571689cd2a702170909e0c97081374909c62312
theorem b1060:Impossible (0x1000010040804000010000000000000000000,0x10101139141111100010000000000000000):=k 9 6 11 0x3962f95ccc57c5c288cb221870b2732c184dea6531d1814196e34584ae386f372b2c150511b78439a570b9580d46fd0688716626c8067372b12c126df28135cd0b
theorem b1061:Impossible (0x10040804000010000100000000000000,0x1010101139141111100010000000000000000):=k 9 6 8 0xe905c1964c8474049b3c017c754c4d9e02434db9b65b835db3c06bb57c9ae6d97660b830839f33
theorem b1062:Impossible (0x10040804000010000000000000000000,0x1010101139141111100010100000000000000):=k 9 6 8 0x257818dae3960aa58b76799ae666b82ce96f3342f32f5db295827c609e18d315f26ca7329b9b429c61cdd979c0e10bcc85f0971e14250b8603783950db9cd3
theorem b1063:Impossible (0x10040c00000010000000000000000000,0x10101139145111100000000000000000000):=k 9 6 11 0x38d31347dc96796be59734a64d87cb3a627cadada0390148cc132759a0372df3049ae2931cde682c3e6a94a6c3448d874d0b
theorem b1064:Impossible (0x10040800004011000000000000000000,0x10101139545111100000000000000000000):=k 9 6 10 0x31207fa5cd884092f01fd7969b60201be17269b50e97f170d96d5e2687d21ea345868b0c80157f4e3
theorem b1065:Impossible (0x10040800004010000000000000000000,0x10101139545111101000000000000000000):=k 9 6 13 0x63f4d7f9665c78c7772317d6928e4b8c46dab8db9b0dfa71cccf9e2e0c42c1325702cd86d8babcfd6e10799852b019d3470a082c1ae6c47085875e5253
theorem b1066:Impossible (0x10040800400010000000000000000000,0x10101139545115100000000000000000000):=k 9 7 10 0x6288d7a6235b9b0d7195e94d705ae1439ef973e92842f3334a4811871b7361bf4e273f585f333e6f987c7d97ceb3f2ae3842ed2e10b2b2536f0a7cdcb3a78a87b2a8704ae59f385cae966985973
theorem b1067:Impossible (0x10040800000010000000000000000000,0x10101139545515100000000000000000000):=k 9 4 6 0x1668927295acd4a067ca644e02a5655e0
theorem b1068:Impossible (0x40804000011000000000000000000,0x10111139141111100000000000000000000):=k 9 6 9 0xa6c06603b2c2961912d9299910059d9132d415e0cd45b9e70679c26274354e052a0a3
theorem b1069:Impossible (0x40804000010000100000000000000,0x10111139141111101000000000000000000):=k 9 6 10 0x3670e2469d1857cf28e94ac06f6519aa7e57234719b2b1b7364bb3bc8af10d7eb85830e70db08452d25f64a3
theorem b1070:Impossible (0x1000000040804000010000000000000000000,0x10111139141111101000100000000000000):=k 9 6 10 0x66ad553290ec0cde0d59ae579ffc52127678b3de8fb24a0e68a035d8858297a96a32cc12d68b36e12a1743
theorem b1071:Impossible (0x40804000010000000000000000000,0x1010111139141111101000100000000000000):=k 9 6 9 0x52edf155ba3039825462993a9385ad3258d93c42306570bf42cf2d143452bd16863519e08b23cad1a2cf73258e69b73
theorem b1072:Impossible (0x40800400010100000000000000000,0x10111139145111100000000000000000000):=k 9 5 9 0x6e128d64c2a9733f2c4993859ed6acad29b28902c951d8f2cf6a1ea5959d3
theorem b1073:Impossible (0x44800400010000000000000000000,0x10111139145111100100000000000000000):=k 9 5 8 0x6d6bfeac06dfa6e735e55c854f1a5990bebe3d492980db037d9173
theorem b1074:Impossible (0x40800400010000000000000000000,0x1011113d145111100100000000000000000):=k 9 6 9 0x3dbe4a73ae4bc494f66aedf0a372366735cf3401ad5f6d424a6035c96479161e4b36e32e70b0436351d3cae934931f37ccb93574931e5eed3ae941efaed8262c39a95cb885a8c4b
theorem b1075:Impossible (0x4000000040c00000010000000000000000000,0x10111139145511100000000000000000000):=k 9 5 7 0x1a548442d3a172199e44a69aa42a268b0f9b8e16971ab
theorem b1076:Impossible (0x100000040c00000010000000000000000000,0x4010111139145511100000000000000000000):=k 9 6 9 0x128cd1251395212b8da53b54a5ac13360914d9ca968cc1f3e66ca146c7024dcd86f2fd1b3e3912cbaec51891d3
theorem b1077:Impossible (0x40c00000010000000000000000000,0x4110111139145511100000000000000000000):=k 9 5 8 0x166b70e96a2b74c964b05b23be7b34e8a27989ec971a15acd3a333557e7b3555abd2e1913
theorem b1078:Impossible (0x440800004010000000000000000000,0x10111139545511100000000000000000000):=k 9 6 10 0xc34c2302b948bfd42412f8441976b65df33e6888fa4442962c4a67b7c85884979731c9524a92434be1326c94024c14bd0f659d3
theorem b1079:Impossible (0x400040800004010000000000000000000,0x10111539545511100000000000000000000):=k 9 5 9 0x10b4ab457b9cc9acd4a7968a97b9f8ac9ab44e855a5a2a50e823
theorem b1080:Impossible (0x40800004010000000000000000000,0x10511539545511100000000000000000000):=k 9 6 10 0xa9ad4b40c89ba5f2c1eab2bc1cbe1b2526c916056915339a0b7cb92818d719b28163849119489cccfb9cdc24a6734b986dd27033799972a9e3840c831ced42ce15a959d6d467e4dcccb
theorem b1081:Impossible (0x40800000010100000000000000000,0x10111139545515100000000000000000000):=k 9 6 9 0xd9225adf350ca8584442ca1111479494c76d805aece18297a8fcfc4a9d0b09aa089e51d3
theorem b1082:Impossible (0x40800000014000000000000000000,0x10111139545515100100000000000000000):=k 9 4 5 0xb626a53cb1398d1075d28a3
theorem b1083:Impossible (0x40800000010000000000000000000,0x10111139545515104100000000000000000):=k 9 6 11 0x6ca165626061f94436cecd6e071d9659a8f9c2db2ff95516698de07cce8d5e56358aa5117423eeca44707dce99588c1ca0912b9710f82ecb5692fb2eeb1d81c20979910b3e6a3
theorem b1084:Impossible (0x10040804004000100000000000000000,0x1129141111110000000000000000000):=k 9 6 11 0x312b5ce88e733e4cd5af9c038a6d284a0790c755a2c9506836fb7bcf06e2529ad3136cce67442e16e706302ed30ac94a908743e0b3
theorem b1085:Impossible (0x10040804000200100000000000000000,0x1129141115110000000000000000000):=k 9 6 11 0x7342894ab79ee440d746ab25ba246a0a8e9eaea8d7a14151f3d481cd5880e34d0879aadb255d2546b4ce6a105673
theorem b1086:Impossible (0x10040804002000100000000000000000,0x1129141115310000000000000000000):=k 9 7 10 0x10d5dbc394ad389b844a8ce9275c95a9f0e9327d905385a3169d16595afb9adb393a694e19ed43c2969c978a09cf0e52b4cbf6ca75d292940b4f0bbaf53441651128535716f4515ae64f02460509369a0b1012d3e19b61945a0d2b
theorem b1087:Impossible (0x10040804000000100000000000000000,0x1129141117310000000000000000000):=k 9 5 10 0x10a37ee6c6dd76589755a2720323ef6a6cdd684f7283712b42bef3ca534bc49b13
theorem b1088:Impossible (0x10040804004000011000000000000000,0x1129141111110100000000000000000):=k 9 4 5 0x1e4a6ba7280684d16aee3
theorem b1089:Impossible (0x10040804004000010000000000000000,0x1129141111110101000000000000000):=k 9 6 10 0x1595614de2fbc32eb34a23848121edc71baa1edc42603a56262ddd09c645aad42f89329145c13cca2d4f3885dc831b06a86af27e6739a302a2c2b
theorem b1090:Impossible (0x10040804000040010000000000000000,0x1129141115110100000000000000000):=k 9 6 11 0x365888acf95327634cb3ca732ba5a205093ac8b78190d0388a1a8c1024a2c53391190d81e0cf9e36cdf73e351d699440715c1a17c3
theorem b1091:Impossible (0x10040804000000010000000000000000,0x1129141115150100000000000000000):=k 9 6 11 0x106d16282eb4a456b9f288548f9202badd52b126c4957afa0092f74c0d3ee40e05ad3e2c96801024c1c6dba65c2a2d0eca23ac88acc57c5e0a5a3e69bddb98b340ac49a33
theorem b1092:Impossible (0x10040804000000000000000000000000,0x1129141111110110000000000000000):=k 9 7 12 0x2116e88912ff02b4529364b3d53e6c30ac1688f27ccf207e2c02cd19b0d3ee64aac42cc0628939407e321b94961f186e3a48531e8fb5ad44271ba4890bb1180285682d80b6361a80c9c67cc4b
theorem b1093:Impossible (0x10040800404001000000000000000000,0x1129145111110000000000000000000):=k 9 6 13 0x226ce2210a8f28032058668bb5f7419fac0961eb7269b5597457831069d58238100f4b5ca533018541ae1e1a178136cd8f54080765f4d03a1fd340e6a8332de76903a0166a3
theorem b1094:Impossible (0x10044800400001000000000000000000,0x1129145115110000000000000000000):=k 9 5 7 0x8a3e34db4fd6211c080695ce403e4010c086aeb
theorem b1095:Impossible (0x14040800400001000000000000000000,0x112d145115110000000000000000000):=k 9 5 8 0x85be7452b552a0023d5874c19a80223a2d3
theorem b1096:Impossible (0x10040800400001100000000000000000,0x512d145115110000000000000000000):=k 9 5 6 0xec98dca29592d027e5a0d9bfd4c7b5a3b9f1ee40f5c5a64ae7250201f0d0b
theorem b1097:Impossible (0x10040800400001004000000000000000,0x512d145115110100000000000000000):=k 9 5 8 0x1db713802b16164480c00881f2415e2c4df198f6b47ce8e0dd40eb4d0b
theorem b1098:Impossible (0x10040800400001000000000000000000,0x512d145115110104000000000000000):=k 9 6 11 0x2a69af8d296879038900994d0272e1377aa91eac31833ca56795a64dbf523c0b566b316ae02b0cb119824bbe89f5ea4bc371a16eb344b4480c89be471a178a0c12380ac58e59f3
theorem b1099:Impossible (0x10010040800400000100000000000000000,0x1129145111111000000000000000000):=k 9 6 9 0x64d0a9ac9b34d4fb26dceb6b2c965e9964e9e57ca43efe52175aa6c6080f0b040ab90881eceb1cdd68be67934395c93f103816598045ed325455e01640c82cd0b
theorem b1100:Impossible (0x10040800404000100000000000000000,0x10001129145111111000000000000000000):=k 9 6 8 0xecf1c28e6a1e15c379dab6487ea4790ba4f0cd5c99d349a937e9cb328e8f9a27911891051673
theorem b1101:Impossible (0x10040c00400000100000000000000000,0x10001129145115111000000000000000000):=k 9 6 9 0x2c6fe40ec471a9ae116d342cf9934c79e2ac4bc42f46cd0d9819ab4e6d65378f94a06270a1288074971b53
theorem b1102:Impossible (0x50040800400000100000000000000000,0x10001129545115111000000000000000000):=k 9 5 7 0x95f24ac9717cabcc68a1f3cdc95a992fd1a87474d0b
theorem b1103:Impossible (0x10040800400000100000000000000000,0x10041129545115111000000000000000000):=k 9 7 14 0xa54db7423414bf5d6db1ae42bddb10bd14a6eb04191fd60fde836269b419966c68b3fbee8eb95fbc0ab347a0c0747d470bca422501f5754494d4d1b10a100ec43abae92e3daf93f4012aea8b39e2abf7b13062add093b56afb594e33e7e3
theorem b1104:Impossible (0x10040800400000000000000000000000,0x1129145111111100000000000000000):=k 9 5 11 0x328b31315f4c5f88487ce127dcd90b76ba2ce926ed651f771ea8535e7dc4b
theorem b1105:Impossible (0x10050800804000000000000000000000,0x1129145511110000000000000000000):=k 9 5 9 0x7324c5cafcd0191d327dd18e806b9495e05f24e82ae98257e49f3e4e9623
theorem b1106:Impossible (0x10050800204000000000000000000000,0x1129145d11110000000000000000000):=k 9 6 10 0x84ca45172b5e15ae6c4124fc93084e465ba407496bc2b4a63992d1a17a1e63698d114074f4b858242a0f96b5e15991f3
theorem b1107:Impossible (0x10050800004000000000000000000000,0x1129145f11110000000000000000000):=k 9 6 10 0x2d4c802cd82eb35afd20ac169974bc5a48327ea060034add4fbe9210b922526972315d30ccb4da04c108032aef327320183
theorem b1108:Impossible (0x10040808004001000000000000000000,0x1139145511110000000000000000000):=k 9 6 10 0xc4d37055670a5159790af461b42f16117110711d67348e04a136c9716e00743688d6480eb4cab
theorem b1109:Impossible (0x10040800804001000000000000000000,0x113914d511110000000000000000000):=k 9 6 11 0x937068012b3de49cacb957e15f25d36974909c0f4150c9c240012c5ad423e38f4833640c2a3937ac15048d35fc0f41506b84a1276c02ac0b
theorem b1110:Impossible (0x10040802006001000000000000000000,0x113914dd11110000000000000000000):=k 9 4 8 0x1cab495a544608441a87b300b
theorem b1111:Impossible (0x10040802004001000000000000000000,0x113914dd13110000000000000000000):=k 9 6 10 0xf9bc009012a92b4d94092b24cb036502f8998f12fc3561c26072315156ac96d8d4f494ef2e4badc66db1997836e81d2b1c260fbcacb9129b8f0b
theorem b1112:Impossible (0x10040800004001000000000000000000,0x113914fd11110000000000000000000):=k 9 6 12 0x3c8036ea2f3650246d2957018d7833c98f469c8d583b214d960a26293202720d28b26a4a679955a41c3c7b92ca4604e46e97e64b8bb2349041c237b0d36f1727c0580d2b
theorem b1113:Impossible (0x10040808004000010000000000000000,0x1139145511111000000000000000000):=k 9 6 10 0x6e64e638facb8ed217b1d98e009de71638576a27e26eae451c42cc148b3ad557bad4906da270ac3627cb995a61720abc4f4d62e43bc813af0c811ecc75e42b4dbc7b866603
theorem b1114:Impossible (0x10040800804000010000000000000000,0x113914d511111000000000000000000):=k 9 6 13 0x1d60151c82ae772013af829ba3b2d09baa82a3a151aec8fbd298eed364158a95e64f360e35d939361a4d702b65c2e8c49ca69581d1f374c0639502b5502e534eb72623
theorem b1115:Impossible (0x10040802004000010000000000000000,0x113914dd11111000000000000000000):=k 9 6 11 0x1b508ab729c62a2ae7b24270ad52562923799206c306aa008f0bdcc07a654263b8ed364e1098e5c725abb02332f5305c58e5c9599a131c5447238520089cc764799803
theorem b1116:Impossible (0x10040800204000010000000000000000,0x113914fd11111000000000000000000):=k 9 7 9 0x3e5a816ad7236af15e2fc58d0c68be30f79d182d3af0b151258c3d2c0027393ae4639e48d71931b2b31598e5ab8aad0b069b57c971ea5696332dd6c5290d156b995960c9fa5f909c4e231df4d33f93f729dd7105603
theorem b1117:Impossible (0x10040800004000010000000000000000,0x113914ff11111000000000000000000):=k 9 6 11 0x2a241bd468df64e9d004e2c09d32146ea03dcd12031692802b2426ebc52136d105624d2b
theorem b1118:Impossible (0x10010040800004000000000000000000000,0x1139145511111010000000000000000):=k 9 6 8 0xd43375e3bde587588560394b062e4a1403070f00559cd3afeb51a87a4fb38e7650859813
theorem b1119:Impossible (0x1000010040800004000000000000000000000,0x10001139145511111010000000000000000):=k 9 6 10 0xaaa0abdbe56a95251b3256259128d655c34072cf33f7912501f14ab2e4691004e2515645b25a55f7b8c26192210030f30734636737efb07cceb
theorem b1120:Impossible (0x10040800004000000000000000000000,0x1010001139145511111010000000000000000):=k 9 7 10 0x31bc26f49a03818c589b448812f478f1192f17d6159cda223c8792fb3250af86f30cd9cf2c5f7275957d76ae33ca01a0133c9e4c013e9fb12688d0ac699cda2fbec010ebbe69b43275f5f0d0a3a026e3999f3
theorem b1121:Impossible (0x10040c00000400000000000000000000,0x1129145515110000000000000000000):=k 9 6 11 0x293b48c21a2cf55c2826f8512b8e0147ce148f3668c4a7aa8dcb982b288c0f64051045a1fab35b2b8506c166234148b91bc443646230af4b
theorem b1122:Impossible (0x10040c00000000000000000000000000,0x1129145515510000000000000000000):=k 9 6 9 0x4cd73cfbe291e8cf14d9a26d508f9a2701b3466733cc24f99b2d60f87e200244665cd1689d169166745a2ce6683755b2c11aad22d0b44fd11400af4b
theorem b1123:Impossible (0x10050800000000000000000000000000,0x1129545515110000000000000000000):=k 9 5 7 0x35446af8ef36912688331095de4438c190d6afc3
theorem b1124:Impossible (0x10040800000000000000000000000000,0x1139545515110000000000000000000):=k 9 6 13 0x338910445474f1222a3e68a5fb5eaa2235a683586ed3e5142df1f29923275eabe1c6dfa00b4d808c13271c140f54b4cab74ad0c827c1a0d22d29de7ef0642f1d15a65591173
theorem b1125:Impossible (0x50800800400100000000000000000,0x11129141111110000000000000000000):=k 9 5 9 0x65c7691e18171375e14f8d9e367c787b555ee58ea39cb075daa2e86a504723
theorem b1126:Impossible (0x50808000400100000000000000000,0x11129141911110000000000000000000):=k 9 6 10 0x7650926a129f74ac12808bcdd4d805e99c5a2d3714d16c1460707c583551f678715828014b0126202b
theorem b1127:Impossible (0x50800400400100000000000000000,0x11129149911110000000000000000000):=k 9 6 12 0x59be049698ed25f4424b446d363dbccf0da24f87ad69bcf96dd4a440900735eed3e2225fa8101e8b4569a162ac4e701e28968ab72fe18b3
theorem b1128:Impossible (0x50800200400100000000000000000,0x11129149d11110000000000000000000):=k 9 6 9 0x41bc2d6af903ced78f633c89f6bc36094d16989097b0e0e355a1a84c4fa1ab5e868f3a2d5786c0068b45867803ccd0b2461b64e85813
theorem b1129:Impossible (0x50800000400100000000000000000,0x11129149f11110000000000000000000):=k 9 5 8 0x15095b4142b4ae7971dd2a80c49a4d60e90095a315833
theorem b1130:Impossible (0x50800000404001000000000000000,0x11129141111110100000000000000000):=k 9 4 7 0xb20b4ca5067f5ba4f94c600422cb383
theorem b1131:Impossible (0x50800000400005000000000000000,0x11129141111114100000000000000000):=k 9 7 11 0x24a71ef9a5a20dd5e1b5789c1c0087449be7bd28d26b4d5c6060dab2260911b4597f44ea40771ebf5b0c7681dc60c0689f029292401342f725fd6189f1600ae3c1e2a5d297e427658bfaf6b
theorem b1132:Impossible (0x50800000400001100000000000000,0x11129141111114104000000000000000):=k 9 6 10 0x256bfd7eb64fad0f038fb204f13c1afdcf8c163a9bc009bed13a938f558bebdad06a95e6860b6411795b2d1e2d0080c85c1913
theorem b1133:Impossible (0x50800000400001000000000000000,0x11129141111114104100000000000000):=k 9 6 9 0x12913ca419ee6dbb2ed645ca54ac9c3552203125fc5b288d429affb928d6d94082b83f2d92c7a2452bcac96cb8281199f17d22d51c58305e22f36f90a08b22659b
theorem b1134:Impossible (0x50800000401000000000000000000,0x11129141111110101000000000000000):=k 9 7 11 0x2aa114956cb648d6a9e2cf27dcf2a437d9166f148889c2149354b848b2cfed7434891996503a91653768644bc882b12dabdcd2f1617255a64bc545966cb3870629327eb95b437590459f31c8df8bc58297c343c0a312d0b
theorem b1135:Impossible (0x100000050800000400010000000000000000,0x11129141111111101000000000000000):=k 9 6 10 0x4a092cfed609caf154a39891290577952a19101345b5f12c1399d1467cf1488152696ef2823faa06cca6b9049894429a82342744c04b
theorem b1136:Impossible (0x50800000400010000000000000000,0x100011129141111111101000000000000000):=k 9 6 9 0x3321788ddbcc6a37294bc48914e673a09ec9caf69c2d12da5a7d52a9da7acf1facced11615f6dcbd169b352dab
theorem b1137:Impossible (0x100000050800000400000000001000000000,0x11129141111111111000000000000000):=k 9 5 9 0x72b268f30cc0139c566f55f2629226d5e2ba88c8a8713d7b963bac811f668296a3
theorem b1138:Impossible (0x100000050800000400000000000000000000,0x11129141111111111000001000000000):=k 9 6 9 0xc96a220254b038d93f58121528e1e487471c7ea23587994af039d39c22315c69354b19ab5fc0112beb9a629badb450891802a9775e29132523f88811335c2b52fad927402659b
theorem b1139:Impossible (0x50800000400000000000000000000,0x100011129141111111111000000000000000):=k 9 7 10 0x94ebef116a89afd6a8da0ac4698d4b72c100914b154aeb64edf95f5f65efcbc4b69a73cccdfbcada15ae7065ea5928c69a38cca9639b54c5f645485639919791649c0b46197a97b4dab
theorem b1140:Impossible (0x50800040004001000000000000000,0x11129141111510000000000000000000):=k 9 6 9 0x425d303868b542d3348338e67b3c9f30c8d06468cb5a40bad36a2d5a0de1481b0e3264b4348536a0783
theorem b1141:Impossible (0x50804040000001000000000000000,0x11129141111514000000000000000000):=k 9 4 6 0x22e4ab0307e0d72f13d10f3756206c3
theorem b1142:Impossible (0x4050800040000001000000000000000,0x11129145111514000000000000000000):=k 9 6 9 0x159bcd3785e233c0cd11af870bc579aa7dca1b41ceb58d5d68b5cfe3f5a24084d9cf2b4c46c3
theorem b1143:Impossible (0x50800040000005000000000000000,0x15129145111514000000000000000000):=k 9 5 8 0x10ab50b07021ac1419f8051be178300671c01ab4f1ed68be1cb
theorem b1144:Impossible (0x50800040000001000000000000000,0x15129145111514004000000000000000):=k 9 6 9 0x41a3577c2c8c192f8c084a4accf88958679c5a1b8d95af9a3967ccb31b419ba6c80c018ad37650678c73666693c88d06d13ac9663e40d8689e2d26f03cb1301f38238f6b
theorem b1145:Impossible (0x50800040004000010000000000000,0x11129141111510001000000000000000):=k 9 6 11 0x56dada0582d9f32031e1259668039e7998027866070f0666030dab1af5699ee3b089a25e0f555be5c30e1865cad398ae1c26b57e1b5623469b8c16b90aad31a053
theorem b1146:Impossible (0x50804040000000010000000000000,0x11129141111514001000000000000000):=k 9 5 10 0x29ae462e145c6609e6b0b03c1ca59803c69b40580bcd4d9d25160e34dc6c3
theorem b1147:Impossible (0x50800044000000010000000000000,0x11129145111514001000000000000000):=k 9 7 12 0x5fde48d604a054094392292bb132c9ab5e2009430c0056a342999b0da21a406839c830aa1018de8816a0b983e156f0cc4a8f0e81b501b3873cda6e56cb94d5e33dc69ce4a6ed315f05fb1591e3a9b10af8c1a16e3
theorem b1148:Impossible (0x50800040000000010000000000000,0x11129145115514001000000000000000):=k 9 6 8 0x112e705bc92e43372cfb82a572e30d3e031c795e2cde369f1d50809a0d88ca8595991ac0986ca7cc5e590a43004d0b719b3
theorem b1149:Impossible (0x100000050800040001000000000000000000,0x11129141111510001010000000000000):=k 9 6 8 0x1a428a14685095c1f3f1a2a01a41b03c775a28ad688d6536003329a03c6804b151bc57c783
theorem b1150:Impossible (0x50800040001000000000000000000,0x100011129141111510001010000000000000):=k 9 7 10 0x9486e64f9f0c96a8b4358302225fbcd202012d14699419b2b978b958504b6990d72cabc817c1b58511cbc4f148dfc3c0046acb3659dbd1867d044c519501483049d2ec06b922519a244b0a3f345a8c0a0920c86850068504b818d3
theorem b1151:Impossible (0x1000050800040000010000000000000000,0x11129141111511001010000000000000):=k 9 5 9 0x1793e00d70a10b049920090885587b5c2a33bcb811ebe7b540c4b
theorem b1152:Impossible (0x100000050800040000010000000000000000,0x1011129141111511001010000000000000):=k 9 6 10 0xb9256265b5c60a148dd71cf33040a66638259666a7881c2984e44f71ad739072b3c828960bc56471c0c6b451718ab0fc64b0b7c68955d6c00883
theorem b1153:Impossible (0x50800040000010000000000000000,0x101011129141111511001010000000000000):=k 9 7 11 0xca7413dcb29468502f0e86d6a029093ef093670b95a0d62fc4e029dab965097b4f32b472dac3c2de1b084e54d04bcc9b75c853072f12f69e64280fc5394679961e399d1f1f32c341966dab
theorem b1154:Impossible (0x1000050800040000000000000000000000,0x11129141111511011010000000000000):=k 9 6 11 0x2d73f6bd429a2d150a66ced4841c486451b5cbe70a6e32dae0b6f10568ce13c1af50790a643443537c238c4b
theorem b1155:Impossible (0x100000050800040000000000000000000000,0x1011129141111511011010000000000000):=k 9 6 9 0x2bed12ebe809eac4e2a19a6ef0208d6620f1f6d618565350880284b25b82828d86619a1830982856e3
theorem b1156:Impossible (0x50800040000000000000000000000,0x101011129141111511011010000000000000):=k 9 6 10 0x15038ccf1d81aed28c1a33949b1582582b2ed05328d996dca719e44b2da0a1436624090a71a73da70d0050205624794670c2c02b3c89679466d5826f367fabca8bac2b4e659b
theorem b1157:Impossible (0x50804004000100000000000000000,0x11129141151510000000000000000000):=k 9 6 11 0x25a10b84e1659a0d3a2234d540e80eb8d0537ace13219b23de66b5475c888ad39ac5556181c962b6ce10095a1688d2680bb4c2b
theorem b1158:Impossible (0x50804000200100000000000000000,0x11129141155510000000000000000000):=k 9 6 10 0x39285644122525407d2c8c8b125268f93e56a5e805d81daa2c0d35542f1ba95e8450345a603
theorem b1159:Impossible (0x50804000000100000000000000000,0x11129141155710000000000000000000):=k 9 6 12 0x3a48a1919ad91488c21ab4fc20da67eaa706c98f43c8d2b251a150ed4277580f937781c46ea471100869f3c64364ea00e1495893
theorem b1160:Impossible (0x50804000200001000000000000000,0x11129141151510100000000000000000):=k 9 6 9 0x236ee4d72b5cd9645c26dee806236c7171b65947fac8b2d2a0233152e6434bf6500efb72845b07c4e3
theorem b1161:Impossible (0x50804000000001000000000000000,0x11129141151710100000000000000000):=k 9 6 12 0x2aa5f29a6e34191a2131ff48325d2e9c1a23794d33f190dfbf732a15a310695e284bac06396286a98b2b512a8791cac0e55448a4995d6e5f168a371566e5ccd607ac8dc783
theorem b1162:Impossible (0x100000050804000001000000000000000000,0x11129141151510101000000000000000):=k 9 6 7 0x41a831224f5706336c8148186835c90fc5bed7580b58a8d6e97292f1d285517825d20c4b
theorem b1163:Impossible (0x50804000001000000000000000000,0x100011129141151510101000000000000000):=k 9 7 13 0x848cd6e78b426b84ad02b055bfc80bc425040aa27ab21f99e607aaf582b0d0a1cc25a0dab0512f22a6898a44f7e683606f433449c9693ce599e552870a62e1820548c16c4e646458d3
theorem b1164:Impossible (0x50804000000010000000000000000,0x11129141151511101000000000000000):=k 9 6 10 0x10a259b42a73c42417a73da779126a0bcb36a96a0be092cd736425f8902e52a8848c4c4d1716158aa5fe3038d568a891c2d6353971e312d0b
theorem b1165:Impossible (0x50804000000000100000000000000,0x11129141151511111000000000000000):=k 9 6 11 0x1520a15a327217a31c094b399a5998fc417c2259e5199e5c69cc46cb396966d8fc5cb42f1cea0c4b95a8029c73923d19b570a3028f22300908b054385e258d3
theorem b1166:Impossible (0x50804000000000000000000000000,0x11129141151511111100000000000000):=k 9 6 10 0x25b39dcee77997e8e30c2b9caad8a3f934780d87b9de17e63880ac4b51b648405a6fbc1aa2c0feaac7a49196294bfc300adc62358377dcb1c48e37985233
theorem b1167:Impossible (0x50800404000100000000000000000,0x11129145151510000000000000000000):=k 9 6 10 0x213aeb48416c274e15a7acc7b7fb733e50eb33a6d4ada5c5a7bcd55a9c75a4d739108d16821a2e57ae8101f82e685a0d421a72669ed02b
theorem b1168:Impossible (0x50800404000000000000000000000,0x11129145151510100000000000000000):=k 9 6 9 0x1fb46ba2f842c16857b9438509e102e151cb399bb41cd3425bc414d5a83e7c9156bd0bb3e66b5227c2042c0b850f51973
theorem b1169:Impossible (0x4000000000050800400000100000000000000000,0x11129145155510000000000000000000):=k 9 6 12 0x9481c1aadbf2a440e5bc916775b55dae2cbe62b1c2e72600b3aa695aad3a6b78212d16685e3fdbbde097366f7ac39abb5c5885813
theorem b1170:Impossible (0x4050800400000100000000000000000,0x4000000011129145155510000000000000000000):=k 9 5 10 0x116204dd49d1d984cf8736a9a570b7c68ac514b4e53c52a424755c3
theorem b1171:Impossible (0x100000050800400000100000000000000000,0x4000000015129145155510000000000000000000):=k 9 7 11 0x9481d88ea40f6b8c54088313a2e123f292559e8dad488b12462981a56b94abeeab0018aa24cf9aac0123a900e00e8bf1ee652200f1445b4c558b80167b9039735a63b40fc40c623d7157607269eb6b8d24b1611013
theorem b1172:Impossible (0x100000000050800400000100000000000000000,0x4000100015129145155510000000000000000000):=k 9 6 11 0x52d650afd56804fcb12d34bf0f59cd72f1f99b2c862562ae8c96411769bf53a7895a12f0fc0b3
theorem b1173:Impossible (0x50800400000100000000000000000,0x4100100015129145155510000000000000000000):=k 9 6 10 0x22eb7aa1e799ac7aee6c17f55a22d5693d66ecff68d36955dd905f93e4b2c15caf2d459a65c02739e263d69eb36af978e89620f365a4524b4e6b
theorem b1174:Impossible (0x50800400000004000000000000000,0x11129145155510100000000000000000):=k 9 5 9 0x2135faed1628d73659cd0a84dde94c46b35998384bb833c5a243cf9b9967b9166c4d768b38b
theorem b1175:Impossible (0x50800400000000100000000000000,0x11129145155510104000000000000000):=k 9 6 10 0x272c4e2a512fc494c96f15179944a165cc169e5392cdafd55709a4d1e27097c7259d0090b71c2728bbd1715e64a0f23c015e72b718b3
theorem b1176:Impossible (0x4050800400000000000000000000000,0x11129145155510104100000000000000):=k 9 5 9 0x356ae539f073ce402071c494f13f4438571ec45cfaa738136fe8e31667350a922c2cd973
theorem b1177:Impossible (0x50800400000000000000000000000,0x15129145155510104100000000000000):=k 9 6 11 0x1d70944e7c5c2f442cd26e000ab78b4a7596251eb90642cca4f8bae09b8e729b689c94dd99a0714982fc5a53ecce419810b0a71bbc0ad4b9eb442c9b65cf6b
theorem b1178:Impossible (0x50800804000100000000000000000,0x11129145551510000000000000000000):=k 9 6 9 0x18e801c78c8e46823b1daf062aa47c70d8d472906e21669560582de4f964a04224b75507cd1923
theorem b1179:Impossible (0x50802004000100000000000000000,0x11129145d51510000000000000000000):=k 9 6 10 0x155c973754262057b2b45cc448d56048d73dd18ccbdcd10098eea84c152f9579918108c06634cec4414f201cae04561b44f6b4bfe5a59b1a30c2b
theorem b1180:Impossible (0x50800204000100000000000000000,0x11129147d51510000000000000000000):=k 9 6 8 0x2964e0b6465c520064b8f5e72a938a466aa45a19210d301ecdfcb9384d3b555023085ed3e5308434c2b
theorem b1181:Impossible (0x50800004000100000000000000000,0x11129147f51510000000000000000000):=k 9 6 10 0xa5257382a53b28ac96d901389a6de4a802313b241acda2bca841b001828560a07050ac546ba841a20cc6b
theorem b1182:Impossible (0x50800204000000010000000000000,0x11129145551510100000000000000000):=k 9 6 12 0x596bdf6d37c163020045156744c3b5428ef4575b31d2396af4ba1b8a27998d1234cd2ab1cc1885b8e14090b65ab1f6f25c7440341d254fc9e0d5d6dde60a0ceb6a0c2b
theorem b1183:Impossible (0x50800804000000010000000000000,0x11129145751510100000000000000000):=k 9 6 9 0x3565cab00c5541b56892a4da34a261a01ad124b6468943cbb95605ce4528305bb91a58d86a3
theorem b1184:Impossible (0x50800084000000010000000000000,0x11129145f51510100000000000000000):=k 9 4 8 0xe985b201929aeb3d54c8bcaab2508ce2b
theorem b1185:Impossible (0x50802004000000010000000000000,0x11129145fd1510100000000000000000):=k 9 6 9 0x2d6c8cf44856ea0324aad62c0a406d32c162a25240b01b8f368ed1bc0806bb4d717f6cb72056c31592322f1cf2b2146422b
theorem b1186:Impossible (0x50800004000000010000000000000,0x11129147fd1510100000000000000000):=k 9 6 9 0x108a5af43b0b2ed4dbd502d91a28069b8cb20a0dc2ba541a8f73bc6399e15095083e4a1d46b0c06e9000cc6b
theorem b1187:Impossible (0x1000050800004001000000000000000000,0x11129145551510100010000000000000):=k 9 5 8 0x46df02a678280c6b06225062b4c0615e159a48b
theorem b1188:Impossible (0x50800004001000000000000000000,0x1011129145551510100010000000000000):=k 9 6 11 0xe3669d788c76a4d82b0cb080cb940403901906456ca346340b22cd24415d2850e6061120dabf520a7e2702a4a0cc6b251ac1a207bad33151ac5419956abb92ac0f22d0b
theorem b1189:Impossible (0x1000050800004000010000000000000000,0x11129145551511100010000000000000):=k 9 5 8 0x1ab74277129d5126c1c5333c8ab0dc0906b858e64be3
theorem b1190:Impossible (0x10000000050800004000010000000000000000,0x1011129145551511100010000000000000):=k 9 6 8 0x139113910b5e2241ae72849a74971ce5cfbdc296f448b33018e240ac6bda7ab69f8262344485c73
theorem b1191:Impossible (0x50800004000010000000000000000,0x10001011129145551511100010000000000000):=k 9 6 10 0x69e3b965052ad5398c942f25be7918cb36ebf9739900a39aae501286a6eac015468b8d6b75819980c31222e31ac154f80b245f8d0b
theorem b1192:Impossible (0x50800004040000000000000000000,0x11129145551511110010000000000000):=k 9 5 7 0xb56039fc52ac268792d34f13da7ab756c134495e34238992d418d3
theorem b1193:Impossible (0x10000000050800004000000000000000000000,0x11129145551551110010000000000000):=k 9 6 12 0x62c0d640d04e244631096b0c8b89a44c2cf8aeb6e34ac7120d7b4c2b29a041a1ce8d12bccc81a11683
theorem b1194:Impossible (0x50800004000000000000000000000,0x10000011129145551551110010000000000000):=k 9 6 10 0x3ccd73ca8ed6682939ca6890054d726d83488a342cf33c25a0bc0c277420ad47b4c14c055e480d080a9a7ab4a83c42b518d3
theorem b1195:Impossible (0x50800000004000000000000000000,0x11129145555510000000000000000000):=k 9 4 7 0xe4a24ab7b864c72cf4b17d70fb58b3
theorem b1196:Impossible (0x50800000000100000000000000000,0x11129145555514000000000000000000):=k 9 6 9 0xea07fbcf6bd18b5a64338b3cb1c99da9832460f2ace2212072991a162301a67aad1a18c76ca60685833
theorem b1197:Impossible (0x50800000000000000000000000000,0x11129145555514100000000000000000):=k 9 6 9 0x5644f80320cd132ce7381299cdc5557a724740ce031a167cf9289f0f46259e2a77a524e0f489cf2da859a30b00678314f9d289c76c8c18b35513e04a6859b3
theorem b1198:Impossible (0x300040c00040000100000000000000000,0x11139141111110000000000000000000):=k 9 5 10 0xd52a8da0cee9d509ae50877bad334a06559b8dd6ab199c655ba0df2b43285aacf6ad6c3
theorem b1199:Impossible (0x100040c00040200100000000000000000,0x211139141111110000000000000000000):=k 9 6 11 0x22c844e92b27fa34c2cc0c3531dc717217f0722537db94c47895a65106a53a267900ac74c84a683
theorem b1200:Impossible (0x100040c00040008100000000000000000,0x211139141111310000000000000000000):=k 9 5 9 0x44a5002a9123401aed5432016b02c33208b952398f5485cb03ce42b3
theorem b1201:Impossible (0x100040c00040020100000000000000000,0x211139141111318000000000000000000):=k 9 4 7 0x74f9e2ddd245924418d122727cacd140b
theorem b1202:Impossible (0x100040c00040000100000000000000000,0x211139141111338000000000000000000):=k 9 7 11 0x334cf1a15a5032accb7a4f840105f74eaac3db43325a17301ba4693681c47d3951e18d9797b99a83313ab33502f8b9529a0dca6e5168032afadc8057dd3642d3271f91107320cb862339a84ceb
theorem b1203:Impossible (0x140040800440000100000000000000000,0x11139541111110000000000000000000):=k 9 5 8 0x5517a28f54cbb1197934eba71d9993a6aeabe53a4d3b1a88688562f4c82d3
theorem b1204:Impossible (0x140040800040000100000000000000000,0x11139541511110000000000000000000):=k 9 6 11 0x35755d9eaad30bf556875aed76ebb57275b57735a90dd7275ad31ac92c7060df095e32201539a6774c00623446cd305bf444fcf5584d7f3c9399d6a3
theorem b1205:Impossible (0x10100040800040000100000000000000000,0x51139541111110000000000000000000):=k 9 7 10 0x1b2c786e940551c28c4ae55c6d610dc66a53055180d46e52e4ab3da030adb2198177b02268b3355f9eab04e6a33adf327a205d64dbb50e8c6f93e7ca57a221e9a8dca0ac85d7593665225cc46dd56d01a50eba6743
theorem b1206:Impossible (0x100040800040200100000000000000000,0x10051139541111110000000000000000000):=k 9 6 8 0x3db0c0ca773e34d6ac2b3ca571bca8018dd6d3214e156bb53b856794ee0351d6443e944ef8927f88807cceb
theorem b1207:Impossible (0x900040800040000100000000000000000,0x10051139541111310000000000000000000):=k 9 5 8 0xaca0a38d2ed33d050794aeb3157580e36dd2773530bb7e9467cceb
theorem b1208:Impossible (0x100040800040000100000000000000000,0x10851139541111310000000000000000000):=k 9 7 11 0x7c82ddaeab4f9a7286f99ac127595c0bcb85398661a4c8c1e5477cc1685ee93ac72f921d0df26b9f22cd58a33c9e52b9b3f657296b533a31a737c83246b959f402a1be5988146bb5c2ed3acc67cd2b
theorem b1209:Impossible (0x100040c00400001100000000000000000,0x11139141151110000000000000000000):=k 9 4 5 0x10a1189c9b4dfb589ef31dacc20496a62663
theorem b1210:Impossible (0x100040c00400000100000000000000000,0x11139141151111000000000000000000):=k 9 6 11 0xb1f272a1a21d09c943833948a506ca87fafa79b6d305186a7cba15834f8ba4d13939283b51a1b109b13550bcc5b750bb542d2ff4e542f30d4fd685e7b50b1a6e3
theorem b1211:Impossible (0x40000140040800400000100000000000000000,0x11139541151110000000000000000000):=k 9 3 3 0x5a966ad3
theorem b1212:Impossible (0x140040800400000500000000000000000,0x40000011139541151110000000000000000000):=k 9 4 7 0x7b5aa692dc7395b50f6b50d3
theorem b1213:Impossible (0x100140040800400000100000000000000000,0x40000011139541151110400000000000000000):=k 9 4 7 0x1a692f53b9b65aabfcd52890f4d69a35ab
theorem b1214:Impossible (0x140040800400000100000000000000000,0x40100011139541151110400000000000000000):=k 9 6 11 0xc1a9c6a664e9ab5a1ed5a271f3949c6a2d2d37bcef2c4abf4beac55a6abc81d34e3a543535a6b341ad46459cacf6b509539da6856ae59c65f89dda84b6ebfe46af96fbeecc69c13
theorem b1215:Impossible (0x10100040800400000100000000000000000,0x51139541151110000000000000000000):=k 9 7 10 0xf34df26855d68e9e17a795f64c0c7d387969a639a9a6d4c96809cdd729a666ce72210875ce4afff5441da57f2d56a0074dc5204074acb24fd7a40033a125d65cd96a34cf5408c313204b5a904e8b
theorem b1216:Impossible (0x900040800400000100000000000000000,0x10051139541151110000000000000000000):=k 9 7 13 0x474195831a43a5811441a6ddf4b008455166ce9f68964458c82f324b372490f553bbf345c51e9c42df25c3e6a39cb88388307c72109cc5615b910a34e939c042eab31b1585bb50b8da158d3
theorem b1217:Impossible (0x100040820400000100000000000000000,0x10851139541151110000000000000000000):=k 9 7 11 0x236ab1d3c4401b50057c5b0d2bc5362f55a630a719650bdd7091feb62659bc856e70678fd17216d97719d60d109578c5178538c106399d3e98906eb1575aebbb4c14005149b40a2b69df3aa1731dbf7a0e53115813151603
theorem b1218:Impossible (0x100040800400000100000000000000000,0x10851139561151110000000000000000000):=k 9 6 10 0xf31529e2e54421076c517301ca589ca4eb1db67e57a28c76c5556b37f8cddf8852b1598ef287e8d12d93a66bb42cd3a3190e8b
theorem b1219:Impossible (0x100040c00000400100000000000000000,0x11139141551110000000000000000000):=k 9 6 11 0x166906601ccb103e265916f351a0a2706150e48b71a27e88b87b951a16ca1971864d9a816667d7215e67d721161b61606f457b0e17d82c91b64bddc844e134e408c2b
theorem b1220:Impossible (0x100040c00000000100000000000000000,0x11139141551510000000000000000000):=k 9 6 9 0x1337289407fbc968642b00601994d4a21e6002af125b8a8d30ac460a1b64688d80561963a533cb1d89ab2769900c8b
theorem b1221:Impossible (0x100040800000000100000000000000000,0x11139541551110000000000000000000):=k 9 6 8 0x5cb8000a001616e8cc38c4688288ec7d64981579178c0ba4a551ec9dc420d81b0cab
theorem b1222:Impossible (0x100040804400000000000000000000000,0x11139141111110100000000000000000):=k 9 5 9 0x6e784f106dde85c2780d33ca06acf3a73a31307c94271ea81093
theorem b1223:Impossible (0x100040804000000000000000000000000,0x11139141511110100000000000000000):=k 9 6 11 0x84d11ae2d121e94dd98a4c6917e06cc19a52fba521228da2fab037e60d299ab1d36c07e60c2b6af142f6bfb3841485cb169c2979f184375d102e0c86b01260b7687c5a296a3
theorem b1224:Impossible (0x1100040800400000000000000000000000,0x11139145111110100000000000000000):=k 9 6 11 0x18ae309b4ba4708e172e7de649a3f8392161599f27252cb37abc7c237742d5b0a83860b5cb52c289b77dd023721285f4d3a49296146cd16c79d12c44af0b
theorem b1225:Impossible (0x100100040800400040000000000000000000,0x1011139145111110100000000000000000):=k 9 4 5 0x76d73ef96b2c6a3e64a740cf1c3
theorem b1226:Impossible (0x100100040800400000000100000000000000,0x1011139145111150100000000000000000):=k 9 5 8 0x2d70e835aa889b62aebc4f8fad8982dbafa3ac46893
theorem b1227:Impossible (0x100100040800400000000000000000000000,0x1011139145111150100100000000000000):=k 9 6 12 0x64e05c893dc9afec80683781afc6ac8eb2cfeed4beeb952fedb75ad3a2c2f141720d28bbd2b03969b40e80e969a0d51391afc70c9b68a2b4c96dd76a74d183e9b459b3
theorem b1228:Impossible (0x10000100040800400000000000000000000000,0x101011139145111110100000000000000000):=k 9 6 11 0x32a51a59be831832fe8d4b2eb26fb2811cb178011c94b9a49a63c50205659bb5c3a9325c6c97da15986278b7424ce8f9a2526dd093c5e205313c5ba01da817419b3
theorem b1229:Impossible (0x100040800400000000000000000000000,0x10101011139145111110100000000000000000):=k 9 6 8 0x327cf597095925f983e139026a340f804874b4f56d1703e180266d0a319b428c136f0b49cb3
theorem b1230:Impossible (0x1100040800040000000000000000000000,0x11139145511110100000000000000000):=k 9 5 10 0x1959619aed76615594bf294b8d3e1f989100cd81813f533d14ae8b9a7c3f340a3
theorem b1231:Impossible (0x100100040800040000000000000000000000,0x1011139145511110100000000000000000):=k 9 6 9 0xcaec4ae192015ead3e0e78675be5186250e86bd5c1ad341a6361bc7c202d3e75926ff2bd104135a6a3
theorem b1232:Impossible (0x100040800040000001000000000000000,0x101011139145511110100000000000000000):=k 9 6 10 0x89c48118b6caf7426937eb49a4bc7523312ba5d8cd50b5d1237f0c098b942c8d1964a743495813499e56b9a409cf37e6191a5ae834c6834f8a334813a26695ae755902703
theorem b1233:Impossible (0x100040800040000000000000000000000,0x101011139145511110101000000000000000):=k 9 6 11 0x6919a1598f468001349a63d54a5000a894f81435a28d60d8681315c392a56e40354faa75f0cd3ab00eb02659bcce648b87aaccc192f9653312bac9b0098e6dab
theorem b1234:Impossible (0x100040800000000000000000000000000,0x11139145551110100000000000000000):=k 9 6 9 0x3578f4589a2655a51693967aacab42ad0b41a0cfa2216673428c61fe912aed428e6a333e117abaa15ea967f542b6ac86cb385a8c16675813
theorem b1235:Impossible (0x40804000000000000000000000000,0x111139141111110000000000000000000):=k 9 7 9 0x1b1a3167345893730c894244b06d585eeb7174056b4e95284a5706a9f57e694814bc512669f0fc53c32c7a0d69a8c5217b8d6542cd70b0a626cae35c893050f25b08059a0db01589743
theorem b1236:Impossible (0x40800404000000000000000000000,0x111139145111110000000000000000000):=k 9 7 10 0x32194a32ec62ad19c862b746a0ce14ad98734a98d6bb40012d6c76ad5d96991be5264de883ed054984c9b0b3d4dc7e59a45a6160a17a5f2f972b5333967a6f801a042d36bd20166a3
theorem b1237:Impossible (0x40800400000000000000000000000,0x111139145115110000000000000000000):=k 9 7 11 0x42b10071eb364c1c280623312bbad4a9050b0d38764a57742ccaf17c39512166cf720465022d14b1620d0218ce6a925fe3cb6539aa4b4f2bf5a3c978685e97a90088f28bf08962004ac11abaf0b
theorem b1238:Impossible (0x200040800040000000000000000000000,0x111139145511110000000000000000000):=k 9 4 8 0x3344a18d785628918d68a9d222013
theorem b1239:Impossible (0x40800040008000000000000000000,0x311139145511110000000000000000000):=k 9 4 8 0x1794503a5590ab40d6034888424a3
theorem b1240:Impossible (0x40800040000000000000000000000,0x311139145511118000000000000000000):=k 9 7 11 0x255af8a9902664c66e1197795ae0446284f2223146959e72bcca5064cf32651a54e95a1395a37953046fc024cb38702364cb9e064009f5901a5a314e95e5513a5d9ed34b567975ba5c3522d301a84630224dd3d5689769f2d174bc1134251bf3
theorem b1241:Impossible (0x40c00000000000000000000000000,0x111139145551110000000000000000000):=k 9 6 11 0x73432450119e6d1639e6cf48c6a06206460c801aa956abf58ab906940b70ac182d95a509c1e41162a57fd2ac0c198c4b
theorem b1242:Impossible (0x440800000000000000000000000000,0x111139545551110000000000000000000):=k 9 5 10 0x10d9f099f4c20034bd568f7a1c67993f2b4e52012b2afe8e6850044c5783
theorem b1243:Impossible (0x40800000000000000000000000000,0x111539545551110000000000000000000):=k 9 7 10 0x5e86832e9221adaba5e2d22bdb22cc22506bb4eae134a00f02d315060dff5196a1521bd00da542ef5e132ae94aa286b0be0cc62369788aba5e2c19abdfcc6ee62739501ab1ac2b
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 88 (s 116 (s 90 (s 130 (s 94 b0 (s 70 b1 (s 78 b2 b3))) (s 133 (s 105 b4 (s 97 b5 b6)) (s 127 b7 (s 109 b8 b9)))) (s 97 (s 130 (s 133 b10 (s 129 b11 b12)) (s 110 b13 (s 105 b14 (s 95 b15 (s 85 b16 b17))))) (s 83 (s 105 b18 b19) (s 76 (s 105 b20 (s 93 b21 (s 99 b22 b23))) (s 132 (s 130 (s 158 b24 b25) (s 105 b26 (s 135 b27 (s 95 b28 (s 85 b29 b30))))) (s 139 (s 81 b31 (s 99 b32 (s 105 b33 b34))) (s 146 (s 48 (s 105 b35 (s 129 b36 b37)) (s 41 b38 b39)) (s 153 (s 48 b40 b41) (s 99 b42 (s 135 b43 b44)))))))))) (s 136 (s 110 (s 76 (s 72 b45 b46) (s 124 b47 (s 148 b48 (s 156 b49 (s 68 b50 (s 60 b51 b52)))))) (s 86 (s 105 (s 129 b53 (s 127 b54 b55)) (s 93 (s 130 b56 (s 95 b57 b58)) (s 81 b59 (s 99 b60 (s 75 b61 b62))))) (s 134 (s 130 b63 (s 105 b64 (s 95 b65 (s 115 b66 (s 85 b67 (s 90 (s 145 b68 b69) b70)))))) (s 122 (s 94 b71 (s 142 b72 (s 70 (s 182 b73 b74) b75))) (s 98 (s 150 b76 (s 142 b77 (s 118 b78 (s 94 b79 (s 166 b80 b81))))) (s 146 (s 80 (s 132 b82 b83) (s 74 b84 (s 128 b85 b86))) (s 128 (s 94 b87 (s 118 b88 (s 150 b89 (s 54 b90 b91)))) (s 80 (s 152 b92 (s 170 b93 b94)) (s 74 (s 164 b95 b96) (s 118 b97 b98)))))))))) (s 106 (s 128 (s 94 b99 (s 78 b100 (s 118 b101 (s 54 b102 (s 46 b103 b104))))) (s 132 (s 146 b105 (s 134 b106 (s 152 b107 b108))) (s 144 (s 92 b109 b110) (s 148 (s 130 b111 b112) (s 112 b113 b114))))) (s 131 (s 132 (s 118 b115 (s 127 b116 (s 124 b117 (s 142 b118 (s 139 b119 (s 145 b120 b121)))))) (s 124 (s 118 b122 (s 125 (s 99 b123 b124) (s 139 b125 (s 153 b126 (s 146 b127 b128))))) (s 128 (s 90 (s 84 b129 b130) (s 118 b131 (s 76 (s 130 b132 (s 150 b133 b134)) (s 139 b135 (s 146 b136 b137))))) (s 144 (s 90 b138 (s 76 (s 130 b139 (s 115 b140 b141)) (s 146 b142 (s 139 b143 (s 125 (s 92 b144 b145) b146))))) (s 112 (s 130 b147 (s 138 b148 (s 134 b149 b150))) b151))))) (s 141 (s 148 (s 86 b152 (s 76 (s 122 b153 b154) (s 91 b155 (s 81 b156 (s 146 b157 b158))))) (s 132 (s 86 (s 130 b159 (s 118 b160 b161)) (s 122 b162 (s 91 b163 (s 81 b164 (s 76 b165 (s 66 (s 80 b166 b167) b168)))))) (s 144 (s 156 b169 (s 92 b170 (s 76 (s 122 b171 b172) (s 68 b173 (s 164 b174 b175))))) (s 128 (s 76 (s 122 b176 (s 94 b177 (s 80 b178 (s 66 b179 b180)))) (s 66 (s 118 b181 b182) (s 91 b183 (s 81 b184 (s 84 b185 b186))))) (s 152 b187 (s 156 b188 (s 164 b189 b190))))))) (s 91 (s 156 (s 117 b191 (s 129 (s 134 b192 (s 128 b193 b194)) (s 133 b195 (s 125 b196 b197)))) (s 146 (s 129 b198 (s 93 b199 (s 105 b200 b201))) (s 151 (s 93 b202 b203) (s 161 (s 148 b204 (s 132 b205 (s 144 b206 (s 128 b207 b208)))) (s 129 (s 132 b209 (s 124 b210 b211)) (s 125 b212 (s 133 b213 (s 119 b214 (s 117 b215 b216))))))))) (s 86 (s 146 (s 132 (s 129 b217 b218) (s 124 (s 129 b219 b220) (s 148 b221 b222))) (s 156 (s 132 (s 80 b223 (s 130 b224 (s 160 b225 b226))) (s 124 b227 (s 144 b228 b229))) (s 151 (s 124 b230 (s 132 b231 (s 148 b232 b233))) (s 132 b234 (s 148 b235 (s 144 b236 b237)))))) (s 81 (s 146 (s 122 b238 (s 77 b239 (s 149 b240 (s 158 b241 (s 167 b242 b243))))) (s 156 (s 134 b244 (s 110 b245 (s 98 b246 (s 92 b247 (s 80 b248 b249))))) (s 122 b250 (s 132 (s 134 b251 b252) (s 124 b253 (s 128 b254 b255)))))) (s 146 (s 71 (s 129 (s 124 b256 b257) (s 93 (s 122 b258 b259) (s 97 b260 (s 77 b261 b262)))) (s 122 b263 (s 77 b264 (s 149 b265 (s 158 b266 (s 167 b267 (s 176 b268 b269))))))) (s 122 b270 (s 134 b271 (s 128 (s 158 b272 (s 68 b273 b274)) (s 110 b275 (s 158 b276 (s 98 b277 b278))))))))))))))) (s 92 (s 112 (s 131 (s 73 (s 125 b279 (s 129 b280 (s 105 b281 b282))) (s 98 b283 (s 78 b284 (s 68 b285 (s 58 b286 (s 63 b287 b288)))))) (s 126 (s 68 (s 130 b289 (s 60 b290 (s 50 b291 (s 40 b292 b293)))) (s 89 b294 (s 124 b295 (s 82 (s 133 b296 b297) (s 75 (s 133 b298 b299) (s 152 b300 b301)))))) (s 146 (s 124 b302 (s 123 b303 (s 125 b304 (s 128 b305 b306)))) (s 86 (s 124 b307 (s 130 (s 68 b308 b309) (s 134 b310 b311))) (s 106 (s 134 b312 (s 128 b313 (s 138 b314 (s 140 b315 b316)))) (s 91 (s 129 b317 b318) (s 101 (s 118 b319 (s 125 b320 (s 124 b321 (s 129 b322 (s 128 b323 b324))))) (s 141 (s 76 (s 128 b325 b326) (s 66 b327 b328)) (s 81 (s 156 b329 b330) b331))))))))) (s 128 (s 106 (s 140 (s 94 b332 (s 126 b333 (s 158 b334 b335))) (s 126 b336 (s 91 b337 (s 133 b338 (s 119 b339 (s 147 b340 (s 154 b341 b342))))))) (s 118 (s 76 (s 80 b343 (s 90 b344 (s 75 b345 (s 85 b346 b347)))) (s 91 b348 (s 81 (s 126 b349 (s 146 b350 (s 156 b351 b352))) (s 101 b353 (s 71 b354 b355))))) (s 124 (s 146 (s 94 b356 (s 78 b357 b358)) (s 116 b359 (s 131 (s 76 b360 b361) (s 101 (s 166 b362 b363) b364)))) (s 130 (s 94 (s 116 b365 b366) (s 78 b367 (s 134 b368 (s 62 (s 150 b369 (s 158 b370 b371)) (s 46 b372 b373))))) (s 94 (s 127 b374 (s 133 (s 116 b375 (s 109 b376 b377)) (s 139 b378 b379))) (s 82 (s 127 b380 (s 115 b381 b382)) (s 76 (s 115 (s 166 b383 b384) (s 127 b385 b386)) (s 148 (s 58 b387 b388) b389)))))))) (s 144 (s 106 (s 93 b390 (s 123 b391 (s 83 b392 b393))) (s 94 (s 123 b394 (s 138 b395 (s 98 b396 (s 83 b397 (s 78 b398 (s 133 (s 58 b399 b400) b401)))))) (s 124 (s 91 b402 (s 82 b403 (s 85 b404 (s 79 b405 (s 97 b406 b407))))) (s 130 (s 138 b408 (s 148 b409 (s 143 b410 (s 123 b411 (s 133 b412 b413))))) (s 82 (s 115 b414 (s 127 (s 80 b415 b416) b417)) (s 76 (s 109 b418 (s 115 (s 142 b419 b420) b421)) (s 142 (s 52 b422 b423) b424))))))) (s 152 (s 118 (s 80 (s 126 b425 (s 106 b426 b427)) (s 72 (s 75 b428 (s 138 b429 (s 147 b430 b431))) (s 64 (s 81 b432 b433) (s 56 (s 78 b434 b435) (s 48 b436 (s 78 b437 (s 68 b438 b439))))))) (s 106 (s 93 b440 (s 123 b441 (s 138 b442 b443))) (s 94 (s 138 b444 (s 98 b445 (s 83 b446 b447))) (s 124 (s 98 b448 (s 123 b449 (s 93 b450 (s 83 b451 (s 78 b452 b453))))) (s 130 (s 91 b454 (s 85 b455 (s 97 b456 b457))) (s 82 (s 115 b458 b459) (s 142 (s 97 b460 b461) b462))))))) (s 80 (s 140 (s 106 b463 (s 130 b464 (s 124 b465 (s 118 (s 126 b466 (s 76 b467 (s 146 b468 b469))) b470)))) (s 124 (s 132 b471 (s 138 b472 (s 142 b473 (s 146 (s 160 b474 (s 176 b475 b476)) (s 150 b477 b478))))) (s 132 (s 118 b479 (s 130 b480 b481)) (s 138 b482 b483)))) (s 72 (s 116 (s 130 b484 b485) (s 124 (s 160 (s 146 b486 b487) (s 168 (s 140 b488 b489) (s 184 (s 140 b490 b491) b492))) (s 140 (s 130 (s 126 b493 b494) (s 118 (s 126 b495 (s 146 b496 (s 76 b497 (s 86 b498 b499)))) b500)) (s 132 (s 160 b501 (s 130 b502 b503)) (s 130 (s 126 b504 b505) (s 126 b506 (s 138 b507 b508))))))) (s 160 (s 64 (s 124 b509 (s 116 b510 (s 132 (s 118 b511 b512) (s 148 b513 (s 118 b514 b515))))) (s 56 (s 116 b516 (s 124 (s 146 b517 (s 131 b518 b519)) (s 132 b520 (s 140 (s 118 b521 b522) b523)))) (s 48 (s 116 b524 (s 124 (s 146 b525 b526) (s 132 b527 (s 148 b528 b529)))) (s 60 (s 116 b530 (s 132 b531 b532)) (s 58 (s 116 b533 b534) (s 78 b535 (s 76 b536 (s 62 b537 b538)))))))) (s 64 (s 168 (s 124 (s 140 b539 b540) (s 140 (s 118 b541 b542) (s 148 b543 b544))) (s 184 (s 116 b545 (s 132 b546 (s 148 (s 126 b547 b548) (s 118 b549 b550)))) (s 116 b551 (s 124 (s 110 b552 (s 130 b553 (s 140 b554 b555))) (s 132 (s 118 b556 b557) (s 140 (s 118 b558 b559) (s 126 b560 b561))))))) (s 168 (s 56 (s 116 b562 (s 124 (s 140 b563 (s 150 b564 (s 110 b565 b566))) (s 132 b567 (s 140 (s 106 b568 b569) b570)))) (s 116 b571 (s 124 (s 106 b572 (s 126 b573 b574)) (s 132 b575 (s 140 b576 b577))))) (s 124 (s 130 b578 (s 110 b579 (s 140 b580 b581))) (s 132 (s 118 b582 b583) (s 148 (s 126 b584 (s 130 b585 b586)) (s 138 b587 (s 118 b588 b589)))))))))))))) (s 84 (s 112 (s 95 (s 86 b590 (s 91 b591 (s 81 b592 b593))) (s 90 (s 128 b594 b595) (s 94 (s 86 b596 (s 122 b597 (s 80 b598 (s 68 b599 b600)))) (s 97 (s 86 b601 (s 68 b602 (s 122 b603 (s 62 b604 (s 74 b605 b606))))) (s 91 (s 105 b607 b608) (s 93 (s 80 b609 (s 86 b610 (s 68 b611 b612))) (s 103 b613 b614))))))) (s 136 (s 95 (s 118 b615 (s 123 b616 (s 93 b617 (s 98 b618 (s 103 b619 (s 128 b620 b621)))))) (s 98 (s 81 b622 (s 74 b623 (s 123 b624 (s 137 b625 (s 109 b626 b627))))) (s 94 (s 116 (s 128 b628 (s 168 b629 b630)) (s 137 b631 (s 123 b632 (s 109 b633 b634)))) (s 97 (s 85 b635 (s 105 b636 (s 135 (s 109 b637 b638) (s 115 b639 (s 75 b640 (s 90 b641 b642)))))) (s 91 (s 116 b643 (s 109 b644 (s 81 b645 b646))) (s 93 (s 85 b647 (s 105 b648 (s 115 b649 (s 80 b650 b651)))) (s 90 (s 105 b652 (s 103 (s 85 b653 b654) b655)) (s 101 b656 b657)))))))) (s 128 (s 118 (s 91 b658 (s 81 b659 (s 76 b660 (s 71 b661 b662)))) (s 124 (s 101 b663 (s 91 b664 (s 81 b665 b666))) (s 148 (s 91 (s 95 b667 b668) (s 81 b669 (s 101 (s 109 b670 b671) (s 71 b672 (s 76 b673 b674))))) (s 94 (s 127 b675 (s 141 (s 139 b676 b677) (s 155 b678 (s 85 b679 (s 78 b680 b681))))) (s 154 (s 76 b682 (s 64 b683 (s 82 b684 b685))) (s 82 (s 166 b686 (s 127 b687 b688)) (s 76 (s 166 b689 (s 127 b690 b691)) b692))))))) (s 116 (s 160 (s 78 b693 (s 58 b694 (s 168 b695 (s 158 b696 (s 178 b697 (s 48 b698 b699)))))) (s 152 (s 124 b700 b701) (s 168 (s 124 b702 b703) (s 72 b704 (s 80 (s 106 b705 (s 124 b706 b707)) (s 56 b708 (s 184 b709 b710))))))) (s 124 (s 80 (s 106 b711 (s 101 b712 (s 91 b713 (s 94 b714 (s 86 b715 b716))))) (s 72 (s 140 b717 b718) (s 152 (s 56 (s 106 b719 (s 78 b720 b721)) (s 48 b722 (s 64 b723 (s 32 (s 68 b724 b725) (s 98 b726 b727))))) (s 64 (s 160 b728 (s 168 b729 (s 98 b730 b731))) (s 56 (s 160 b732 (s 168 b733 (s 140 b734 b735))) (s 160 b736 b737)))))) (s 132 (s 80 (s 118 b738 (s 94 b739 b740)) (s 152 (s 106 b741 b742) (s 72 b743 (s 64 (s 160 b744 (s 176 b745 (s 184 b746 b747))) (s 56 (s 106 b748 b749) (s 160 (s 40 b750 b751) b752)))))) (s 106 (s 80 b753 (s 152 b754 (s 160 b755 b756))) (s 118 (s 80 b757 (s 72 b758 (s 64 b759 b760))) (s 94 (s 126 b761 (s 131 b762 (s 123 b763 (s 122 b764 (s 125 b765 b766))))) (s 142 (s 97 b767 (s 103 b768 b769)) (s 148 (s 126 b770 (s 146 b771 (s 86 b772 b773))) (s 154 b774 (s 160 (s 70 b775 b776) b777))))))))))))) (s 116 (s 90 (s 93 (s 80 b778 (s 56 b779 (s 76 b780 b781))) (s 123 (s 127 b782 b783) (s 83 (s 106 b784 (s 94 b785 b786)) (s 78 (s 94 b787 b788) (s 128 (s 68 b789 (s 53 b790 b791)) (s 133 (s 68 b792 b793) b794)))))) (s 94 (s 80 (s 78 (s 132 b795 (s 83 b796 (s 69 b797 b798))) (s 75 (s 133 b799 b800) (s 99 b801 (s 93 (s 127 b802 b803) b804)))) (s 56 (s 78 b805 b806) (s 64 (s 78 b807 (s 87 b808 (s 75 b809 (s 93 b810 b811)))) (s 60 (s 136 b812 (s 152 b813 b814)) (s 76 (s 144 b815 (s 128 b816 b817)) (s 144 b818 (s 136 b819 (s 128 b820 b821)))))))) (s 106 (s 80 (s 91 b822 b823) (s 76 b824 (s 86 b825 (s 82 b826 (s 72 b827 b828))))) (s 86 (s 97 (s 72 b829 (s 64 b830 b831)) (s 99 b832 (s 95 b833 (s 93 (s 124 b834 (s 130 b835 b836)) b837)))) (s 80 (s 91 b838 b839) (s 93 b840 (s 91 b841 b842))))))) (s 80 (s 132 (s 94 (s 76 (s 60 b843 (s 67 b844 (s 109 b845 b846))) (s 86 (s 93 b847 b848) (s 91 (s 93 b849 (s 105 b850 b851)) (s 101 (s 109 b852 (s 130 b853 (s 60 b854 b855))) (s 71 (s 136 b856 (s 126 b857 (s 146 b858 b859))) (s 61 b860 b861)))))) (s 90 (s 76 b862 (s 79 b863 (s 91 b864 b865))) (s 86 (s 76 b866 (s 70 b867 (s 64 b868 (s 112 b869 b870)))) (s 110 (s 91 b871 b872) (s 118 b873 (s 126 b874 (s 78 b875 (s 54 b876 b877)))))))) (s 124 (s 106 (s 91 b878 (s 95 b879 (s 94 b880 (s 99 b881 b882)))) (s 86 (s 78 b883 (s 99 b884 (s 127 b885 (s 85 b886 b887)))) (s 94 (s 76 (s 99 b888 b889) (s 91 b890 (s 101 b891 (s 71 b892 b893)))) (s 98 (s 91 b894 (s 76 b895 (s 81 b896 (s 126 b897 (s 136 b898 (s 101 b899 b900)))))) (s 110 (s 91 b901 b902) b903))))) (s 140 (s 106 (s 95 b904 (s 99 b905 (s 94 b906 (s 91 b907 (s 90 b908 b909))))) (s 94 (s 76 (s 99 b910 (s 141 b911 (s 155 b912 b913))) (s 86 b914 (s 126 b915 (s 136 (s 60 b916 (s 130 b917 b918)) (s 146 (s 91 b919 (s 101 b920 b921)) (s 156 b922 b923)))))) (s 98 (s 118 b924 (s 112 b925 b926)) (s 90 (s 103 b927 (s 91 b928 b929)) (s 86 (s 99 b930 (s 95 b931 (s 91 b932 (s 103 b933 b934)))) b935))))) (s 112 (s 156 (s 98 b936 (s 78 b937 (s 138 b938 (s 128 b939 (s 158 b940 b941))))) (s 164 (s 68 b942 (s 76 b943 (s 52 b944 b945))) (s 76 b946 (s 172 b947 b948)))) (s 128 (s 76 (s 106 b949 (s 94 (s 99 b950 b951) b952)) (s 68 (s 106 b953 b954) (s 60 b955 (s 52 (s 106 b956 (s 94 b957 b958)) (s 156 (s 36 b959 b960) b961))))) (s 76 (s 98 b962 (s 118 b963 b964)) (s 156 (s 98 b965 (s 90 b966 (s 110 b967 b968))) (s 68 (s 164 b969 (s 180 b970 (s 172 b971 b972))) (s 60 (s 118 b973 (s 138 b974 b975)) (s 52 (s 164 b976 b977) b978)))))))))) (s 76 (s 112 (s 98 (s 90 b979 (s 86 b980 (s 91 b981 (s 93 b982 (s 83 b983 (s 81 b984 b985)))))) (s 90 (s 74 b986 (s 86 b987 (s 122 b988 b989))) (s 86 (s 75 b990 (s 70 b991 (s 105 b992 b993))) (s 82 (s 99 b994 b995) (s 87 b996 b997))))) (s 136 (s 98 (s 81 (s 85 b998 b999) (s 90 (s 129 b1000 (s 75 b1001 (s 93 b1002 b1003))) (s 85 (s 75 b1004 b1005) (s 91 b1006 (s 93 b1007 b1008))))) (s 94 (s 128 (s 72 b1009 b1010) (s 118 b1011 (s 68 b1012 (s 48 b1013 b1014)))) (s 86 (s 118 (s 93 b1015 b1016) (s 68 b1017 (s 148 b1018 (s 48 b1019 b1020)))) (s 90 (s 68 b1021 (s 74 b1022 (s 110 b1023 (s 50 b1024 b1025)))) b1026)))) (s 128 (s 98 (s 90 b1027 (s 85 (s 122 b1028 (s 52 b1029 b1030)) (s 93 b1031 (s 81 b1032 (s 91 b1033 b1034))))) (s 106 (s 94 b1035 (s 90 b1036 (s 97 b1037 (s 99 b1038 (s 93 b1039 b1040))))) (s 90 (s 130 b1041 (s 118 (s 74 b1042 (s 68 b1043 b1044)) (s 127 b1045 (s 115 b1046 (s 94 b1047 (s 103 b1048 b1049)))))) (s 94 (s 110 b1050 (s 50 (s 91 b1051 (s 87 b1052 b1053)) (s 70 b1054 (s 75 b1055 (s 105 b1056 b1057))))) b1058)))) (s 124 (s 98 (s 64 b1059 (s 144 b1060 (s 56 b1061 b1062))) (s 106 b1063 (s 86 (s 72 b1064 b1065) (s 94 b1066 b1067)))) (s 98 (s 72 b1068 (s 56 b1069 (s 144 b1070 b1071))) (s 94 (s 68 b1072 (s 110 b1073 b1074)) (s 106 (s 146 b1075 (s 140 b1076 b1077)) (s 86 (s 118 b1078 (s 130 b1079 b1080)) (s 68 b1081 (s 74 b1082 b1083)))))))))) (s 124 (s 98 (s 68 (s 86 b1084 (s 81 b1085 (s 85 b1086 b1087))) (s 64 (s 86 (s 60 b1088 b1089) (s 78 b1090 b1091)) b1092)) (s 94 (s 72 (s 86 b1093 (s 110 b1094 (s 122 b1095 (s 68 b1096 (s 62 b1097 b1098))))) (s 68 (s 136 b1099 (s 86 b1100 (s 106 b1101 (s 126 b1102 b1103)))) b1104)) (s 86 (s 112 (s 95 b1105 (s 93 b1106 b1107)) (s 72 (s 99 b1108 (s 95 b1109 (s 97 (s 85 b1110 b1111) b1112))) (s 64 (s 99 b1113 (s 95 b1114 (s 97 b1115 (s 93 b1116 b1117)))) (s 136 b1118 (s 144 b1119 b1120))))) (s 106 (s 82 b1121 b1122) (s 112 b1123 b1124))))) (s 112 (s 82 (s 68 (s 95 b1125 (s 99 b1126 (s 94 b1127 (s 93 b1128 b1129)))) (s 60 (s 74 b1130 (s 62 b1131 (s 56 b1132 b1133))) (s 72 b1134 (s 64 (s 140 b1135 b1136) (s 140 (s 36 b1137 b1138) b1139))))) (s 90 (s 60 (s 74 b1140 (s 98 b1141 (s 122 b1142 (s 62 b1143 b1144)))) (s 52 (s 74 b1145 (s 98 b1146 (s 86 b1147 b1148))) (s 72 (s 140 b1149 b1150) (s 64 (s 132 b1151 (s 140 b1152 b1153)) (s 132 b1154 (s 140 b1155 b1156)))))) (s 98 (s 68 (s 86 b1157 (s 81 b1158 b1159)) (s 60 (s 81 b1160 b1161) (s 72 (s 140 b1162 b1163) (s 64 b1164 (s 56 b1165 b1166))))) (s 94 (s 86 (s 68 b1167 b1168) (s 68 (s 158 b1169 (s 122 b1170 (s 140 b1171 (s 152 b1172 b1173)))) (s 62 b1174 (s 56 b1175 (s 122 b1176 b1177))))) (s 86 (s 68 (s 95 b1178 (s 97 b1179 (s 93 b1180 b1181))) (s 52 (s 93 b1182 (s 95 b1183 (s 91 b1184 (s 97 b1185 b1186)))) (s 72 (s 132 b1187 b1188) (s 64 (s 132 b1189 (s 148 b1190 b1191)) (s 78 b1192 (s 148 b1193 b1194)))))) (s 74 b1195 (s 68 b1196 b1197))))))) (s 128 (s 68 (s 90 (s 106 (s 129 b1198 (s 81 b1199 (s 75 b1200 (s 77 b1201 b1202)))) (s 126 (s 94 b1203 b1204) (s 136 b1205 (s 81 b1206 (s 131 b1207 b1208))))) (s 94 (s 106 (s 72 b1209 b1210) (s 126 (s 150 b1211 (s 70 b1212 (s 140 b1213 b1214))) (s 136 b1215 (s 131 b1216 (s 101 b1217 b1218))))) (s 106 (s 82 b1219 b1220) b1221))) (s 98 (s 94 b1222 b1223) (s 94 (s 132 b1224 (s 140 (s 78 b1225 (s 56 b1226 b1227)) (s 148 b1228 b1229))) (s 90 (s 132 b1230 (s 140 b1231 (s 60 b1232 b1233))) b1234)))) (s 98 b1235 (s 94 (s 86 b1236 b1237) (s 90 (s 129 b1238 (s 75 b1239 b1240)) (s 106 b1241 (s 118 b1242 b1243))))))))))))))

end OMA.AP216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H4 :=
  OMA.AP216.finish OMA.AP216.closed_root
